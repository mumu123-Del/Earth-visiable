"""Verify retained artifacts and checker outputs; does not run proof kernels."""
import argparse
import hashlib
import json
from datetime import datetime
from pathlib import Path, PurePosixPath

SCHEMA = 'theorem-1-1-verification-package/1'
SOURCE = '8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538'
TARGET = 'Theorem11Verification.theorem_1_1'
FREEZE = '4da0e95366e8763ca464a1df6b196e9642a6fcb3c00dc82d5d291d196119944e'
AXIOMS = ['propext', 'Quot.sound', 'Classical.choice']
MODULES = {'positive': 'Theorem11Verification', 'weaker': 'Theorem11Weaker', 'unproved': 'Theorem11Unproved'}
RULE = {
    'schema': 'theorem-1-1-acceptance-rule/1', 'source_commit': SOURCE,
    'target': TARGET, 'freeze_sha256': FREEZE, 'permitted_axioms': AXIOMS,
    'positive_markers': ['nanoda kernel accepts the solution',
                         'Lean default kernel accepts the solution', 'Your solution is okay!',
                         'Main processes terminated with: code=exited, status=0/SUCCESS'],
    'negative_markers': {'weaker': "Challenge and solution theorem statement do not match: '" + TARGET + "'",
                         'unproved': "Illegal axiom detected: 'sorryAx'"},
    'scope': 'Artifact integrity and recorded execution assessment; not a new proof-kernel execution or a prose-equivalence proof.'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('duplicate JSON key: ' + key)
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def artifact(root, name):
    if not isinstance(name, str):
        raise ValueError('artifact path must be text')
    rel = PurePosixPath(name)
    if rel.is_absolute() or '..' in rel.parts or str(rel) != name:
        raise ValueError('invalid relative artifact path')
    path = root / name
    if not path.is_file() or not path.resolve().is_relative_to(root):
        raise ValueError('missing or escaping artifact: ' + name)
    if any(p.is_symlink() for p in [path, *path.parents] if p != root.parent):
        raise ValueError('symbolic links are not permitted')
    return path


def time_value(value):
    t = datetime.fromisoformat(value.replace('Z', '+00:00'))
    if t.utcoffset() is None:
        raise ValueError('timestamp lacks an offset')
    return t


def assess(root):
    if read_json(artifact(root, 'acceptance-rule.json')) != RULE:
        raise ValueError('unsupported acceptance rule')
    if digest(artifact(root, 'freeze.json').read_bytes()) != FREEZE:
        raise ValueError('freeze differs from the retained reference')
    freeze = read_json(root / 'freeze.json')
    for name, expected in freeze['files'].items():
        folder = 'controls/' if name.endswith('.json') else (
            'sources/ComparatorChallenges/' if name == 'Theorem11.lean' else 'sources/NavierStokes/')
        if digest(artifact(root, folder + name).read_bytes()) != expected:
            raise ValueError('input differs from freeze: ' + name)
    provenance = read_json(artifact(root, 'provenance.json'))
    if provenance['source_commit'] != SOURCE:
        raise ValueError('upstream source mismatch')
    results = []
    for case, module in MODULES.items():
        config = read_json(artifact(root, 'controls/' + case + '.json'))
        expected_config = {'challenge_module': 'ComparatorChallenges.Theorem11',
            'solution_module': 'NavierStokes.' + module, 'enable_nanoda': True,
            'theorem_names': [TARGET], 'permitted_axioms': AXIOMS}
        if config != expected_config:
            raise ValueError('checker configuration mismatch')
        run = provenance['runs'][case]
        raw = artifact(root, 'logs/' + case + '.log').read_bytes()
        if digest(raw) != run['published_log_sha256']:
            raise ValueError('run log differs from provenance')
        lines = raw.decode('utf-8').splitlines()
        starts = [x[6:] for x in lines if x.startswith('BEGIN_')]
        ends = [x[4:] for x in lines if x.startswith('END_')]
        codes = [x[12:] for x in lines if x.startswith('EXIT_STATUS=')]
        if starts != [run['started_at']] or ends != [run['completed_at']] or codes != [str(run['exit_code'])]:
            raise ValueError('missing, duplicate or inconsistent run boundaries')
        if not time_value(freeze['created_at']) < time_value(starts[0]) < time_value(ends[0]):
            raise ValueError('recorded run order invalid')
        text = raw.decode('utf-8')
        if case == 'positive':
            if run['exit_code'] != 0 or not all(m in text for m in RULE['positive_markers']):
                raise ValueError('both-kernel acceptance absent')
            if TARGET not in text or 'Illegal axiom detected:' in text:
                raise ValueError('target absent or forbidden axiom present')
            outcome = 'recorded_two_kernel_acceptance'
        else:
            if run['exit_code'] == 0 or RULE['negative_markers'][case] not in text or 'Your solution is okay!' in text:
                raise ValueError('negative control did not fail for the required reason')
            outcome = 'recorded_expected_rejection'
        results.append({'case': case, 'declaration': TARGET, 'outcome': outcome,
                        'log_sha256': digest(raw), 'exit_code': run['exit_code']})
    return {'schema': 'theorem-1-1-assessment/1', 'source_commit': SOURCE,
            'freeze_sha256': FREEZE, 'results': results, 'scope': RULE['scope']}


def verify_package(root, expected_manifest=None):
    root = Path(root).resolve()
    manifest_path = artifact(root, 'MANIFEST.json')
    actual_hash = digest(manifest_path.read_bytes())
    if expected_manifest is not None and actual_hash != expected_manifest:
        raise ValueError('external manifest hash mismatch')
    manifest = read_json(manifest_path)
    if set(manifest) != {'schema', 'files'} or manifest['schema'] != SCHEMA:
        raise ValueError('unsupported manifest')
    names = set()
    for entry in manifest['files']:
        if set(entry) != {'path', 'bytes', 'sha256'} or entry['path'] in names:
            raise ValueError('malformed or duplicate artifact')
        names.add(entry['path'])
        raw = artifact(root, entry['path']).read_bytes()
        if len(raw) != entry['bytes'] or digest(raw) != entry['sha256']:
            raise ValueError('artifact hash mismatch: ' + entry['path'])
    required = {'REPORT.md', 'README.md', 'verify.py', 'test_verifier.py', 'freeze.json',
                'acceptance-rule.json', 'provenance.json', 'assessment.json', 'redactions.json',
                'scripts/reproduce.sh', 'scripts/redact_logs.py',
                'sources/ComparatorChallenges/Theorem11.lean',
                'upstream/NavierStokes/R3/ProblemStatement.lean'}
    required.update('sources/NavierStokes/' + m + '.lean' for m in MODULES.values())
    required.update('controls/' + c + '.json' for c in MODULES)
    required.update('logs/' + c + '.log' for c in MODULES)
    if not required <= names:
        raise ValueError('incomplete manifest')
    redactions = read_json(root / 'redactions.json')
    if redactions['script_sha256'] != digest((root / 'scripts/redact_logs.py').read_bytes()):
        raise ValueError('redaction method changed')
    for case in MODULES:
        if redactions['logs'][case]['published_sha256'] != digest((root / 'logs' / (case + '.log')).read_bytes()):
            raise ValueError('redaction record mismatch')
    assessment = assess(root)
    if read_json(root / 'assessment.json') != assessment:
        raise ValueError('assessment does not follow the evidence and rule')
    return {'ok': True, 'files_verified': len(names), 'assessments_verified': len(MODULES),
            'manifest_sha256': actual_hash, 'external_hash_checked': expected_manifest is not None,
            'scope': RULE['scope']}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--expected-manifest')
    args = parser.parse_args()
    try:
        print(json.dumps(verify_package(Path(__file__).parent, args.expected_manifest), indent=2))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.exit(1, 'Verification failed: ' + str(error) + '\n')
