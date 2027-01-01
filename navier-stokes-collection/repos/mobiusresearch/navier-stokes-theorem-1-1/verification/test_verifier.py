"""Integrity, policy and control-result regression tests on the released evidence."""
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('theorem11_verifier', ROOT / 'verify.py')
verify = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verify)


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name) / 'package'
        shutil.copytree(ROOT, self.root, ignore=shutil.ignore_patterns('__pycache__'))

    def tearDown(self):
        self.temp.cleanup()

    def rehash(self):
        path = self.root / 'MANIFEST.json'
        data = json.loads(path.read_text())
        for row in data['files']:
            raw = (self.root / row['path']).read_bytes()
            row.update(bytes=len(raw), sha256=verify.digest(raw))
        path.write_text(json.dumps(data, indent=2) + '\n')
        return verify.digest(path.read_bytes())

    def edit_json(self, path, edit):
        p = self.root / path
        value = json.loads(p.read_text())
        edit(value)
        p.write_text(json.dumps(value, indent=2) + '\n')

    def rejects_after_rehash(self):
        with self.assertRaises((ValueError, KeyError, TypeError)):
            verify.verify_package(self.root, self.rehash())

    def test_complete_package(self):
        result = verify.verify_package(self.root, verify.digest((ROOT/'MANIFEST.json').read_bytes()))
        self.assertTrue(result['ok'])
        self.assertEqual(result['assessments_verified'], 3)

    def test_external_anchor(self):
        (self.root/'REPORT.md').write_text('changed')
        self.rehash()
        with self.assertRaisesRegex(ValueError, 'external manifest'):
            verify.verify_package(self.root, verify.digest((ROOT/'MANIFEST.json').read_bytes()))

    def test_proof_cannot_be_replaced_with_control(self):
        shutil.copyfile(self.root/'sources/NavierStokes/Theorem11Unproved.lean',
                        self.root/'sources/NavierStokes/Theorem11Verification.lean')
        self.rejects_after_rehash()

    def test_disabled_independent_kernel(self):
        self.edit_json('controls/positive.json', lambda d: d.update(enable_nanoda=False))
        self.rejects_after_rehash()

    def test_changed_rule(self):
        self.edit_json('acceptance-rule.json', lambda d: d['permitted_axioms'].append('sorryAx'))
        self.rejects_after_rehash()

    def test_changed_freeze(self):
        self.edit_json('freeze.json', lambda d: d.update(created_at='2000-01-01T00:00:00Z'))
        self.rejects_after_rehash()

    def test_rejected_control_cannot_be_reported_success(self):
        self.edit_json('assessment.json', lambda d: d['results'][1].update(outcome='recorded_two_kernel_acceptance'))
        self.rejects_after_rehash()

    def test_control_wrong_reason(self):
        p = self.root/'logs/weaker.log'
        p.write_text(p.read_text().replace(verify.RULE['negative_markers']['weaker'], 'Network connection failed'))
        self.edit_json('provenance.json', lambda d: d['runs']['weaker'].update(published_log_sha256=verify.digest(p.read_bytes())))
        self.edit_json('redactions.json', lambda d: d['logs']['weaker'].update(published_sha256=verify.digest(p.read_bytes())))
        self.rejects_after_rehash()

    def test_missing_kernel_acceptance(self):
        p = self.root/'logs/positive.log'
        p.write_text(p.read_text().replace('nanoda kernel accepts the solution', 'nanoda did not finish'))
        self.edit_json('provenance.json', lambda d: d['runs']['positive'].update(published_log_sha256=verify.digest(p.read_bytes())))
        self.edit_json('redactions.json', lambda d: d['logs']['positive'].update(published_sha256=verify.digest(p.read_bytes())))
        self.rejects_after_rehash()

    def test_duplicate_manifest_entry(self):
        self.edit_json('MANIFEST.json', lambda d: d['files'].append(dict(d['files'][0])))
        self.rejects_after_rehash()

    def test_path_escape(self):
        self.edit_json('MANIFEST.json', lambda d: d['files'][0].update(path='../outside'))
        with self.assertRaises(ValueError):
            verify.verify_package(self.root)

    def test_duplicate_run(self):
        p = self.root/'logs/positive.log'
        p.write_bytes(p.read_bytes()*2)
        self.edit_json('provenance.json', lambda d: d['runs']['positive'].update(published_log_sha256=verify.digest(p.read_bytes())))
        self.edit_json('redactions.json', lambda d: d['logs']['positive'].update(published_sha256=verify.digest(p.read_bytes())))
        self.rejects_after_rehash()


if __name__ == '__main__':
    unittest.main()
