"""Replace only declared host/account strings; preserve checker output otherwise."""
import argparse
import hashlib
import json
from pathlib import Path


def redact(raw, replacements):
    result = raw
    counts = []
    for original, replacement in replacements:
        before, after = original.encode(), replacement.encode()
        counts.append({'replacement': replacement, 'occurrences': result.count(before)})
        result = result.replace(before, after)
    return result, {'raw_sha256': hashlib.sha256(raw).hexdigest(),
                    'published_sha256': hashlib.sha256(result).hexdigest(),
                    'replacements': counts}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('output')
    parser.add_argument('mapping', help='Private JSON list of [original, replacement] pairs')
    args = parser.parse_args()
    raw, record = redact(Path(args.input).read_bytes(), json.loads(Path(args.mapping).read_text()))
    Path(args.output).write_bytes(raw)
    print(json.dumps(record, indent=2))
