"""Negative controls for the proof and local-validator verification gates."""
import importlib.util
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parent.parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'scripts' / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


axioms = load('axioms')
validator = load('validator-results')
release = load('check-release')


class VerificationGates(unittest.TestCase):
    def test_release_manifest_cannot_omit_hashes(self):
        pins = json.loads((ROOT / 'profiles/release-hashes.json').read_text())
        for profile in ('local', 'devnet'):
            self.assertEqual(len(release.expected_files(pins, profile)), 8)
        for group in pins:
            for path in pins[group]:
                altered = json.loads(json.dumps(pins))
                del altered[group][path]
                with self.assertRaises(ValueError):
                    release.expected_files(altered, 'devnet')
        with self.assertRaises(ValueError):
            release.expected_files(pins, 'mainnet')

    def test_all_current_proofs_required(self):
        source = (ROOT / 'spec-lean/SoloLoan.lean').read_text()
        names = axioms.validate_source(source)
        self.assertEqual(len(names), 31)
        for name in names:
            with self.subTest(theorem=name):
                # Remove the entire declaration, retaining neighboring declarations.
                pattern = r'^theorem ' + re.escape(name) + r'\b.*?(?=^theorem |^end SoloLoan|\Z)'
                reduced, count = re.subn(pattern, '', source, count=1, flags=re.M | re.S)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, 'missing proofs:.*' + name):
                    axioms.validate_source(reduced)

    def transcript(self):
        records = []
        for position in range(1, 47):
            code = validator.EXPECTED_FAILURES.get(position)
            error = None if code is None else {'InstructionError': [0, {'Custom': code}]}
            records.append({'signature': f'test-signature-{position}',
                            'status': {'confirmationStatus': 'confirmed', 'err': error}})
        return records

    def render(self, records):
        return '\n'.join(['verified executable=' + label for label in ('loan', 'token', 'ata')] +
                         ['signature=' + json.dumps(row['signature']) + ' status=' +
                          json.dumps(row['status']) for row in records] + ['PASS local validator'])

    def test_valid_transcript(self):
        self.assertTrue(validator.validate(self.render(self.transcript()))['passed'])

    def test_missing_and_duplicate_transactions(self):
        records = self.transcript()
        for altered in (records[:-1], records + [records[0]], [records[0]] + records[:-1]):
            with self.assertRaises(ValueError):
                validator.validate(self.render(altered))

    def test_exact_errors_indices_and_statuses(self):
        for position in range(46):
            for field, value in [('err', {'InstructionError': [0, {'Custom': 999}]}),
                                 ('err', {'InstructionError': [1, {'Custom': 7}]}),
                                 ('confirmationStatus', 'processed')]:
                records = self.transcript()
                records[position]['status'][field] = value
                with self.subTest(position=position, field=field, value=value):
                    with self.assertRaises(ValueError):
                        validator.validate(self.render(records))
        records = self.transcript()
        records[9]['status']['err'] = None
        with self.assertRaises(ValueError):
            validator.validate(self.render(records))

    def test_completion_and_executable_checks_required(self):
        text = self.render(self.transcript())
        for marker in ('PASS local validator', 'verified executable=loan',
                       'verified executable=token', 'verified executable=ata'):
            with self.assertRaises(ValueError):
                validator.validate(text.replace(marker, ''))


if __name__ == '__main__':
    unittest.main()
