"""Negative controls for the proof and local-validator verification gates."""
import importlib.util
import json
from pathlib import Path
import re
import unittest
import copy
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'scripts' / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


axioms = load('axioms')
validator = load('validator-results')
release = load('check-release')
squads = load('squads-results')
record = load('verification-record')


def encoded(number, size=32):
    raw = number.to_bytes(size, 'big')
    value = int.from_bytes(raw, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    text = ''
    while value:
        value, remainder = divmod(value, 58)
        text = alphabet[remainder] + text
    return '1' * (len(raw)-len(raw.lstrip(b'\0'))) + text


class VerificationGates(unittest.TestCase):
    def squads_report(self, profile='devnet'):
        pins = json.loads((ROOT / 'profiles/release-hashes.json').read_text())
        rows = [dict(row, signature=encoded(i, 64),
                     status={'confirmationStatus': 'confirmed', 'err': row['error'], 'slot': i},
                     slot=i, rollbackChecked=row['error'] is not None, bytes=500, units=1000)
                for i, row in enumerate(squads.EXPECTED, 1)]
        for row in rows:
            role, vault = row['approvalRole'], row['approvalVaultIndex']
            member = encoded(10 if role == 'all-permissions' else 11) if role else None
            row.update(approvalMember=member,
                       approvalMultisig=encoded(100+vault) if role else None,
                       approvalProposal=encoded(1000+100* vault+int(row['approvalIndex'])) if role else None,
                       transactionSigners=[encoded(1)] + ([member] if role else []))
        return dict(profile=profile, programSha256=pins[profile]['program/target/deploy/solo_loan.so'],
                    squadsPin=json.loads((ROOT / 'fixtures/squads-devnet.json').read_text()),
                    scenarios=8, completed=squads.SCENARIOS, custodyReceiptsChecked=squads.SCENARIOS,
                    transactions=103, success=97, rejections=6, evidence=rows)

    def test_squads_valid_and_profile_binding(self):
        for profile in ('local', 'devnet'):
            self.assertTrue(squads.validate(self.squads_report(profile), profile)['passed'])
        with self.assertRaises(ValueError):
            squads.validate(self.squads_report(), 'local')

    def test_squads_every_omission_duplicate_and_swap_rejected(self):
        for i in range(103):
            report = self.squads_report()
            del report['evidence'][i]
            with self.assertRaises(ValueError):
                squads.validate(report, 'devnet')
            report = self.squads_report()
            report['evidence'][i]['signature'] = report['evidence'][(i + 1) % 103]['signature']
            with self.assertRaises(ValueError):
                squads.validate(report, 'devnet')
        report = self.squads_report()
        report['evidence'][9], report['evidence'][11] = report['evidence'][11], report['evidence'][9]
        with self.assertRaises(ValueError):
            squads.validate(report, 'devnet')
        report = self.squads_report()
        del report['evidence'][9]
        report.update(transactions=102, rejections=5)
        with self.assertRaises(ValueError):
            squads.validate(report, 'devnet')

    def test_squads_errors_status_and_invocations_required(self):
        for i in range(103):
            original = self.squads_report()
            substitutions = {'label': 'substituted', 'loanCpi': not original['evidence'][i]['loanCpi'],
                             'error': {'InstructionError': [1, {'Custom': 999}]},
                             'status': {'confirmationStatus': 'processed', 'err': None, 'slot': i + 1},
                             'rollbackChecked': not original['evidence'][i]['rollbackChecked'], 'slot': -1}
            for field, value in substitutions.items():
                report = copy.deepcopy(original)
                report['evidence'][i][field] = value
                with self.assertRaises(ValueError):
                    squads.validate(report, 'devnet')
        for error in [None, {'InstructionError': [1, {'Custom': 6005}]}, {'InstructionError': [0, {'Custom': 6008}]}]:
            report = self.squads_report()
            report['evidence'][9]['error'] = error
            report['evidence'][9]['status']['err'] = error
            with self.assertRaises(ValueError):
                squads.validate(report, 'devnet')
        for field in ('completed', 'custodyReceiptsChecked'):
            report = self.squads_report()
            report[field] = report[field][:-1]
            with self.assertRaises(ValueError):
                squads.validate(report, 'devnet')

    def test_squads_required_fields_cannot_be_omitted_even_when_null(self):
        for i in range(103):
            original = self.squads_report()
            for field in original['evidence'][i]:
                report = copy.deepcopy(original)
                del report['evidence'][i][field]
                with self.subTest(row=i+1, field=field), self.assertRaises(ValueError):
                    squads.validate(report, 'devnet')

    def test_squads_repeated_approvals_cannot_be_reordered(self):
        report = self.squads_report()
        report['evidence'][20], report['evidence'][21] = report['evidence'][21], report['evidence'][20]
        with self.assertRaises(ValueError):
            squads.validate(report, 'devnet')
        # Even if the ordinal is rewritten and both approvals share a slot,
        # the distinct expected voter roles must reject this swap.
        for i in (20, 21):
            report['evidence'][i]['sequence'] = i+1
            report['evidence'][i]['slot'] = 21
            report['evidence'][i]['status']['slot'] = 21
        with self.assertRaises(ValueError):
            squads.validate(report, 'devnet')

    def test_squads_slots_are_chronological_but_may_be_equal(self):
        report = self.squads_report()
        report['evidence'][1]['slot'] = 1
        report['evidence'][1]['status']['slot'] = 1
        self.assertTrue(squads.validate(report, 'devnet')['passed'])
        report = self.squads_report()
        report['evidence'][2]['slot'] = 1
        report['evidence'][2]['status']['slot'] = 1
        with self.assertRaises(ValueError):
            squads.validate(report, 'devnet')

    def test_squads_approval_identities_are_distinct_bound_and_stable(self):
        for field, value in [('approvalMember', encoded(10)),
                             ('approvalProposal', encoded(9999)),
                             ('approvalMultisig', encoded(9999)),
                             ('approvalIndex', '99'),
                             ('approvalVaultIndex', 99),
                             ('scenario', 'timelock'),
                             ('transactionSigners', [encoded(1)])]:
            report = self.squads_report()
            report['evidence'][12][field] = value
            if field == 'approvalMember':
                report['evidence'][12]['transactionSigners'] = [encoded(1),value]
            with self.subTest(field=field), self.assertRaises(ValueError):
                squads.validate(report, 'devnet')

    def test_squads_signatures_require_real_encoding(self):
        for value in ['', 'test-signature', '0'*88, '1'*64, encoded(1,32)]:
            report = self.squads_report()
            report['evidence'][0]['signature'] = value
            with self.assertRaises(ValueError):
                squads.validate(report, 'devnet')

    def test_invalid_profile_removes_all_previous_success_markers(self):
        with tempfile.TemporaryDirectory(prefix='loan-marker-control-') as name:
            root = Path(name)
            (root / 'scripts').mkdir()
            (root / 'artifacts').mkdir()
            for script in ('verify.sh', 'profile.sh'):
                shutil.copyfile(ROOT / 'scripts' / script, root / 'scripts' / script)
            markers = ['verified.sha256', 'verified.json', 'verification-input.json']
            for marker in markers:
                (root / 'artifacts' / marker).write_text('prior-success')
            result = subprocess.run(['bash', 'scripts/verify.sh'], cwd=root,
                                    env=dict(os.environ, LOAN_PROFILE='unsupported'), capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertTrue(all(not (root / 'artifacts' / marker).exists() for marker in markers))

    def test_success_identity_binds_revision_profile_and_source(self):
        from unittest.mock import patch
        with tempfile.TemporaryDirectory(prefix='loan-identity-control-') as name:
            root = Path(name) / 'solo-loan'
            root.mkdir()
            (root / 'source.rs').write_text('original')
            with patch.dict(os.environ, SOURCE_REVISION='a' * 40, LOAN_PROFILE='devnet'):
                first = record.identity(root)
                with patch.dict(os.environ, LOAN_PROFILE='local'):
                    self.assertNotEqual(first, record.identity(root))
                with patch.dict(os.environ, SOURCE_REVISION='b' * 40):
                    self.assertNotEqual(first, record.identity(root))
                (root / 'source.rs').write_text('changed')
                self.assertNotEqual(first, record.identity(root))

    def test_release_requires_sbpf_v3(self):
        data = bytearray(64)
        data[:6] = b'\x7fELF\x02\x01'
        data[48:52] = (3).to_bytes(4, 'little')
        release.validate_architecture(data)
        for version in (0, 1, 2, 4):
            data[48:52] = version.to_bytes(4, 'little')
            with self.assertRaises(ValueError):
                release.validate_architecture(data)
        with self.assertRaises(ValueError):
            release.validate_architecture(b'')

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
