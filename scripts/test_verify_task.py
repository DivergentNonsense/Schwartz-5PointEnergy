from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verify_task as verify


class ChangedDeliveryTests(unittest.TestCase):
    def setUp(self):
        self.registry = verify.ROOT / "TASKS.md"

    def select(self, *paths):
        return verify.changed_deliveries(self.registry, list(paths))

    def test_every_registered_slice_selects_only_itself(self):
        rows = [row for line in self.registry.read_text(encoding="utf-8").splitlines()
                if (row := verify.SLICE_ROW.match(line))]
        self.assertTrue(rows)
        for row in rows:
            task, key = row["task"], row["slice"]
            check = verify.read_slice(self.registry, task, key).check
            path = verify.delivery_source(check.module).as_posix()
            with self.subTest(path=path):
                self.assertEqual(self.select(path), ([(task, key)], []))

    def test_documentation_does_not_build_deliveries(self):
        self.assertEqual(self.select("README.md", "TASKS.md"), ([], []))

    def test_slice_support_deduplicates_without_selecting_whole_task(self):
        base = "FivePointEnergy/Tasks/G4/Task_G4_4/MiddleExponent"
        self.assertEqual(
            self.select(base + ".lean", base + "/Vertices.lean"),
            ([("G4-4", "MiddleExponent")], []),
        )

    def test_whole_task_and_slice_are_separate_when_both_change(self):
        base = "FivePointEnergy/Tasks/G4/Task_G4_4"
        self.assertEqual(
            self.select(base + ".lean", base + "/MiddleExponent.lean"),
            ([("G4-4", None), ("G4-4", "MiddleExponent")], []),
        )

    def test_existing_sibling_certificate_routes_to_its_task(self):
        path = "FivePointEnergy/Tasks/G4/Task_G4_5_Data.lean"
        self.assertEqual(
            self.select(path),
            ([("G4-5", None)], ["FivePointEnergy.Tasks.G4.Task_G4_5_Data"]),
        )

    def test_g6_shard_does_not_request_full_domain_coverage(self):
        base = "FivePointEnergy/Tasks/G6/Task_G6_9"
        leaf = base + "/root0_1000000.lean"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)):
            target = Path(folder) / leaf
            target.parent.mkdir(parents=True)
            target.touch()
            self.assertEqual(self.select(leaf), ([], [leaf.removesuffix(".lean").replace("/", ".")]))
        self.assertEqual(self.select(base + ".lean"), ([("G6-9", None)], []))

    def test_deleted_registered_slice_fails_before_lake_starts(self):
        path = "FivePointEnergy/Tasks/G4/Task_G4_4/MiddleExponent.lean"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)), \
                patch.object(verify, "find_lake") as find_lake:
            with self.assertRaisesRegex(verify.RegistryError, "delivery file missing"):
                verify.verify_changes(self.registry, [path])
        find_lake.assert_not_called()

    def test_slice_dispatch_uses_registered_proof_check(self):
        path = "FivePointEnergy/Tasks/G4/Task_G4_4/MiddleExponent.lean"
        with patch.object(verify, "build_delivery_modules", return_value="lake") as build, \
                patch.object(verify, "run_lean") as lean:
            verify.verify_changes(self.registry, [path])
        check = verify.read_slice(self.registry, "G4-4", "MiddleExponent").check
        build.assert_called_once_with([check], [])
        source = lean.call_args.args[1]
        self.assertIn("verifyType \x60" + check.declaration, source)
        self.assertIn("#audit_axioms " + check.declaration, source)


if __name__ == "__main__":
    unittest.main()
