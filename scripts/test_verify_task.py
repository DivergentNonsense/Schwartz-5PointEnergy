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

    def test_g6_shard_and_its_certificate_data_select_one_leaf(self):
        leaf = "FivePointEnergy/Tasks/G6/Leaves/g10Sharp_root0_0022020"
        data = leaf + "/Certificate.lean"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)):
            target = Path(folder) / data
            target.parent.mkdir(parents=True)
            target.touch()
            self.assertEqual(self.select(leaf + ".lean", data),
                             ([("G6-9", "g10Sharp-root0-0022020")],
                              [data.removesuffix(".lean").replace("/", ".")]))
        self.assertEqual(self.select("FivePointEnergy/Tasks/G6/Task_G6_9.lean"), ([("G6-9", None)], []))

    def test_g6_shard_rejects_wrong_task_and_root(self):
        with self.assertRaisesRegex(verify.RegistryError, "belongs to G6-9"):
            verify.g6_shard_checks("G6-8", "g10Sharp-root0-0022020")
        with self.assertRaisesRegex(verify.RegistryError, "outside the selected"):
            verify.g6_shard_checks("G6-9", "g10Sharp-root1-0022020")

    def test_g6_shard_rejects_paths_outside_its_own_retained_region(self):
        with self.assertRaisesRegex(verify.RegistryError, "outside the retained"):
            verify.g6_shard_checks("G6-10", "g10SharpSharp-root0-0022020")
        with self.assertRaisesRegex(verify.RegistryError, "outside the retained"):
            verify.g6_shard_checks("G6-9", "g10Sharp-root0-002202")
        self.assertEqual(len(verify.g6_shard_checks("G6-10", "g10SharpSharp-root0-0023120")), 3)

    def test_ci_skips_removed_retired_shards_and_rejects_new_retired_shards(self):
        path = "FivePointEnergy/Tasks/G6/Leaves/g4_root0_0000000.lean"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)):
            with patch.object(verify, "build_delivery_modules") as build:
                verify.verify_changes(self.registry, [path])
                target = Path(folder) / path
                target.parent.mkdir(parents=True)
                target.touch()
                with self.assertRaisesRegex(verify.RegistryError, "outside the retained"):
                    verify.verify_changes(self.registry, [path])
            build.assert_not_called()

    def test_deleted_retained_shard_fails_before_lake_starts(self):
        path = "FivePointEnergy/Tasks/G6/Leaves/g4_root0_0022020.lean"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)), \
                patch.object(verify, "find_lake") as find_lake:
            with self.assertRaisesRegex(verify.RegistryError, "delivery file missing"):
                verify.verify_changes(self.registry, [path])
        find_lake.assert_not_called()

    def test_batch_roster_routes_to_one_typed_and_audited_proof(self):
        roster = "FivePointEnergy/Tasks/G6/Batches/g4_root0_0022020.json"
        key = "batch-g4-root0-0022020"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)), \
                patch.object(verify, "build_delivery_modules", return_value="lake") as build, \
                patch.object(verify, "run_lean") as lean:
            path = Path(folder) / roster
            path.parent.mkdir(parents=True)
            path.write_text('{"kind":"region","paths":["0022020","0022031"]}', encoding="utf-8")
            verify.verify_changes(self.registry, [roster])
            checks = verify.g6_batch_checks("G6-6", key)
            build.assert_called_once_with(checks, [])
            self.assertEqual(len(checks), 1)
            source = lean.call_args.args[1]
            self.assertIn("BatchComparison .g4 FivePointEnergy.G6.initial "
                          "[[0, 0, 2, 2, 0, 2, 0], [0, 0, 2, 2, 0, 3, 1]]", source)
            self.assertIn("#audit_axioms FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.proof", source)

    def test_shared_pair_replay_routes_all_four_registered_comparisons(self):
        changed = ["FivePointEnergy/Tasks/G6/Batches/g4_root0_0022020/Data.lean"]
        selected, _ = verify.changed_deliveries(self.registry, changed)
        self.assertEqual(set(selected), {
            (f"G6-{i}", f"batch-{p}-root0-0022020")
            for i, p in ((6, "g4"), (7, "g5Flat"), (8, "g6"), (9, "g10Sharp"))
        })

    def test_shared_pair_features_route_transitive_consumers_only(self):
        path = "FivePointEnergy/Tasks/G6/PairBatches/PairReplay.lean"
        selected, support = self.select(path)
        self.assertTrue({
            (f"G6-{i}", f"batch-{p}-root0-{root}")
            for root, potentials in (
                ("1012020", ((6, "g4"), (7, "g5Flat"), (8, "g6"), (9, "g10Sharp"), ("N", "g3"))),
                ("1012030", ((8, "g6"), (9, "g10Sharp"))),
            )
            for i, p in potentials
        } <= set(selected))
        self.assertNotIn(("G6-6", "batch-g4-root0-0022020"), selected)
        self.assertIn("FivePointEnergy.Tasks.G6.PairBatches.PairReplay", support)

    def test_retired_proof_and_roster_can_be_removed_together(self):
        stem = "FivePointEnergy/Tasks/G6/Batches/g4_root0_1002222"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)):
            self.assertEqual(self.select(stem + ".json", stem + ".lean"), ([], []))
            proof = Path(folder) / (stem + ".lean")
            proof.parent.mkdir(parents=True)
            proof.touch()
            with self.assertRaisesRegex(verify.RegistryError, "1002222.json"):
                self.select(stem + ".json", stem + ".lean")

    def test_batch_roster_rejects_retired_paths_and_duplicates(self):
        roster = "FivePointEnergy/Tasks/G6/Batches/g4_root0_0000000.json"
        with TemporaryDirectory() as folder, patch.object(verify, "ROOT", Path(folder)):
            path = Path(folder) / roster
            path.parent.mkdir(parents=True)
            path.write_text('{"kind":"region","paths":["0000000","0022020"]}', encoding="utf-8")
            with self.assertRaisesRegex(verify.RegistryError, "outside the retained"):
                self.select(roster)
            roster = roster.replace("0000000", "0022020")
            (Path(folder) / roster).write_text('{"kind":"region","paths":["0022020","0022020"]}', encoding="utf-8")
            with self.assertRaisesRegex(verify.RegistryError, "once in ascending order"):
                self.select(roster)

    def test_g6_replay_and_strict_proof_bind_to_the_same_registered_root(self):
        path = "FivePointEnergy/Tasks/G6/Leaves/g3_root1_0002020.lean"
        with patch.object(verify, "build_delivery_modules", return_value="lake") as build, \
                patch.object(verify, "run_lean") as lean:
            verify.verify_changes(self.registry, [path])
        checks = verify.g6_shard_checks("G6-N", "g3-root1-0002020")
        build.assert_called_once_with(checks, [])
        self.assertEqual(len(checks), 3)
        module = checks[0].module
        self.assertEqual({check.module for check in checks}, {module})
        source = lean.call_args.args[1]
        self.assertIn("extendedInitial [0, 0, 0, 2, 0, 2, 0] = some " + module + ".shardRoot", source)
        self.assertIn("PackedShardReplay .g3 " + module + ".shardRoot", source)
        self.assertIn("StrictOnBlock .g3 " + module + ".shardRoot", source)
        self.assertNotIn("FullDomainComparison", source)
        for declaration in ("leaf_decoded", "replayed", "proof"):
            self.assertIn("#audit_axioms " + module + "." + declaration, source)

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
