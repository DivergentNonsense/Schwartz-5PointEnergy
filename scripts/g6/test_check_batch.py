from collections import Counter
import os
from pathlib import Path
from subprocess import CompletedProcess, run
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts.g6.check_batch import (
    BATCH_DIRECTORY, LEAF_DIRECTORY, BatchPaths, batch_messages, collect_batches,
    count_lightweight_leaves, pull_request_body,
)
from scripts.g6.batch_manifest import parse_batch
from scripts.g6.shard_manifest import read_manifest, require_numerical_root, require_numerical_paths, numerical_paths, retained_ids, retained_paths, shard_details


class BatchSizeTests(unittest.TestCase):
    def test_analytic_root_is_closed_for_claims_but_old_rosters_can_replay(self):
        manifest = read_manifest()
        paths = retained_paths(manifest, "g3", "root1")
        self.assertEqual(len(paths), 1280)
        self.assertEqual(retained_ids("g3", "root1"), [])
        self.assertEqual(len(numerical_paths(manifest, "g3", "root0")), 63)
        with self.assertRaisesRegex(ValueError, "整根解析"):
            require_numerical_root("g3", "root1")
        roster = parse_batch(manifest, f"batch-g3-root1-{paths[0]}",
                            '{"kind":"region","paths":["' + paths[0] + '"]}')
        self.assertEqual(roster.paths, [paths[0]])

    def test_claims_exclude_adopted_proofs_and_keep_historical_acceptance(self):
        manifest = {"potentials": {"g4": {"root_ids": ["root0"]}},
                    "retained_regions": {"A": ["00", "01", "02", "03"], "B-": ["10"], "B+": []},
                    "analytic_paths": {"g4": {"root0": ["00"]}}}
        with TemporaryDirectory() as tmp, patch("scripts.g6.shard_manifest.read_manifest", return_value=manifest):
            project = Path(tmp)
            leaves = project / LEAF_DIRECTORY
            batches = project / BATCH_DIRECTORY
            leaves.mkdir(parents=True)
            batches.mkdir(parents=True)
            (leaves / "g4_root0_01.lean").touch()
            (batches / "g4_root0_01.json").write_text('{"kind":"region","paths":["01","02"]}')
            (batches / "g4_root0_01.lean").touch()
            (batches / "g4_root0_03.json").write_text('{"kind":"region","paths":["03"]}')
            (leaves / "g6_root0_03.lean").touch()

            def open_in_a():
                return retained_ids("g4", "root0", "A", project=project)

            self.assertEqual(open_in_a(), ["g4-root0-03"])
            self.assertEqual(retained_ids("g4", "root0", project=project), ["g4-root0-03", "g4-root0-10"])
            self.assertEqual(numerical_paths(manifest, "g4", "root0", "A"), ["01", "02", "03"])
            require_numerical_paths("g4", "root0", ["01", "02"])
            run(["git", "init", "-q"], cwd=project, check=True)
            run(["git", "add", "."], cwd=project, check=True)
            run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "Adopt proofs"], cwd=project, check=True)
            (batches / "g4_root0_03.lean").touch()
            (leaves / "g4_root0_01.lean").unlink()
            self.assertEqual(open_in_a(), ["g4-root0-03"])

    def test_regional_proofs_and_generator_match_for_each_registered_root(self):
        from fractions import Fraction
        import sys
        with patch.object(sys, "path", [str(Path(__file__).resolve().parent), *sys.path]):
            from certificate_batch import regional
        m = read_manifest()
        for potential in ("g3", "g4", "g5Flat", "g6", "g10Sharp"):
            paths = retained_paths(m, potential, "root0")
            covered = {p for p in paths if regional([
                tuple(map(Fraction, r)) for r in m["roots"]["root0"]["leaves"][p]])}
            self.assertEqual(covered, set(m["analytic_paths"][potential]["root0"]))
            self.assertEqual(covered, set(paths) - set(numerical_paths(m, potential, "root0")))
            self.assertEqual([len(numerical_paths(m, potential, "root0", r)) for r in ("A", "B-", "B+")],
                             [7, 56, 0])
        with self.assertRaisesRegex(ValueError, "整盒解析"):
            require_numerical_paths("g4", "root0", ["1012333"])
        require_numerical_paths("g4", "root0", ["1012020"])

    def test_competition_roots_keep_decoded_bounds_and_supply_smaller_replay_boxes(self):
        manifest = read_manifest()
        self.assertEqual(retained_ids("g10SharpSharp", "root0"), [])
        with self.assertRaisesRegex(ValueError, "整势共用证书"):
            require_numerical_paths("g10SharpSharp", "root0", ["0023131"])
        self.assertEqual(set(manifest["competition_boxes"]), set(retained_paths(manifest, "g10SharpSharp", "root0")))
        for path, bounds in manifest["competition_boxes"].items():
            shard = shard_details("g10SharpSharp", "root0", path)
            self.assertTrue(shard["covered_by_certificate"])
            self.assertFalse(shard["covered_analytically"])
            self.assertNotEqual(bounds, shard["bounds"])
            self.assertEqual(shard["replay_bounds"], bounds)
            self.assertEqual(bounds[0], ["433/512", "249/256", "0", "0"])

    def region(self, potential, root, region):
        return set(numerical_paths(read_manifest(), potential, root, region))

    def test_counts_only_new_registered_single_region_leaves(self):
        named_certificate = """\
def certificateWords : List ℕ := [6]
theorem certificate_checked :
    checkPacked Task_G6_3.proof.check .g4 shardRoot 1 certificateWords = true := by
  decide +kernel
"""
        files = {
            "g4_root0_0022020.lean": named_certificate,
            "g4_root0_0022031.lean": (
                "checkPacked Task_G6_3.proof.check .g4 shardRoot 1 [8] = true"
            ),
            "g4_root0_0023120.lean": named_certificate.replace("[6]", "[11]"),
            "g4_root0_0023131.lean": named_certificate.replace("shardRoot 1", "shardRoot 3"),
            "g4_root0_002202.lean": named_certificate,
            "g4_root1_0002020.lean": named_certificate,
            "g6_root0_0022020.lean": named_certificate.replace(".g4", ".g6"),
            "g4_root0_0022020/Certificate.lean": named_certificate,
            "g4_root0_0000000.lean": named_certificate,
            "g10SharpSharp_root0_0022020.lean": named_certificate.replace(".g4", ".g10SharpSharp"),
        }
        with TemporaryDirectory() as directory:
            project = Path(directory)
            paths = []
            for filename, contents in files.items():
                path = LEAF_DIRECTORY + filename
                target = project / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(contents, encoding="utf-8")
                paths.append(path)
            paths += [paths[0], "README.md"]
            self.assertEqual(
                count_lightweight_leaves(project, paths), Counter({"g4/root0": 2, "g6/root0": 1})
            )

    def test_threshold_is_applied_per_potential_and_root(self):
        path = min(self.region("g4", "root0", "B-"))
        batches = {("g4", "root0"): BatchPaths({path}, {path: 255}),
                   ("g6", "root0"): BatchPaths({path}, {path: 256})}
        messages = batch_messages(batches, "")
        self.assertEqual([warning for _, warning in messages], [True, False])
        self.assertIn("256 叶", messages[0][0])
        self.assertEqual(batch_messages({}, ""), [])

    def test_collects_both_roster_kinds_but_counts_only_lightweight_paths(self):
        files = {
            "g4_root0_0022020": '{"kind":"region","paths":["0022020","0022031"]}',
            "g4_root0_0023120": '{"kind":"energy","paths":["0023120","0023131"]}',
        }
        with TemporaryDirectory() as directory:
            project = Path(directory)
            (project / BATCH_DIRECTORY).mkdir(parents=True)
            paths = [BATCH_DIRECTORY + name + ".json" for name in files]
            for path, content in zip(paths, files.values()):
                (project / path).write_text(content, encoding="utf-8")
            self.assertEqual(collect_batches(project, paths), {
                ("g4", "root0"): BatchPaths(
                    {"0022020", "0022031", "0023120", "0023131"}, {"0022020": 1, "0022031": 1}
                )
            })

    def test_counts_terminal_leaves_under_each_retained_root(self):
        path = BATCH_DIRECTORY + "g4_root0_0022020.json"
        with TemporaryDirectory() as directory:
            project = Path(directory)
            (project / BATCH_DIRECTORY).mkdir(parents=True)
            (project / path).write_text(
                '{"kind":"region","paths":["0022020","0022031"],"leaf_counts":[192,64]}',
                encoding="utf-8",
            )
            messages = batch_messages(collect_batches(project, [path]), "")
            self.assertEqual(len(messages), 1)
            self.assertIn("256 个终端叶", messages[0][0])
            self.assertFalse(messages[0][1])

    def test_rejects_invalid_terminal_counts(self):
        for counts in ("[]", "[1, 2]", "[0]", "[true]"):
            with self.subTest(counts=counts), self.assertRaisesRegex(ValueError, "leaf_counts"):
                parse_batch(read_manifest(), "batch-g4-root0-0022020",
                            '{"kind":"region","paths":["0022020"],"leaf_counts":' + counts + '}')

    def test_complete_region_with_lightweight_and_energy_rosters_has_no_size_warning(self):
        paths = self.region("g4", "root0", "A")
        lightweight = dict.fromkeys(sorted(paths)[:3], 1)
        messages = batch_messages({("g4", "root0"): BatchPaths(paths, lightweight)}, "")
        self.assertEqual(len(paths), 7)
        self.assertEqual(len(messages), 1)
        self.assertIn("完整登记闭域 A", messages[0][0])
        self.assertFalse(messages[0][1])

    def test_complete_region_does_not_waive_unrelated_partial_paths(self):
        paths = self.region("g4", "root0", "A") | {min(self.region("g4", "root0", "B-"))}
        messages = batch_messages({("g4", "root0"): BatchPaths(paths, dict.fromkeys(paths, 1))}, "")
        self.assertEqual([warning for _, warning in messages], [False, True])
        self.assertIn("1 个终端叶", messages[1][0])

    def test_competition_root_is_an_independent_closed_scope(self):
        paths = {min(retained_paths(read_manifest(), "g10SharpSharp", "root0", "competition"))}
        messages = batch_messages({("g10SharpSharp", "root0"): BatchPaths(paths, dict.fromkeys(paths, 1))}, "")
        self.assertEqual(len(messages), 1)
        self.assertIn(min(paths), messages[0][0])
        self.assertFalse(messages[0][1])

    def test_exception_requires_a_reason_and_only_applies_to_its_group(self):
        partial = set(sorted(self.region("g4", "root0", "A"))[:4])
        batches = {("g4", "root0"): BatchPaths(partial, dict.fromkeys(partial, 1)),
                   ("g6", "root0"): BatchPaths(partial, dict.fromkeys(partial, 1))}
        for reason in ("closeout", "compute", "budget"):
            with self.subTest(reason=reason):
                body = f"G6 batch exception g4/root0 {reason}: #83 已登记的范围与依据"
                self.assertEqual(
                    [warning for _, warning in batch_messages(batches, body)], [False, True]
                )
                self.assertEqual(
                    [warning for _, warning in batch_messages(batches, body.split(" 已")[0])],
                    [True, True],
                )

    def test_fork_fallback_reads_only_the_current_pull_request(self):
        body = "G6 batch exception g4/root0 closeout: #83 覆盖最后一批叶盒"
        with TemporaryDirectory() as directory:
            event = Path(directory) / "event.json"
            event.write_text("{}", encoding="utf-8")
            environment = {
                "GITHUB_EVENT_PATH": str(event),
                "GITHUB_REF": "refs/pull/105/merge",
                "GITHUB_REPOSITORY": "Phat-137/Schwartz-5PointEnergy",
            }
            with patch.dict(os.environ, environment), patch(
                "scripts.g6.check_batch.subprocess.run", return_value=CompletedProcess([], 0, stdout=body)
            ) as api:
                self.assertEqual(pull_request_body(), body)
                self.assertEqual(api.call_args.args[0][2], "repos/Phat-137/Schwartz-5PointEnergy/pulls/105")


if __name__ == "__main__":
    unittest.main()
