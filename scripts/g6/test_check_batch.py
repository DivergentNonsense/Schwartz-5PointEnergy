from collections import Counter
import os
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts.g6.check_batch import (
    BATCH_DIRECTORY, LEAF_DIRECTORY, batch_messages, count_lightweight_leaves,
    count_region_batches, pull_request_body,
)


class BatchSizeTests(unittest.TestCase):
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
        counts = Counter({"g4/root0": 499, "g6/root0": 500})
        self.assertEqual([warning for _, warning in batch_messages(counts, "")], [True, False])
        self.assertEqual(batch_messages(Counter(), ""), [])

    def test_counts_region_roster_paths_instead_of_lean_files(self):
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
            self.assertEqual(count_region_batches(project, paths), Counter({"g4/root0": 2}))

    def test_exception_requires_a_reason_and_only_applies_to_its_group(self):
        counts = Counter({"g4/root0": 4, "g6/root0": 2})
        for reason in ("closeout", "compute", "budget"):
            with self.subTest(reason=reason):
                body = f"G6 batch exception g4/root0 {reason}: #83 已登记的范围与依据"
                self.assertEqual(
                    [warning for _, warning in batch_messages(counts, body)], [False, True]
                )
                self.assertEqual(
                    [warning for _, warning in batch_messages(counts, body.split(" 已")[0])],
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
