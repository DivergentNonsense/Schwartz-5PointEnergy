"""Run the actual companion code from its tar archive using an installed JDK."""
import argparse
import ast
import re
from pathlib import Path, PurePosixPath
import subprocess
import tarfile
import tempfile

from exact_subtrees import counts, encode, sample_records

def render(tree):
    if isinstance(tree, str):
        return {"energy": "E", "upsilon": "S"}[tree]
    return "(" + str(tree[0]) + " " + " ".join(map(render, tree[1:])) + ")"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--java", default="java")
    parser.add_argument("--javac", default="javac")
    args = parser.parse_args()
    prefix = ("TBP", "6BigCalculation", "Main")
    with tempfile.TemporaryDirectory(prefix="fivepoint-author-") as temp:
        folder = Path(temp)
        with tarfile.open(args.archive) as source:
            for member in source.getmembers():
                path = PurePosixPath(member.name)
                if (member.isfile() and path.parts[:-1] == prefix and not path.name.startswith(".")
                        and path.suffix == ".java"):
                    (folder / path.name).write_bytes(source.extractfile(member).read())
        (folder / "AuthorSubtrees.java").write_bytes(Path(__file__).with_name("AuthorSubtrees.java").read_bytes())
        subprocess.run([args.javac, *[f.name for f in folder.glob("*.java")]], cwd=folder, check=True)
        for name, path, box, tree in sample_records():
            print(name, flush=True)
            result = subprocess.run([args.java, "-classpath", ".", "AuthorSubtrees", name,
                                     *(f"{component}:{child}" for component, child in path)],
                                    cwd=folder, check=True, capture_output=True, text=True)
            print(result.stdout, end="")
            lines = result.stdout.splitlines()
            source_coordinates = [ast.literal_eval(line) for line in lines[:4]]
            denominator, root = encode(box)
            expected_coordinates = [[i * (2**30 // denominator) for i in row] for row in root]
            source_counts = tuple(int(x) for x in re.findall(r"=(\d+)", lines[5]))
            if (source_coordinates != expected_coordinates or lines[4] != render(tree)
                    or counts(tree) != source_counts):
                raise ValueError(f"author replay differs from exact sample for {name}")


if __name__ == "__main__":
    main()
