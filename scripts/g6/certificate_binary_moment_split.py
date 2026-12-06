#!/usr/bin/env python3
"""Generate coordinate-bisection certificates with independent Lean replay modules."""

from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from shutil import copyfile
from subprocess import run
import sys
from tempfile import TemporaryDirectory
from textwrap import indent

from certificate_binary_moment_below import OUTPUT, SETTINGS, partition, render
from source_tree import load_source_tree


BASE_IMPORT = "FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay"


def subtrees(tree, limit, path=()):
    if tree.leaves <= limit:
        yield path, tree
        return
    for side, child in enumerate(tree.children):
        yield from subtrees(child, limit, path + ((tree.opcode, side),))


def file_groups(tree, limit):
    parts = sorted(subtrees(tree, limit), key=lambda item: item[1].leaves, reverse=True)
    groups = []
    sizes = []
    for path, subtree in parts:
        for i, size in enumerate(sizes):
            if size + subtree.leaves <= limit:
                groups[i].append((path, subtree))
                sizes[i] += subtree.leaves
                break
        else:
            groups.append([(path, subtree)])
            sizes.append(subtree.leaves)
    return groups


def join_subtrees(tree, imported, path=()):
    if path in imported:
        return imported[path]
    conclusions = [join_subtrees(child, imported, path + ((tree.opcode, side),))
                   for side, child in enumerate(tree.children)]
    glue = f"BinaryMomentReplay.strictOnBlock_of_split (b := boxAt {render(path)}) {tree.opcode}"
    arguments = indent("\n".join(conclusions), "  ")
    return f"({glue}\n{arguments})"


def split_root(source_file, namespace, potential, tree, limit):
    """Keep the original root geometry and final comparison when moving replay proofs."""
    root = source_file.stem
    source = source_file.read_text(encoding="utf-8")
    geometry_start = source.index("def rootPath :")
    options_start = source.index("set_option Elab.async false", geometry_start)
    options_end = source.index("\n\n", options_start) + 2
    lower_start = source.index("private theorem lower :", options_end)
    lower_end = source.index("\n", lower_start)
    tail_start = source.index("\ntheorem rootComparison :", lower_end)
    header = source[:geometry_start]
    options = source[options_start:options_end]
    geometry = source[geometry_start:options_start].replace("private abbrev boxAt", "abbrev boxAt", 1)
    end = f"end {namespace}.{root}\n"

    base = f"{root}Base"
    files = {base: header + geometry + end}
    imported = {}
    part_imports = []
    for i, group in enumerate(file_groups(tree, limit)):
        proofs = []
        conclusions = []
        for path, subtree in group:
            joined = partition(subtree, proofs, potential, path)
            name = f"subtree{len(imported)}"
            conclusions.append(f"theorem {name} : StrictOnBlock .{potential} (boxAt {render(path)}) :=\n"
                               + indent(joined, "  ") + "\n\n")
            imported[path] = name
        part = f"{root}Part{i}"
        files[part] = (header.replace(BASE_IMPORT, f"{namespace}.{base}", 1) + options
                       + "\n".join(proofs) + "\n" + "".join(conclusions) + end)
        part_imports.append(f"public import {namespace}.{part}")

    merged_header = header.replace(f"public import {BASE_IMPORT}", "\n".join(part_imports), 1)
    lower = source[lower_start:lower_end] + "\n" + indent(join_subtrees(tree, imported), "  ")
    files[root] = merged_header + options + lower + "\n" + source[tail_start:]
    return files


def write_split_batch(source, output, potential, paths, limit):
    batch = f"{potential}_root0_{paths[0]}"
    namespace = f"FivePointEnergy.Tasks.G6.Batches.{batch}"
    folder = output / batch
    folder.mkdir(parents=True, exist_ok=True)
    for path in paths:
        root = f"Root{path}.lean"
        original = source / batch / root
        tree = load_source_tree(original, coordinate_splits=True)
        if tree.leaves <= limit:
            copyfile(original, folder / root)
        else:
            for name, text in split_root(original, namespace, potential, tree, limit).items():
                (folder / f"{name}.lean").write_text(text, encoding="utf-8")
    for suffix in (".lean", ".json"):
        copyfile(source / (batch + suffix), output / (batch + suffix))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--width-weight", type=Fraction, required=True)
    parser.add_argument("--max-file-leaves", type=int, required=True)
    parser.add_argument("potential", choices=SETTINGS)
    parser.add_argument("paths", nargs="+")
    args = parser.parse_args()
    if args.max_file_leaves < 1:
        parser.error("--max-file-leaves must be positive")

    generator = Path(__file__).with_name("certificate_binary_moment_below.py")
    with TemporaryDirectory() as temp:
        run([sys.executable, "-B", str(generator), "--output", temp,
             "--width-weight", str(args.width_weight), args.potential, *args.paths], check=True)
        write_split_batch(Path(temp), args.output, args.potential, args.paths, args.max_file_leaves)


if __name__ == "__main__":
    main()
