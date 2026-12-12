"""Inspect a Lean 4.36 NDJSON export and replay the designated theorem roots."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


ROOTS = (
    "SpecialNumbers.Codes.answer",
    "SpecialNumbers.Codes.selected_monotone",
    "SpecialNumbers.Codes.code_iff",
    "SpecialNumbers.Codes.recover_least",
    "SpecialNumbers.Codes.reconstruct",
    "SpecialNumbers.Codes.decoded",
    "SpecialNumbers.Codes.residue_correction",
    "SpecialNumbers.Codes.corrected_recurrence",
    "SpecialNumbers.Codes.recover_indices",
    "SpecialNumbers.Codes.learn_indices",
    "SpecialNumbers.bounded_score_iff",
    "SpecialNumbers.score_monotone",
    "SpecialNumbers.digit_characterization",
    "SpecialNumbers.integer_bounded_score_iff",
    "SpecialNumbers.score_stabilizes_iff",
    "SpecialNumbers.cappedScore_monotone",
    "SpecialNumbers.positive_order_stabilization",
    "SpecialNumbers.algebraic_shared_order",
    "SpecialNumbers.algebraic_special",
    "SpecialNumbers.recurrent_indices_and_values_iff",
    "SpecialNumbers.special_closed_union",
    "SpecialNumbers.special_outside_null",
    "SpecialNumbers.special_volume",
    "SpecialNumbers.special_outside_meagre",
    "SpecialNumbers.special_dense",
    "SpecialNumbers.both_in_every_open",
    "SpecialNumbers.ratio_iff_windows",
    "SpecialNumbers.ratio_closed_union",
    "SpecialNumbers.fixed_ratio_liouville",
    "SpecialNumbers.Streams.reduce_ratio",
    "SpecialNumbers.fixed_ratio_complete",
    "SpecialNumbers.liouville_complete",
    "SpecialNumbers.special_complete",
    "SpecialNumbers.Geometric.special",
    "SpecialNumbers.geometric_dimension",
    "SpecialNumbers.special_dimension",
    "SpecialNumbers.Fast.mask_iff",
    "SpecialNumbers.Fast.short_seed",
    "SpecialNumbers.Fast.seedFits_iff",
    "SpecialNumbers.Fast.fastCost_eq",
    "SpecialNumbers.Fast.fast_stabilizes_iff",
    "SpecialNumbers.indices_forced",
    "SpecialNumbers.algebraic_of_small_weight",
    "SpecialNumbers.fixed_ratio_iff_rational",
    "SpecialNumbers.fixed_ratio_positive_dimension",
    "SpecialNumbers.fixed_ratio_outer_dimension",
    "SpecialNumbers.Fast.square_add",
    "SpecialNumbers.Fast.jumps_exact",
    "SpecialNumbers.Lattice.preserve_order",
    "SpecialNumbers.occurs_iff_arc",
    "SpecialNumbers.ratio_iff_arcs",
    "SpecialNumbers.atMost_iff_integer",
    "SpecialNumbers.order_one_iff",
    "SpecialNumbers.atMost_iff_code",
    "SpecialNumbers.Codes.chosen_monotone",
    "SpecialNumbers.Codes.bounded_answer",
    "SpecialNumbers.bounded_closed_union",
    "SpecialNumbers.bounded_complete",
    "SpecialNumbers.Golden.plus_forever",
    "SpecialNumbers.Golden.minus_forever",
    "SpecialNumbers.Golden.minus_two",
    "SpecialNumbers.Layers.Q_law",
    "SpecialNumbers.Layers.Q_witness",
    "SpecialNumbers.Layers.double_vandermonde",
    "SpecialNumbers.Layers.escape_within",
    "SpecialNumbers.Layers.far_symbol",
    "SpecialNumbers.Layers.Grid.exclude_word",
    "SpecialNumbers.Layers.Scene.separated_family",
    "SpecialNumbers.exact_order_dimension",
    "SpecialNumbers.exact_order_in_every_open",
    "SpecialNumbers.Layers.Driver.reduce",
    "SpecialNumbers.exact_order_difference",
    "SpecialNumbers.exact_order_complete",
    "SpecialNumbers.Fast.FullLaw.affine",
    "SpecialNumbers.AtMost.neg",
    "SpecialNumbers.special_neg",
    "SpecialNumbers.Layers.constant_error",
    "SpecialNumbers.Layers.shadow_hit",
    "SpecialNumbers.Layers.hit_or_far",
    "SpecialNumbers.Layers.Scene.oppose_word",
    "SpecialNumbers.opposite_order_dimension",
    "SpecialNumbers.Layers.Scene.translated_plan",
    "SpecialNumbers.same_successor_dimension",
    "SpecialNumbers.both_signs_ratio_dimension",
    "SpecialNumbers.pair_constraints",
    "SpecialNumbers.sign_pair_dimension",
    "SpecialNumbers.sign_pair_iff",
    "SpecialNumbers.kimberling23",
    "SpecialNumbers.special_abs",
    "SpecialNumbers.Agrees.history",
    "SpecialNumbers.same_prefix_opposite_answers",
    "SpecialNumbers.same_prefix_orders",
)
MAIN_ROOTS = (
    "SpecialNumbers.kimberling23",
    "SpecialNumbers.Codes.answer",
    "SpecialNumbers.Codes.selected_monotone",
    "SpecialNumbers.Codes.recover_least",
)
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def inspect_export(path: Path, roots: tuple[str, ...]) -> None:
    names: dict[int, str] = {0: ""}
    found: set[str] = set()
    axioms: set[str] = set()
    with path.open(encoding="utf-8") as f:
        meta = json.loads(next(f))["meta"]
        if meta["lean"]["version"] != "4.36.0":
            raise ValueError(f"unexpected Lean version {meta['lean']['version']}")
        for line in f:
            if not line.startswith(('{"in":', '{"thm":', '{"axiom":')):
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                stem = names[part["pre"]]
                leaf = str(part.get("str", part.get("i")))
                names[row["in"]] = f"{stem}.{leaf}" if stem else leaf
            elif "axiom" in row:
                axioms.add(names[row["axiom"]["name"]])
            elif "thm" in row:
                found.add(names[row["thm"]["name"]])
    if not axioms.issubset(ALLOWED) or not axioms:
        raise ValueError(f"unexpected axiom list {sorted(axioms)}")
    missing = set(roots) - found
    if missing:
        raise ValueError(f"the export omitted {sorted(missing)}")
    print("Exported theorems", *roots, sep="\n  ", flush=True)
    print("Axioms", ", ".join(sorted(axioms)), flush=True)


def check(path: Path, directory: Path, roots: tuple[str, ...], all_kernels: bool) -> None:
    inspect_export(path, roots)
    kernels = [("leanchecker", "--from-export", str(path))]
    if all_kernels:
        cfg = directory / "nanoda.json"
        cfg.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(path),
            "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
            "num_threads": 2, "nat_extension": True, "string_extension": True,
        }), encoding="utf-8")
        kernels.extend([
            ("leanchecker-paranoid", "--from-export", str(path)),
            ("lean4lean", "--import", str(path)),
            ("nanoda_bin", str(cfg)), ("con-leche", str(path)), ("con-ron", str(path)),
        ])
    for cmd in kernels:
        print(f"Replaying with {cmd[0]}", flush=True)
        subprocess.run(cmd, check=True)
        print(f"{cmd[0]} accepted the export", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="run all six bundled checking commands")
    parser.add_argument("--main", action="store_true", help="restrict the export to the main answer")
    args = parser.parse_args()
    os.chdir(Path(__file__).resolve().parents[1])
    printed = tuple(row.split()[-1] for row in Path("SpecialNumbers.lean").read_text(
        encoding="utf-8").splitlines() if row.startswith("#print axioms "))
    if printed != ROOTS or len(set(ROOTS)) != len(ROOTS) or not set(MAIN_ROOTS) <= set(ROOTS):
        raise ValueError("check the lists of theorem roots in SpecialNumbers.lean and check_export.py")
    roots = MAIN_ROOTS if args.main else ROOTS
    module = "SpecialNumbers.Answer" if args.main else "SpecialNumbers"
    with tempfile.TemporaryDirectory(prefix="special-numbers-") as tmp:
        folder = Path(tmp).resolve()
        output = folder / "theorems.ndjson"
        with output.open("wb") as stream:
            subprocess.run(["lake", "env", "leanexport", module, "--", *roots],
                           stdout=stream, check=True)
        # Find the checkers shipped with exactly the same toolchain as Lean.
        sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        os.environ["PATH"] = os.pathsep.join([str(Path(sysroot) / "bin"), os.environ["PATH"]])
        check(output, folder, roots, args.all)


if __name__ == "__main__":
    main()
