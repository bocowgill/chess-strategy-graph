#!/usr/bin/env python3
"""Check standalone proof provenance, exact statement text, and source scope."""
import argparse
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
modules = root / "ChessPerfectPlay/Chess5154"
challenge = (root / "Challenge.lean").read_text()
manifest = json.loads((root / "source-provenance.json").read_text())
config = json.loads((root / "comparator.json").read_text())
parser = argparse.ArgumentParser()
parser.add_argument("--original", type=Path, help="original chess-perfect-play worktree")
args = parser.parse_args()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def normalized(text):
    return " ".join(text.split())

def decl(text, name, kind="def|abbrev|structure|inductive"):
    match = re.search(r"^(?:" + kind + r") " + re.escape(name) + r"\b[\s\S]*?(?=\n\n|\n(?:def|abbrev|structure|inductive|instance|theorem|noncomputable|variable|namespace|end)\b)", text, re.M)
    assert match, name
    return normalized(match.group())

# These are the complete non-axiomatic semantic dependencies of the claims.
definitions = {
    "StripPrimitives": ["Color", "Color.other", "PieceKind", "Piece", "StrictlyBetween"],
    "StripRules": ["Cell", "Grid", "Post", "side", "rangeOK", "on", "near", "row",
                   "slant", "between", "free", "direction", "pawnAttack", "attacks",
                   "threat", "motion", "allowed", "validKind", "update", "next",
                   "active", "mated", "Graph", "Holds"],
    "StripShape": ["slot", "wall", "stopper", "gate", "Camp", "bishop", "wk", "wb",
                   "wp", "bp", "bk", "lower", "pawns", "board", "state"],
    "StripRight": ["add"],
    "StripFamilies": ["left", "guard", "extras", "first", "second", "P", "Q", "bound"],
    "StripProgram": ["Rule", "Rule.take", "Rule.play", "white", "black", "Follows", "Plays"],
    "StripTiles": ["exact"],
}
for module, names in definitions.items():
    solution = (modules / (module + ".lean")).read_text()
    for name in names:
        assert decl(challenge, name) == decl(solution, name), name
for line in re.findall(r"^instance .*", challenge, re.M):
    assert line in (modules / "StripShape.lean").read_text(), line

expected = ["uniform", "drawnP", "drawnQ", "lowerP", "lowerQ", "upperP", "upperQ",
            "sharp_growth", "white_exact"]
assert config["challenge_module"] == "Challenge"
assert config["solution_module"] == "Solution"
assert config["theorem_names"] == ["Chess.Strip." + name for name in expected]
assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
assert set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}

def signature(text, name, inherited=False):
    match = re.search(r"^(?:@\[[^\]]+\] )?theorem " + re.escape(name) + r"\b[\s\S]*?(?=\s*:=)", text, re.M)
    assert match, name
    result = match.group().rstrip()
    if inherited:
        if name in ("lowerP", "lowerQ"):
            result = result.replace("theorem " + name + " ", "theorem " + name + " {m : ℕ} {G : Finset Post} ", 1)
        elif name in ("drawnQ", "upperQ"):
            result = result.replace("theorem " + name + " ", "theorem " + name + " {m : ℕ} ", 1)
    return normalized(result)

for record in manifest["targets"]:
    name = record["name"]
    ported = modules / record["source"]
    assert signature(challenge, name) == signature(ported.read_text(), name, inherited=True), name
    if args.original:
        source = args.original / "ChessPerfectPlay/Chess5154" / record["source"]
        assert signature(challenge, name) == signature(source.read_text(), name, inherited=True), name
assert [r["name"] for r in manifest["targets"]] == expected
assert re.findall(r"^theorem (\w+)", challenge, re.M) == expected
assert len(re.findall(r"^  sorry\s*$", challenge, re.M)) == len(expected)
assert re.findall(r"^(?:public )?import (.+)$", challenge, re.M) == ["Mathlib"]
assert len(challenge.encode()) <= 100 * 1024 and len(challenge.splitlines()) <= 1000

# The manifest includes every proof module and the extracted common primitives.
listed = {root / record["path"] for record in manifest["files"]}
listed.add(root / manifest["primitive_extraction"]["output"])
assert listed == set(modules.glob("*.lean"))
for record in manifest["files"]:
    assert digest(root / record["path"]) == record["ported_sha256"], record["path"]
    if args.original:
        assert digest(args.original / record["path"]) == record["sha256"], record["path"]
        source_text = (args.original / record["path"]).read_text()
        actual_text = (root / record["path"]).read_text()
        expected_text = re.sub(r"^import (.+)$", r"public import \1", source_text, flags=re.M)
        imports = list(re.finditer(r"^public import .+$", expected_text, re.M))
        first, last = imports[0].start(), imports[-1].end()
        expected_text = (expected_text[:first] + "module\n\n" + expected_text[first:last]
                         + "\n\n@[expose] public section" + expected_text[last:])
        if Path(record["path"]).stem == "StripRules":
            expected_text = expected_text.replace("import ChessPerfectPlay.Chess5154.Play",
                                                  "import ChessPerfectPlay.Chess5154.StripPrimitives", 1)
            original_direction = ("def direction (d : Color) (i j : ℕ) :=\n"
                                  "  match d with\n"
                                  "  | .white => j = i + 1\n"
                                  "  | .black => i = j + 1")
            refactored_direction = ("def direction (d : Color) (i j : ℕ) : Prop :=\n"
                                    "  Color.casesOn (motive := fun _ => Prop) d (j = i + 1) (i = j + 1)")
            assert expected_text.count(original_direction) == 1
            expected_text = expected_text.replace(original_direction, refactored_direction)
        aliases = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
                   "if_true": "ite_true", "if_false": "ite_false"}
        expected_text = re.sub(r"\b(if_pos|if_neg|if_true|if_false)\b",
                               lambda m: aliases[m.group()], expected_text)
        if Path(record["path"]).stem == "StripGrowth":
            expected_text = expected_text.replace("theorem visit (",
                                                  "set_option maxHeartbeats 1000000 in\ntheorem visit (", 1)
        assert actual_text == expected_text, record["path"]
extraction = manifest["primitive_extraction"]
assert digest(root / extraction["output"]) == extraction["ported_sha256"]
if args.original:
    for record in extraction["inputs"]:
        assert digest(args.original / record["path"]) == record["sha256"], record["path"]
    frozen = (args.original / "ChessPerfectPlay/Chess5154/Frozen.lean").read_text()
    primitive = (root / extraction["output"]).read_text()
    for name in definitions["StripPrimitives"]:
        assert decl(frozen, name) == decl(primitive, name), name
    play = (args.original / "ChessPerfectPlay/Chess5154/Play.lean").read_text()
    for name in ("Color.other_other", "Color.other_of_ne"):
        assert signature(primitive, name) == signature(play, name), name

for path in root.rglob("*.lean"):
    if ".lake" in path.parts:
        continue
    assert not path.is_symlink(), path
    source = path.read_text()
    assert re.search(r"^module\s*$", source, re.M), path
    assert len(source.splitlines()) <= 10000, path
    if path == root / "Challenge.lean":
        continue
    code = re.sub(r"/-[\s\S]*?-/", "", source)
    code = re.sub(r"--[^\n]*", "", code)
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool)\b|(?m:^\s*axiom\s)", code), path

print(f"PASS: all {len(listed)} standalone proof modules match final hashes")
if args.original:
    print("PASS: all original hashes, primitive declarations and permitted port transformations match")
print(f"PASS: {sum(map(len, definitions.values()))} Challenge declarations match solution definitions exactly")
print("PASS: all nine theorem signatures match the original and ported proof sources")
print(f"PASS: Challenge {len(challenge.splitlines())} lines, {len(challenge.encode())} bytes; only Mathlib imported")
print("PASS: module headers, file limits and source trust scan")
