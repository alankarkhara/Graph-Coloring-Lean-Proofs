"""Validate the distribution's saved theorem inventories and nine-result index.
Fresh elaboration and dependency recomputation are performed by the two Lean
verifiers; this script checks named declarations against the archived inventory.
"""
import csv
import hashlib
from pathlib import Path
from collections import Counter

HOME = Path(__file__).resolve().parent
def require(condition, message):
    if not condition:
        raise RuntimeError(message)

allowed = {"Classical.choice", "propext", "Quot.sound", "Lean.ofReduceBool"}
expected = {"RC3": (649, 99), "NewProofs": (1077, 130)}
keys = {}
for root, counts in expected.items():
    dep = {}
    native = 0
    with (HOME / root / "trust.tsv").open() as stream:
        for mod, name, values in csv.reader(stream, delimiter="\t"):
            ax = set(filter(None, values.split(",")))
            require(ax <= allowed, "Unexpected dependency: " + name)
            require(name not in dep, "Duplicate declaration: " + name)
            require((HOME / root / (mod + ".lean")).is_file(), "Missing source: " + mod)
            dep[name] = mod
            native += int("Lean.ofReduceBool" in ax)
    require((len(dep), native) == counts, "Unexpected inventory counts: " + root)
    keys[root] = dep
    print(root, len(dep), "audited entries;", native, "with native evaluation")

seen = Counter()
with (HOME / "claims.tsv").open() as stream:
    for row in csv.DictReader(stream, delimiter="\t"):
        i = int(row["result"])
        root = row["root"]
        require(root == ("RC3" if i < 8 else "NewProofs"), "Wrong proof root")
        names = row["declarations"].split()
        require(bool(names), "Missing declaration list")
        for name in names:
            require(name in keys[root], "Missing declaration: " + name)
        seen[i] += 1
require(seen == Counter({**{i: 1 for i in range(1, 8)}, 8: 7, 9: 3}), "Unexpected mapping rows")
print(sum(seen.values()), "mapping rows across", len(seen), "numbered results")

with (HOME / "SOURCE_BLOBS.tsv").open() as stream:
    tracked = set()
    for row in csv.DictReader(stream, delimiter="\t"):
        path = row["path"]
        require(path not in tracked, "Duplicate provenance path: " + path)
        data = (HOME / path).read_bytes()
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(git_blob == row["git_blob_sha1"], "Source blob mismatch: " + path)
        require(hashlib.sha256(data).hexdigest() == row["sha256"], "Source SHA-256 mismatch: " + path)
        tracked.add(path)
    proof_sources = {p.relative_to(HOME).as_posix() for root in expected for p in (HOME / root).glob("*.lean")}
    require(proof_sources <= tracked, "Missing Lean source provenance")
    require({"RC3/trust.tsv", "NewProofs/trust.tsv", "claims.tsv"} <= tracked, "Missing map/inventory provenance")
print(len(tracked), "verbatim source files match recorded Git blobs and SHA-256 hashes")
print("Index/provenance checks passed; Lean replay and human statement review are separate.")
