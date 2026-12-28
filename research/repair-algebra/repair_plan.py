#!/usr/bin/env python3
"""Read-only exact-content repair planner; no Git, network, or repository writes.

Snapshot identities are opaque optional strings. Paths absent from the supplied
scope are deliberately outside the result; unknown content must not be encoded
as null (null denotes known absence). Imports are collections of module names,
not replacement source files. The Python implementation mirrors the Lean
algebra; correspondence is tested, not formally verified.
"""
import argparse
import json
from pathlib import Path


def writes(base, head):
    if set(base) != set(head):
        raise ValueError("snapshots must cover the same declared scope")
    return {p: head[p] for p in base if base[p] != head[p]}


def conflicts(left, right):
    return sorted(p for p in left.keys() & right.keys() if left[p] != right[p])


def apply(edit, tree):
    if not edit.keys() <= tree.keys():
        raise ValueError("write leaves declared scope")
    return {**tree, **edit}


def canonical(names):
    if not all(isinstance(n, str) and n and n.isascii() for n in names):
        raise ValueError("expected nonempty ASCII module names")
    return sorted(set(names))


def first_order_error(names):
    for i in range(1, len(names)):
        if names[i-1] >= names[i]:
            return {"index": i, "previous": names[i-1], "current": names[i],
                    "kind": "duplicate" if names[i-1] == names[i] else "descending"}
    return None


def check_case(case, observed_head, observed_main):
    scope = case["scope"]
    if len(scope) != len(set(scope)) or not all(isinstance(p, str) for p in scope):
        raise ValueError("scope must be a unique path list")
    expected = set(scope)
    pin, snapshots = case["pins"], case["snapshots"]
    for tag in ("base", "head", "main"):
        if set(snapshots[tag]) != expected:
            raise ValueError(f"{tag}: incomplete scope")
        if any(v is not None and (not isinstance(v, str) or not v)
               for v in snapshots[tag].values()):
            raise ValueError(f"{tag}: invalid content identity")
    main, head = snapshots["main"], snapshots["head"]
    left, right = writes(snapshots["base"], head), writes(snapshots["base"], main)
    raw = conflicts(left, right)
    generated = set(case.get("generated_imports", []))
    manual = set(case.get("manual_imports", []))
    protected = set(case.get("protected", []))
    if not generated | manual | protected <= expected or generated & manual or protected & (generated | manual):
        raise ValueError("invalid scope designations")
    if any(p not in left for p in protected):
        raise ValueError("protected paths must be reviewed writes")
    report = {}
    resolved = set()
    after = snapshots.get("after")
    for p in sorted(generated | manual):
        seq = case["imports"]
        old, reviewed, current = (seq[tag][p] for tag in ("base", "head", "main"))
        # Only additions are proved by the name-union algebra. A removal or
        # altered import directive requires human review.
        added = sorted(set(reviewed) - set(old))
        removed_branch = sorted(set(old) - set(reviewed))
        removed_main = sorted(set(old) - set(current))
        allowed = not removed_branch and not removed_main
        candidate = canonical(current + added) if allowed else None
        observed = seq.get("after", {}).get(p)
        unsorted = seq.get("unsorted", {}).get(p)
        # Membership only for curated examples. Their ordering/header policy
        # is independent of mk_all; do not manufacture a file body.
        actual_matches = (canonical(observed) == candidate if p in manual else
                          observed == candidate) if observed is not None and candidate is not None else None
        item = {"kind": "generated" if p in generated else "curated",
                "additions": added, "branch_removals": removed_branch,
                "main_removals": removed_main, "candidate_names": candidate,
                "after_matches": actual_matches, "after_blob": after.get(p) if after else None}
        if unsorted is not None:
            item["intermediate_order_error"] = first_order_error(unsorted)
            item["intermediate_membership_matches"] = canonical(unsorted) == candidate
        if p in generated and allowed:
            resolved.add(p)
        report[p] = item
    unresolved = sorted(set(raw) - resolved)
    ordinary = expected - generated - manual
    # Never issue an automatic write for a conflicted ordinary path.
    exact_patch = {p: left[p] for p in sorted(left.keys() & ordinary) if p not in raw}
    expected_tree = apply(exact_patch, main)
    protected_receipt = {p: {"before": head[p], "after": after.get(p) if after else None,
                             "unchanged": (head[p] == after.get(p)) if after else None}
                         for p in sorted(protected)}
    cas_ok = observed_head == pin["head"] and observed_main == pin["main"]
    return {
        "pr": case.get("pr"),
        "scope_count": len(scope),
        "scope_is_partial": True,
        "expected_head": pin["head"], "observed_head": observed_head,
        "expected_main": pin["main"], "observed_main": observed_main,
        "cas": "MATCH" if cas_ok else "STALE_REJECT",
        "file_conflicts": raw,
        "unresolved_file_conflicts": unresolved,
        "unsafe_protected_conflicts": sorted(protected & set(raw)),
        "protected_receipts": protected_receipt,
        "exact_patch": exact_patch if cas_ok else None,
        "expected_ordinary_tree": {p: expected_tree[p] for p in sorted(ordinary)
                                   if p not in raw} if cas_ok else None,
        "imports": report,
        "requires_manual_review": bool(unresolved or manual),
        "publication_authorized": False,
        "semantic_ci_required": True,
        "next_steps": [
            "Reject stale expectations; reread exact branch and main pins."
            if not cas_ok else "Preserve reviewed file identities on the stated scope.",
            "Resolve ordinary conflicts manually; never overwrite a conflicting protected path.",
            "Regenerate generated imports with the repository's own generator; compare names/order.",
            "Check curated import and README changes by review, verify exact diff and run native CI.",
            "No write was performed; an authorized actor needs a fresh CAS at publication."
        ]
    }


def load_cases(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    vocab = data["module_names"]
    if canonical(vocab) != vocab:
        raise ValueError("fixture dictionary is not canonical")
    for case in data["cases"]:
        case["imports"] = {tag: {p: [vocab[i] for i in ids] for p, ids in files.items()}
                           for tag, files in case["imports"].items()}
    return data["cases"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON fixture or case collection")
    parser.add_argument("--case", type=int, required=True, help="case's PR number")
    parser.add_argument("--observed-head", required=True, help="read-back exact head ID")
    parser.add_argument("--observed-main", required=True, help="read-back exact main ID")
    args = parser.parse_args()
    cases = [c for c in load_cases(args.input) if c.get("pr") == args.case]
    if len(cases) != 1:
        parser.error("expected exactly one matching case")
    result = check_case(cases[0], args.observed_head, args.observed_main)
    print(json.dumps(result, indent=2, sort_keys=True))
    return 2 if result["cas"] == "STALE_REJECT" else 0


if __name__ == "__main__":
    raise SystemExit(main())
