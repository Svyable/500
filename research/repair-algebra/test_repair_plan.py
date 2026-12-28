import itertools
import unittest
from pathlib import Path
from repair_plan import (apply, writes, conflicts, canonical, first_order_error,
                         check_case, load_cases)

HERE = Path(__file__).resolve().parent
CASES = {c["pr"]: c for c in load_cases(HERE / "receipts.json")}


class RepairTests(unittest.TestCase):
    def test_exhaustive_three_way(self):
        trees = [dict(zip(("x", "y"), v)) for v in itertools.product([None, "a", "b"], repeat=2)]
        count = 0
        for base, head, main in itertools.product(trees, repeat=3):
            e, f = writes(base, head), writes(base, main)
            compatible = not conflicts(e, f)
            self.assertEqual(compatible, any(
                all(t[p] == v for p, v in e.items()) and
                all(t[p] == v for p, v in f.items()) for t in trees))
            for current in trees:
                self.assertEqual(compatible, apply(e, apply(f, current)) == apply(f, apply(e, current)))
                self.assertEqual(apply(e, apply(e, current)), apply(e, current))
            repair = apply(e, main)
            self.assertTrue(all(repair[p] == (head[p] if p in e else main[p]) for p in base))
            count += 1
        self.assertEqual(count, 729)

    def test_batch_permutations(self):
        t = {"x": None, "y": "old", "z": "keep"}
        edits = [{"x": "a"}, {"y": None}, {"x": "a", "z": "keep"}]
        for es in itertools.permutations(edits):
            out = t
            for e in es:
                out = apply(e, out)
            self.assertEqual(out, {"x": "a", "y": None, "z": "keep"})

    def test_canonical(self):
        self.assertEqual(canonical(["B", "C", "A", "B"]), ["A", "B", "C"])
        old, x, y = ["A", "D"], ["B", "B"], ["C", "A"]
        self.assertEqual(canonical(canonical(old+x)+y), canonical(canonical(old+y)+x))
        self.assertEqual(canonical(canonical(old+x)+x), canonical(old+x))
        self.assertEqual(first_order_error(["A", "C", "B", "D"])["kind"], "descending")

    def test_stale(self):
        c = CASES[985]
        p = check_case(c, "stale", c["pins"]["main"])
        self.assertEqual(p["cas"], "STALE_REJECT")
        self.assertIsNone(p["exact_patch"])
        self.assertFalse(p["publication_authorized"])

    def test_stale_main(self):
        c = CASES[985]
        self.assertEqual(check_case(c, c["pins"]["head"], "stale")["cas"], "STALE_REJECT")

    def test_differing_key_and_deletion(self):
        self.assertEqual(conflicts({"x": None}, {"x": "new"}), ["x"])
        self.assertEqual(conflicts({"x": None}, {"x": None}), [])

    def test_complete_scope_required(self):
        with self.assertRaises(ValueError):
            writes({"x": None}, {})

    def test_real_receipts(self):
        for pr, c in CASES.items():
            with self.subTest(pr=pr):
                p = check_case(c, c["pins"]["head"], c["pins"]["main"])
                self.assertEqual(p["cas"], "MATCH")
                self.assertTrue(all(x["unchanged"] for x in p["protected_receipts"].values()))
                self.assertTrue(all(x["after_matches"] for x in p["imports"].values()))
                self.assertTrue(p["semantic_ci_required"])
                self.assertFalse(p["publication_authorized"])
                self.assertEqual(p["unsafe_protected_conflicts"], [])

    def test_annuity_regression(self):
        c = CASES[985]
        p = check_case(c, c["pins"]["head"], c["pins"]["main"])
        for path in c["generated_imports"]:
            report = p["imports"][path]
            self.assertTrue(report["intermediate_membership_matches"])
            self.assertEqual(report["intermediate_order_error"]["kind"], "descending")
            self.assertEqual(report["after_matches"], True)
        self.assertEqual(p["imports"]["MathEconLib.lean"]["additions"],
                         ["MathEconLib.Decision.Annuity"])

    def test_curated_is_not_written(self):
        c = CASES[418]
        p = check_case(c, c["pins"]["head"], c["pins"]["main"])
        self.assertTrue(p["requires_manual_review"])
        self.assertNotIn("MathEconLibExamples.lean", p["exact_patch"])
        self.assertEqual(p["exact_patch"]["README.md"], c["snapshots"]["head"]["README.md"])

    def test_import_removal_stops_add_only_model(self):
        import copy
        c = copy.deepcopy(CASES[985])
        path = "MathEconLib.lean"
        c["imports"]["head"][path].remove(c["imports"]["base"][path][0])
        p = check_case(c, c["pins"]["head"], c["pins"]["main"])
        self.assertIsNone(p["imports"][path]["candidate_names"])
        self.assertIn(path, p["unresolved_file_conflicts"])


if __name__ == "__main__":
    unittest.main()
