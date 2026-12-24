#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 controls.py
python3 -O controls.py
python3 equality_controls.py
python3 -O equality_controls.py
python3 a2_controls.py
python3 -O a2_controls.py
python3 a2_dichotomy_controls.py
python3 -O a2_dichotomy_controls.py
python3 a2_small_controls.py
python3 -O a2_small_controls.py
python3 a2_bk3_controls.py
python3 -O a2_bk3_controls.py
export PATH="$HOME/.elan/bin:$PATH"
lean --version | grep -F 'version 4.36.0'
if grep -En '\b(sorry|sorryAx|admit|native_decide|axiom)\b' Edwards.lean Equality.lean A2.lean; then exit 1; fi
lean -DwarningAsError=true Edwards.lean | tee audit.log
lean -DwarningAsError=true Equality.lean | tee -a audit.log
lean -DwarningAsError=true A2.lean | tee -a audit.log
python3 - <<'PY'
import re, pathlib
log = pathlib.Path('audit.log').read_text()
for name in ('neighbourhood_pages_eq neighbourhood_pages_le pageSum_le '
             'eqCount_add_deg eqSum_add_two_mul_deg_sq weightedSum_le '
             'weightedSum_eq_quad length_mul_pageSum_eq_quad '
             'length_mul_pageSum_le bk_pos_of_gt_quarter edwards '
             'edwards_six_mul_bk_gt edwards_unconditional_false '
             'degreeVariance_add pageDeficitSum_add triangleExcess_add '
             'edwards_stability edwards_stability_bounds '
             'edwards_equality_structure complete3Partite_arithmetic').split():
    match = re.search(r"'Erdos80Edwards\." + name + r"' depends on axioms: \[([^\]]*)\]", log)
    if ("'Erdos80Edwards." + name + "' does not depend on any axioms") in log:
        continue
    if not match or set(match[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Missing or unexpected dependencies for ' + name)
for name in ('triangle_only_add exists_triangle nonPages_eq a_even '
             'equality_params a_zero_classification '
             'small_n_params common_nbr_independent pairCount_eq '
             'pair_part_independent nbr_only_eq only_vertex_adj_pair '
             'nbr_other_only_eq a_two_triangle_partition').split():
    match = re.search(r"'Erdos80Equality\." + name + r"' depends on axioms: \[([^\]]*)\]", log)
    if ("'Erdos80Equality." + name + "' does not depend on any axioms") in log:
        continue
    if not match or set(match[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Missing or unexpected dependencies for ' + name)
for name in ('a2_nonedge_lambda_bounds a2_intermediate_excluded '
             'a2_intermediate_excluded_small '
             'a2_intermediate_excluded_of_ge_four '
             'a2_lambda_dichotomy a2_lambda_ne_two_bk_add_one '
             'a2_bk_two_lambda a2_bk_three_lambda').split():
    match = re.search(r"'Erdos80A2\." + name + r"' depends on axioms: \[([^\]]*)\]", log)
    if ("'Erdos80A2." + name + "' does not depend on any axioms") in log:
        continue
    if not match or set(match[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Missing or unexpected dependencies for ' + name)
print('axiom audit PASS (standard three only)')
PY
rm -f audit.log
