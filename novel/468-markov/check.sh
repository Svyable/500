#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe' Markov.lean Norm.lean Coupled.lean Cross.lean Realize.lean Slope.lean First.lean Gap.lean Glue.lean Decode.lean Reverse.lean Mixed.lean Fourth.lean Levels.lean Audit.lean; then exit 1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean -DwarningAsError=true -o "$tmp/Markov.olean" Markov.lean
lean -DwarningAsError=true -o "$tmp/Norm.olean" Norm.lean
lean -DwarningAsError=true -o "$tmp/Coupled.olean" Coupled.lean
lean -DwarningAsError=true -o "$tmp/Cross.olean" Cross.lean
lean -DwarningAsError=true -o "$tmp/Realize.olean" Realize.lean
lean -DwarningAsError=true -o "$tmp/Slope.olean" Slope.lean
lean -DwarningAsError=true -o "$tmp/First.olean" First.lean
lean -DwarningAsError=true -o "$tmp/Gap.olean" Gap.lean
lean -DwarningAsError=true -o "$tmp/Glue.olean" Glue.lean
lean -DwarningAsError=true -o "$tmp/Decode.olean" Decode.lean
lean -DwarningAsError=true -o "$tmp/Reverse.olean" Reverse.lean
lean -DwarningAsError=true -o "$tmp/Mixed.olean" Mixed.lean
lean -DwarningAsError=true -o "$tmp/Fourth.olean" Fourth.lean
lean -DwarningAsError=true -o "$tmp/Levels.olean" Levels.lean
lean -DwarningAsError=true -o "$tmp/Audit.olean" Audit.lean | tee "$tmp/log"
decls=(
  Markov.unique Markov.unique_scaled instanceFive
  Markov.collision_bound Markov.unique_coupled instanceCoupled coverage_limit
  Markov.collision_three Markov.unique_three Markov.cross_bound Markov.unique_cross
  Markov.collision_cofactors Markov.unique_cofactors close_previous_escape joint_example size_escape
  Markov.no_signed_box kill196418 Markov.triple_iff_root Markov.same_slope_iff
  Markov.first_exists Markov.hit_ray Markov.first_test Markov.first_hit_reduction
  Markov.paired_norms Markov.squares_iff Markov.pass_gap Markov.exclude_pair Markov.pass_spacing
  Markov.unique_power Markov.unique_gap3 gap_example gap_example_two gap_roots
  Markov.det_forced Markov.recover Markov.joint_iff Markov.assemble
  Markov.paired_iff_collision Markov.paired_iff_two_pass
  Markov.unpack Markov.balanced_impossible Markov.single_iff_paired
  Markov.single_iff_collision Markov.single_iff_two_pass
  Markov.mate_exact Markov.reverse_exact Markov.seedOfTest Markov.scan_iff_paired
  Markov.scan_iff_collision Markov.scan_iff_two_pass Markov.chain_impossible
  Markov.no_chain_link Markov.norms_without_link Markov.reject41693
  Markov.assembleExact Markov.link_mixed Markov.mixed_quotients Markov.unique_sign
  Markov.crossed_rejected Markov.packet_iff_collision Markov.packet_iff_scan Markov.link_separation
  Markov.fourth_identity Markov.fourth_steps Markov.fourth_order Markov.fourth_gap
  Markov.product_gap Markov.scaled_gap Markov.packet_bounds Markov.collision_fourth
  Markov.unique_band band_example
  Markov.score_sign Markov.entry_separates Markov.entry_test
  Markov.shell_iff Markov.unique_entry Markov.unique_shell Markov.entry_bound Markov.shell_complete
  Markov.entry_realized Markov.small_entry Markov.shifts Markov.unique_below29 Markov.unique_score29
)
grep -Fxq "'diagonal_control' depends on axioms: [propext]" "$tmp/log"
grep -Fxq "'Markov.entry_mod' depends on axioms: [propext, Quot.sound]" "$tmp/log"
for decl in "${decls[@]}"; do
  grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log"
done
leanchecker -v Markov
leanchecker -v Norm
leanchecker -v Coupled
leanchecker -v Cross
leanchecker -v Realize
leanchecker -v Slope
leanchecker -v First
leanchecker -v Gap
leanchecker -v Glue
leanchecker -v Decode
leanchecker -v Reverse
leanchecker -v Mixed
leanchecker -v Fourth
leanchecker -v Levels
leanchecker -v Audit
printf '%s\n' 'import Audit' 'example {a b : Nat} (h : Markov.Triple a b 13782649) : b = 135138 := (instanceFive h).2' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Wrong second coordinate rejected."
printf '%s\n' 'import Audit' 'example {a b : Nat} (h : Markov.Triple a b 48928105) : b = 37667 := (instanceCoupled h).2' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Wrong coupled coordinate rejected."
printf '%s\n' 'import Audit' 'example {a b : Nat} (h : Markov.Triple a b 111242465) : b = 1278819 := (joint_example h).2' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Wrong joint coordinate rejected."
sed 's/(18756,128557)/(18757,128557)/' Realize.lean > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -Fq 'Tactic `decide` proved that the proposition' "$tmp/badlog"
echo "Corrupted orientation certificate rejected."
printf '%s\n' 'import Gap' 'example : Markov.Gap3 205272962 (1682*1682) 12998 := by unfold Markov.Gap3; decide' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -Fq 'Tactic `decide` proved that the proposition' "$tmp/badlog"
echo "Off-grid gap certificate rejected."
sed 's/gap : q < r/gap : q ≤ r/' Glue.lean > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Non-strict orientation rejected."
sed 's/r % (12\*m) \/ 8/r % (12*m) \/ 7/' Decode.lean > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'rewrite.*failed' "$tmp/badlog"
echo "Wrong residue decoder rejected."
sed 's/r\*r-64\*B\*B/r*r-63*B*B/' Reverse.lean > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -Eqi 'unsolved goals|rewrite.*failed|simp argument is unused' "$tmp/badlog"
echo "Corrupted reverse discriminant rejected."
sed 's/3\*m+2 ∣ m\*m+(u-v)\*(w-z)/3*m+2 ∣ m*m+(u-v)*(z-w)/' Mixed.lean > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -Eqi 'rewrite.*failed|type mismatch' "$tmp/badlog"
echo "Duplicated companion sign rejected."
printf '%s\n' 'import Audit' 'example {a b : Nat} (h : Markov.Triple a b 4434764269) : a=89 ∧ b=16609837 := band_example h' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Missing band hypothesis rejected."
printf '%s\n' 'import Audit' 'example {a b c d m : Nat} (hm : 2 ≤ m) (h : Markov.Triple a b m) (g : Markov.Triple c d m) (l : Markov.entry a b m < 29) : a=c ∧ b=d := Markov.unique_below29 hm h g l' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Missing second level bound rejected."
