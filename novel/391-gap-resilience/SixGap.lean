import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SixGapResilience
open Finset

def Admissible (U : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ U, x % p ≠ r

def starts (U : Finset ℕ) (g : ℕ) : Finset ℕ :=
  U.filter fun x => x+g ∈ U

def Hits (U : Finset ℕ) (g : ℕ) (D : Finset ℕ) : Prop :=
  ∀ x ∈ U, x+g ∈ U → x ∈ D ∨ x+g ∈ D

private abbrev unit210 (r : ℕ) : Prop :=
  r%2 ≠ 0 ∧ r%3 ≠ 0 ∧ r%5 ≠ 0 ∧ r%7 ≠ 0

private theorem normalized {U : Finset ℕ} (h : Admissible U) :
    ∃ t : ℕ, ∀ x ∈ U, unit210 ((x+t)%210) := by
  obtain ⟨a,ha,ha'⟩ := h 2 (by decide)
  obtain ⟨b,hb,hb'⟩ := h 3 (by decide)
  obtain ⟨c,hc,hc'⟩ := h 5 (by decide)
  obtain ⟨d,hd,hd'⟩ := h 7 (by decide)
  let t := 105*(2-a)+70*(3-b)+126*(5-c)+120*(7-d)
  refine ⟨t,fun x hx => ?_⟩
  have h2 := ha' x hx
  have h3 := hb' x hx
  have h5 := hc' x hx
  have h7 := hd' x hx
  unfold unit210
  dsimp [t]
  exact ⟨by omega,by omega,by omega,by omega⟩

private def gap (i : ℕ) : ℕ := if i=0 then 2 else if i=1 then 4 else 8

private def right : List (ℕ × ℕ) := [(11,2),(19,1),(23,2),(29,2),(37,1),(41,0),(43,1),(59,0),(71,0),(101,2),(109,1),(113,2),(149,2),(179,0),(191,2)]

private def route (r i : ℕ) : ℕ := if (r,i) ∈ right then gap i else 0

private def back : ℕ → ℕ × ℕ
  | 11 => (11,0)
  | 13 => (13,1)
  | 17 => (17,0)
  | 19 => (11,2)
  | 23 => (19,1)
  | 29 => (29,0)
  | 31 => (23,2)
  | 37 => (29,2)
  | 41 => (37,1)
  | 43 => (41,0)
  | 47 => (43,1)
  | 53 => (53,2)
  | 59 => (59,2)
  | 61 => (59,0)
  | 67 => (67,1)
  | 71 => (71,2)
  | 73 => (71,0)
  | 79 => (79,1)
  | 89 => (89,2)
  | 97 => (97,1)
  | 101 => (101,0)
  | 103 => (103,1)
  | 107 => (107,0)
  | 109 => (101,2)
  | 113 => (109,1)
  | 121 => (113,2)
  | 127 => (127,1)
  | 131 => (131,2)
  | 137 => (137,0)
  | 139 => (139,1)
  | 143 => (143,2)
  | 149 => (149,0)
  | 157 => (149,2)
  | 163 => (163,1)
  | 167 => (167,0)
  | 169 => (169,1)
  | 173 => (173,2)
  | 179 => (179,2)
  | 181 => (179,0)
  | 187 => (187,1)
  | 191 => (191,0)
  | 193 => (193,1)
  | 197 => (197,0)
  | 199 => (191,2)
  | 209 => (209,0)
  | _ => (0,3)

private theorem route_valid (r i : ℕ) :
    route r i = 0 ∨ route r i = gap i := by
  unfold route
  split <;> simp

private theorem inverse_table :
    ∀ (r : Fin 210) (i : Fin 3),
      unit210 r.val → unit210 ((r.val+gap i.val)%210) →
      back ((r.val+route r.val i.val)%210) = (r.val,i.val) := by
  decide +kernel

private def tagged (U : Finset ℕ) : Finset (ℕ × ℕ) :=
    ((starts U 2 ×ˢ {0}) ∪ (starts U 4 ×ˢ {1})) ∪ (starts U 8 ×ˢ {2})

private theorem tag_mem {U : Finset ℕ} {e : ℕ × ℕ} (h : e∈tagged U) :
    e.2<3 ∧ e.1∈U ∧ e.1+gap e.2∈U := by
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨hx,hi⟩ := mem_product.mp h
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have eq : e.2=0 := mem_singleton.mp hi
      exact ⟨by omega,hx,by simpa [gap,eq] using hy⟩
    · obtain ⟨hx,hi⟩ := mem_product.mp h
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have eq : e.2=1 := mem_singleton.mp hi
      exact ⟨by omega,hx,by simpa [gap,eq] using hy⟩
  · obtain ⟨hx,hi⟩ := mem_product.mp h
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    have eq : e.2=2 := mem_singleton.mp hi
    exact ⟨by omega,hx,by simpa [gap,eq] using hy⟩

private theorem tagged_card (U : Finset ℕ) :
    (tagged U).card = (starts U 2).card+(starts U 4).card+(starts U 8).card := by
  have d01 : Disjoint (starts U 2 ×ˢ ({0} : Finset ℕ)) (starts U 4 ×ˢ {1}) := by
    rw [disjoint_left]
    intro e h1 h2
    have h := mem_singleton.mp (mem_product.mp h1).2
    have h' := mem_singleton.mp (mem_product.mp h2).2
    omega
  have d012 : Disjoint ((starts U 2 ×ˢ ({0} : Finset ℕ)) ∪ (starts U 4 ×ˢ {1}))
      (starts U 8 ×ˢ {2}) := by
    rw [disjoint_left]
    intro e h1 h2
    have hh := mem_singleton.mp (mem_product.mp h2).2
    rcases mem_union.mp h1 with h|h
    · have he := mem_singleton.mp (mem_product.mp h).2
      omega
    · have he := mem_singleton.mp (mem_product.mp h).2
      omega
  unfold tagged
  rw [card_union_of_disjoint d012,card_union_of_disjoint d01,card_product,card_product,card_product]
  simp

/-- The mod-210 wheel gives one distinct endpoint for every gap-2,4,8 edge. -/
theorem wheel_bound (U : Finset ℕ) (ha : Admissible U) :
    (starts U 2).card+(starts U 4).card+(starts U 8).card ≤ U.card := by
  obtain ⟨t,ht⟩ := normalized ha
  let res := fun x : ℕ => (x+t)%210
  let f := fun e : ℕ × ℕ => e.1+route (res e.1) e.2
  have inv (e : ℕ × ℕ) (he : e∈tagged U) :
      back ((res e.1+route (res e.1) e.2)%210) = (res e.1,e.2) := by
    obtain ⟨hi,hx,hy⟩ := tag_mem he
    have h1 := ht e.1 hx
    have h2 := ht (e.1+gap e.2) hy
    have heq : (res e.1+gap e.2)%210=(e.1+gap e.2+t)%210 := by
      dsimp [res]; omega
    exact inverse_table ⟨res e.1,Nat.mod_lt _ (by decide)⟩ ⟨e.2,hi⟩ h1 (heq.symm ▸ h2)
  have hc : (tagged U).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn f
    · intro e he
      obtain ⟨_,hx,hy⟩ := tag_mem he
      change e.1+route (res e.1) e.2∈U
      rcases route_valid (res e.1) e.2 with h|h
      · simpa [h] using hx
      · simpa [h] using hy
    · intro e he d hd eq
      change e.1+route (res e.1) e.2=d.1+route (res d.1) d.2 at eq
      have hr : (res e.1+route (res e.1) e.2)%210 =
          (res d.1+route (res d.1) d.2)%210 := by
        have ht' := congrArg (fun z : ℕ => (z+t)%210) eq
        dsimp [res] at *
        omega
      have hb := congrArg back hr
      rw [inv e he,inv d hd] at hb
      have h1 := congrArg Prod.fst hb
      have h2 := congrArg Prod.snd hb
      change res e.1 = res d.1 at h1
      change e.2=d.2 at h2
      rw [h1,h2] at eq
      exact Prod.ext (by omega) h2
  rwa [tagged_card] at hc

def allGap (g : Fin 6) : ℕ := 2*(g.val+1)

/-- One of the six gaps can always be killed with at most floor(k/3) deletions. -/
theorem upper (U : Finset ℕ) (ha : Admissible U) :
    ∃ g : Fin 6, ∃ D ⊆ U, D.card ≤ U.card/3 ∧ Hits U (allGap g) D := by
  have h := wheel_bound U ha
  have existsSmall : ∃ g : Fin 6, (starts U (allGap g)).card ≤ U.card/3 := by
    by_contra! bad
    have a := bad (0 : Fin 6)
    have b := bad (1 : Fin 6)
    have c := bad (3 : Fin 6)
    change U.card/3 < (starts U 2).card at a
    change U.card/3 < (starts U 4).card at b
    change U.card/3 < (starts U 8).card at c
    omega
  obtain ⟨g,hg⟩ := existsSmall
  exact ⟨g,starts U (allGap g),filter_subset _ _,hg,
    fun x hx hy => Or.inl (mem_filter.mpr ⟨hx,hy⟩)⟩

private def block : Finset ℕ := {0,2,6,8,12,18,20,26,30}

private theorem block_small {x : ℕ} (hx : x∈block) : x≤30 := by
  simp [block] at hx
  omega

private theorem large_prime {U : Finset ℕ} {p : ℕ} (h : U.card<p) :
    ∃ r<p,∀ x∈U,x%p≠r := by
  have hl : (U.image (·%p)).card<(range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨r,mem_range.mp hr,fun x hx he => hn (mem_image.mpr ⟨x,hx,he⟩)⟩

private theorem block_admissible : Admissible block := by
  intro p hp
  by_cases h : p≤9
  · have h2 := hp.two_le
    interval_cases p
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
    · exact ⟨4,by decide,by decide⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
    · exact ⟨3,by decide,by decide⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 8) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 9) hp)
  · apply large_prime
    have hc : block.card=9 := by decide
    rw [hc]
    omega

private def first (g : Fin 6) (j : Fin 3) : ℕ :=
  match g.val,j.val with
  | 0,0 => 0
  | 0,1 => 6
  | 0,_ => 18
  | 1,0 => 2
  | 1,1 => 8
  | 1,_ => 26
  | 2,0 => 0
  | 2,1 => 2
  | 2,_ => 12
  | 3,0 => 0
  | 3,1 => 12
  | 3,_ => 18
  | 4,0 => 2
  | 4,1 => 8
  | 4,_ => 20
  | _,0 => 0
  | _,1 => 6
  | _,_ => 8

private def ep (g : Fin 6) (j : Fin 3) (b : Bool) : ℕ :=
  first g j + if b then allGap g else 0

private theorem ep_mem : ∀ (g : Fin 6) (j : Fin 3) (b : Bool), ep g j b ∈ block := by
  decide +kernel

private theorem ep_disjoint :
    ∀ (g : Fin 6) (j k : Fin 3) (a b : Bool), ep g j a=ep g k b → j=k := by
  decide +kernel

private theorem sep_inj {M i j x y : ℕ} (hM : 30<M)
    (hx : x≤30) (hy : y≤30) (he : M*i+x=M*j+y) : i=j ∧ x=y := by
  have hij : i=j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := Nat.mul_le_mul_left M (show i+1≤j by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    · have hh := Nat.mul_le_mul_left M (show j+1≤i by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
  exact ⟨hij,by rw [hij] at he; omega⟩

/-- At every cardinality 9m the universal upper bound is attained for all six gaps. -/
theorem attained (m : ℕ) :
    ∃ U : Finset ℕ, U.card=9*m ∧ Admissible U ∧
      ∀ g : Fin 6, ∀ D⊆U, Hits U (allGap g) D → 3*m≤D.card := by
  let M := 210*(9*m).factorial
  have hM : 30<M := by
    have hp := Nat.factorial_pos (9*m)
    dsimp [M]; omega
  let loc : ℕ × ℕ → ℕ := fun z => M*z.1+z.2
  let U := (range m ×ˢ block).image loc
  have hcard : U.card=9*m := by
    change ((range m ×ˢ block).image loc).card=9*m
    rw [card_image_of_injOn,card_product,card_range]
    · have hc : block.card=9 := by decide
      rw [hc]
      omega
    · intro x hx y hy h
      have hx' := block_small (mem_product.mp hx).2
      have hy' := block_small (mem_product.mp hy).2
      exact Prod.ext (sep_inj hM hx' hy' h).1 (sep_inj hM hx' hy' h).2
  have had : Admissible U := by
    intro p hp
    by_cases hpk : p≤9*m
    · obtain ⟨r,hr,hm⟩ := block_admissible p hp
      have hdiv : p∣M := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpk) 210
      refine ⟨r,hr,?_⟩
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have he : loc z %p=z.2%p := by
        dsimp [loc]
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hdiv]
        simp
      rw [he]
      exact hm _ (mem_product.mp hz).2
    · exact large_prime (by rw [hcard]; omega)
  refine ⟨U,hcard,had,?_⟩
  intro g D hD hh
  let bit : ℕ × ℕ → Bool := fun z =>
    if M*z.1 + first g ⟨z.2%3,Nat.mod_lt _ (by decide)⟩ ∈ D then false else true
  let f : ℕ × ℕ → ℕ := fun z =>
    M*z.1+ep g ⟨z.2%3,Nat.mod_lt _ (by decide)⟩ (bit z)
  have hc : (range m ×ˢ range 3).card≤D.card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hi := (mem_product.mp hz).1
      let j : Fin 3 := ⟨z.2%3,Nat.mod_lt _ (by decide)⟩
      have left : M*z.1+first g j∈U := by
        apply mem_image.mpr
        exact ⟨(z.1,first g j),mem_product.mpr ⟨hi,by simpa [ep] using ep_mem g j false⟩,rfl⟩
      have rr : M*z.1+first g j+allGap g∈U := by
        apply mem_image.mpr
        exact ⟨(z.1,ep g j true),mem_product.mpr ⟨hi,ep_mem g j true⟩,by simp [loc,ep,Nat.add_assoc]⟩
      have hit := hh _ left rr
      change M*z.1+ep g j (bit z)∈D
      by_cases h : M*z.1+first g j∈D
      · simp [bit,j,ep,h]
      · have r := hit.resolve_left h
        simpa [bit,j,ep,h,Nat.add_assoc] using r
    · intro x hx y hy he
      let j : Fin 3 := ⟨x.2%3,Nat.mod_lt _ (by decide)⟩
      let k : Fin 3 := ⟨y.2%3,Nat.mod_lt _ (by decide)⟩
      change M*x.1+ep g j (bit x)=M*y.1+ep g k (bit y) at he
      have h := sep_inj hM (block_small (ep_mem g j (bit x)))
        (block_small (ep_mem g k (bit y))) he
      have eq := congrArg Fin.val (ep_disjoint g j k (bit x) (bit y) h.2)
      have h1 := mem_range.mp (mem_product.mp hx).2
      have h2 := mem_range.mp (mem_product.mp hy).2
      change x.2%3=y.2%3 at eq
      exact Prod.ext h.1 (by omega)
  rw [card_product,card_range,card_range] at hc
  omega

theorem sharp_six (m : ℕ) :
    (∀ U : Finset ℕ, U.card=9*m → Admissible U →
      ∃ g : Fin 6, ∃ D⊆U, D.card≤3*m ∧ Hits U (allGap g) D) ∧
    (∃ U : Finset ℕ, U.card=9*m ∧ Admissible U ∧
      ∀ g : Fin 6, ∀ D⊆U, Hits U (allGap g) D → 3*m≤D.card) := by
  refine ⟨?_,attained m⟩
  intro U hU ha
  obtain ⟨g,D,hsub,hc,hh⟩ := upper U ha
  exact ⟨g,D,hsub,by rw [hU] at hc; omega,hh⟩

end SixGapResilience
#print axioms SixGapResilience.wheel_bound
#print axioms SixGapResilience.upper
#print axioms SixGapResilience.attained
#print axioms SixGapResilience.sharp_six

namespace SixGapResilience
open Finset

private def smallSeq : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 8 | 3 => 12 | 4 => 6 | 5 => 18
  | 6 => 20 | 7 => 26 | _ => 30

private def smallBlock (r : ℕ) : Finset ℕ := (range r).image smallSeq
private def extra (r : ℕ) : ℕ := if r<4 then 0 else if r<7 then 1 else 2

private theorem small_card : ∀ r : Fin 9, (smallBlock r.val).card=r.val := by decide +kernel
private theorem small_sub : ∀ r : Fin 9, smallBlock r.val ⊆ block := by decide +kernel

private def smallFirst (r : ℕ) (g : Fin 6) (j : Fin 3) : ℕ :=
  if r<7 then
    match g.val with
    | 0 => 0 | 1 => 8 | 2 => 2 | 3 => 0 | 4 => 2 | _ => 0
  else first g j

private def smallEp (r : ℕ) (g : Fin 6) (j : Fin 3) (b : Bool) : ℕ :=
  smallFirst r g j + if b then allGap g else 0

private theorem small_ep_mem : ∀ (r : Fin 9) (g : Fin 6) (j : Fin 3) (b : Bool),
    j.val<extra r.val → smallEp r.val g j b ∈ smallBlock r.val := by decide +kernel

private theorem small_ep_disj : ∀ (r : Fin 9) (g : Fin 6) (j k : Fin 3) (a b : Bool),
    j.val<extra r.val → k.val<extra r.val →
    smallEp r.val g j a=smallEp r.val g k b → j=k := by decide +kernel

private theorem extra_le (r : ℕ) : extra r≤3 := by
  unfold extra
  split <;> try omega
  split <;> omega

/-- Mixed blocks attain the candidate exact value for all cardinalities. -/
theorem mixed_attained (n : ℕ) :
    ∃ U : Finset ℕ, U.card=n ∧ Admissible U ∧
      ∀ g : Fin 6, ∀ D⊆U, Hits U (allGap g) D →
        3*(n/9)+extra (n%9)≤D.card := by
  let m := n/9
  let r := n%9
  let M := 210*n.factorial
  have hr : r<9 := by dsimp [r]; omega
  have hM : 30<M := by
    have hp := Nat.factorial_pos n
    dsimp [M]; omega
  let P := (range m ×ˢ block) ∪ ({m} ×ˢ smallBlock r)
  have pdis : Disjoint (range m ×ˢ block) ({m} ×ˢ smallBlock r) := by
    rw [disjoint_left]
    intro z hz hw
    have hl := mem_range.mp (mem_product.mp hz).1
    have he := mem_singleton.mp (mem_product.mp hw).1
    omega
  have pbound : ∀ z ∈ P, z.2 ∈ block := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact (mem_product.mp h).2
    · exact small_sub ⟨r,hr⟩ (mem_product.mp h).2
  let loc : ℕ × ℕ → ℕ := fun z => M*z.1+z.2
  let U := P.image loc
  have hcard : U.card=n := by
    change (P.image loc).card=n
    rw [card_image_of_injOn]
    · unfold P
      rw [card_union_of_disjoint pdis,card_product,card_product,card_range,card_singleton]
      have hc : block.card=9 := by decide
      have hs := small_card ⟨r,hr⟩
      change (smallBlock r).card=r at hs
      rw [hc,hs]
      dsimp [m,r]; omega
    · intro x hx y hy he
      exact Prod.ext (sep_inj hM (block_small (pbound x hx)) (block_small (pbound y hy)) he).1
        (sep_inj hM (block_small (pbound x hx)) (block_small (pbound y hy)) he).2
  have had : Admissible U := by
    intro p hp
    by_cases hpn : p≤n
    · obtain ⟨a,ha,hm⟩ := block_admissible p hp
      have hdiv : p∣M := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpn) 210
      refine ⟨a,ha,?_⟩
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have he : loc z %p=z.2%p := by
        dsimp [loc]
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hdiv]
        simp
      rw [he]
      exact hm _ (pbound z hz)
    · exact large_prime (by rw [hcard]; omega)
  refine ⟨U,hcard,had,?_⟩
  intro g D hD hh
  let J := (range m ×ˢ range 3) ∪ ({m} ×ˢ range (extra r))
  have jdis : Disjoint (range m ×ˢ range 3) ({m} ×ˢ range (extra r)) := by
    rw [disjoint_left]
    intro z hz hw
    have hl := mem_range.mp (mem_product.mp hz).1
    have he := mem_singleton.mp (mem_product.mp hw).1
    omega
  let jof (z : ℕ × ℕ) : Fin 3 := ⟨z.2%3,by omega⟩
  let endpoint (z : ℕ × ℕ) (b : Bool) : ℕ :=
    if z.1<m then ep g (jof z) b else smallEp r g (jof z) b
  have jcase (z : ℕ × ℕ) (hz : z∈J) :
      (z.1<m ∧ z.2<3) ∨ (z.1=m ∧ z.2<extra r) := by
    rcases mem_union.mp hz with h|h
    · exact Or.inl ⟨mem_range.mp (mem_product.mp h).1,mem_range.mp (mem_product.mp h).2⟩
    · exact Or.inr ⟨mem_singleton.mp (mem_product.mp h).1,mem_range.mp (mem_product.mp h).2⟩
  have jlt (z : ℕ × ℕ) (hz : z∈J) : z.2<3 := by
    rcases jcase z hz with h|h
    · exact h.2
    · have := extra_le r; omega
  have p_mem (z : ℕ × ℕ) (hz : z∈J) (b : Bool) : (z.1,endpoint z b)∈P := by
    rcases jcase z hz with ⟨hi,hj⟩|⟨hi,hj⟩
    · apply mem_union.mpr
      exact Or.inl (mem_product.mpr ⟨mem_range.mpr hi,by simpa [endpoint,hi] using ep_mem g (jof z) b⟩)
    · have hnot : ¬z.1<m := by omega
      have hj' : (jof z).val<extra r := by
        change z.2%3<extra r
        have := jlt z hz
        omega
      apply mem_union.mpr
      exact Or.inr (mem_product.mpr ⟨mem_singleton.mpr hi,by
        simpa [endpoint,hnot] using small_ep_mem ⟨r,hr⟩ g (jof z) b hj'⟩)
  have epdiff (z : ℕ × ℕ) : endpoint z false+allGap g=endpoint z true := by
    by_cases hi : z.1<m <;> simp [endpoint,hi,ep,smallEp]
  let bit (z : ℕ × ℕ) : Bool := if M*z.1+endpoint z false∈D then false else true
  let f (z : ℕ × ℕ) : ℕ := M*z.1+endpoint z (bit z)
  have hc : J.card≤D.card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have left : M*z.1+endpoint z false∈U :=
        mem_image.mpr ⟨(z.1,endpoint z false),p_mem z hz false,rfl⟩
      have right : M*z.1+endpoint z true∈U :=
        mem_image.mpr ⟨(z.1,endpoint z true),p_mem z hz true,rfl⟩
      have rr : M*z.1+endpoint z false+allGap g∈U := by
        rw [Nat.add_assoc,epdiff]
        exact right
      have hit := hh _ left rr
      change M*z.1+endpoint z (bit z)∈D
      by_cases h : M*z.1+endpoint z false∈D
      · simp [bit,h]
      · have ht := hit.resolve_left h
        rw [Nat.add_assoc,epdiff] at ht
        simpa [bit,h] using ht
    · intro x hx y hy he
      change M*x.1+endpoint x (bit x)=M*y.1+endpoint y (bit y) at he
      have eq := sep_inj hM (block_small (pbound _ (p_mem x hx (bit x))))
        (block_small (pbound _ (p_mem y hy (bit y)))) he
      have hj : jof x=jof y := by
        by_cases hi : x.1<m
        · have hyi : y.1<m := by omega
          exact ep_disjoint g (jof x) (jof y) (bit x) (bit y) (by simpa [endpoint,hi,hyi] using eq.2)
        · have hyi : ¬y.1<m := by omega
          have hxx : x.2<extra r := by rcases jcase x hx with h|h <;> omega
          have hyy : y.2<extra r := by rcases jcase y hy with h|h <;> omega
          have hxj : (jof x).val<extra r := by change x.2%3<extra r; have := jlt x hx; omega
          have hyj : (jof y).val<extra r := by change y.2%3<extra r; have := jlt y hy; omega
          exact small_ep_disj ⟨r,hr⟩ g (jof x) (jof y) (bit x) (bit y) hxj hyj
            (by simpa [endpoint,hi,hyi] using eq.2)
      have hval := congrArg Fin.val hj
      change x.2%3=y.2%3 at hval
      have := jlt x hx
      have := jlt y hy
      exact Prod.ext eq.1 (by omega)
  unfold J at hc
  rw [card_union_of_disjoint jdis,card_product,card_product,card_range,card_range,card_singleton,card_range] at hc
  simpa [m,r,Nat.mul_comm] using hc

#print axioms mixed_attained
end SixGapResilience
