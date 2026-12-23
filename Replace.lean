module
public import Corner
@[expose] public section
open Finset
namespace Piles

theorem tail_rows {j t : ℕ} (ht : t ≤ j) (D : ℤ) (hd : 0 ≤ D)
    (u : Finset (Idx j)) (hu : Chain (up (stair D)) u)
    (hrow : ∀ i ∈ u, t ≤ (cell i).1.val) :
    (∑ i ∈ u, stair D i) + (t*D+tri t) ≤ j*D+tri j := by
  let g : Idx j → Fin j := fun i => (cell i).1
  have hin : Set.InjOn g ↑u := by
    intro i hi l hl eq
    change (cell i).1 = (cell l).1 at eq
    by_contra ne
    rcases hu i hi l hl ne with h|h
    · have := (before h.1).2 eq
      have hv := h.2
      unfold stair at hv
      rw [eq] at hv
      omega
    · have := (before h.1).2 eq.symm
      have hv := h.2
      unfold stair at hv
      rw [eq] at hv
      omega
  let F := fun i : Fin j => D+i.val
  let e : Fin t ↪ Fin j := ⟨Fin.castLE ht, fun _ _ he => Fin.ext (congrArg (fun a : Fin j => a.val) he)⟩
  have dis : Disjoint (u.image g) (univ.map e) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,he⟩ := mem_map.mp hb
    have hh : l.val = (cell i).1.val := congrArg (fun a : Fin j => a.val) he
    have := hrow i hi
    omega
  have ht' : ∑ a ∈ univ.map e, F a = t*D+tri t := by
    rw [sum_map]
    change ∑ l : Fin t, (D+(l.val:ℤ)) = _
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  have hj' : ∑ a, F a = j*D+tri j := by
    unfold F
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  have hx : ∑ i ∈ u, stair D i ≤ ∑ i ∈ u.image g, F i := by
    rw [sum_image hin]
    exact sum_le_sum fun i _ => by unfold F g stair; omega
  rw [← ht',← hj']
  apply (add_le_add hx le_rfl).trans
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by unfold F; positivity

theorem replace_corner {j t q : ℕ} (ht : 2*t ≤ j) (hj : 0 < j)
    (space : j*j+q*q ≤ (j+1)*(j+1)+t*t)
    (D E : ℤ) (hd : (j:ℤ) ≤ D) (he : (q:ℤ) ≤ E) (sep : E+q ≤ D-j)
    (hc : (q:ℤ)*E+tri q ≤ t*D+tri t) :
    (j:ℤ)*D+tri j ∈ budgets (j+1)
      ((j:ℤ)*j*D-(t:ℤ)*t*(D-j+t)+(q:ℤ)*q*E) := by
  classical
  have htj : t ≤ j := by omega
  let emb : Cell t → Cell j := fun p =>
    (Fin.castLE htj p.1, ⟨j-t+p.2.val,by omega⟩)
  have hEmb : Function.Injective emb := by
    intro p r hh
    have h1 : p.1.val = r.1.val := congrArg (fun z : Cell j => z.1.val) hh
    have h2 : j-t+p.2.val = j-t+r.2.val := congrArg (fun z : Cell j => z.2.val) hh
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  let f : Cell t ↪ Idx j := ⟨fun p => finProdFinEquiv (emb p), finProdFinEquiv.injective.comp hEmb⟩
  have hf (p : Cell t) : cell (f p) = emb p := finProdFinEquiv.symm_apply_apply _
  let cut := univ.map f
  let v := univ \ cut
  have hcnt : cut.card = t*t := by simp [cut,Cell]
  have room : v.card+q*q ≤ (j+1)*(j+1) := by
    have hh := card_le_univ cut
    rw [hcnt,Fintype.card_fin] at hh
    unfold v
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hcnt]
    omega
  have hmass : ∑ i ∈ cut, stair D i = (t:ℤ)*t*(D-j+t) := by
    unfold cut
    rw [sum_map]
    have hval (p : Cell t) : stair D (f p) = value (D-j+t) 0 0 p := by
      unfold stair
      rw [hf]
      simp [emb,value,extra,Nat.cast_sub htj]
      ring
    simp_rw [hval]
    simpa using mass_value (D-j+t) (Nat.zero_le t) (by decide : 0 ≤ 0*0)
  obtain ⟨hx,mx,cx⟩ := stair_game hd
  obtain ⟨hy,my',cy⟩ := stair_game he
  have hv : ∑ i ∈ v, stair D i = (j:ℤ)*j*D-(t:ℤ)*t*(D-j+t) := by
    rw [← mx,← hmass]
    exact eq_sub_of_add_eq (sum_sdiff (subset_univ _))
  have edge (i : Idx j) : i.val < j*t ↔ (cell i).1.val < t := by
    have hh : i.val = (cell i).2.val + j*(cell i).1.val := by
      rw [← finProdFinEquiv_apply_val]
      exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply i).symm
    constructor
    · intro hi
      by_contra! bad
      have := Nat.mul_le_mul_left j bad
      omega
    · intro hi
      have := Nat.mul_le_mul_left j (show (cell i).1.val+1 ≤ t by omega)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
  rw [← hv,← my']
  refine surgery (Nat.succ_pos j) v (j*t) room (stair D) (stair E) hx hy ?_ _ _ cx cy ?_ ?_
  · intro i l
    unfold stair
    omega
  · intro u _ hu hs
    exact (add_le_add le_rfl hc).trans (tail_rows htj D (by omega) u hu
      (fun i hi => le_of_not_gt fun h => (not_lt_of_ge (hs i hi)) ((edge i).mpr h)))
  · intro u sub hu hs
    have small (i) (hi : i ∈ u) : (cell i).2.val < j-t := by
      have hr := (edge i).mp (hs i hi)
      by_contra! bad
      let p : Cell t := (⟨(cell i).1.val,hr⟩,⟨(cell i).2.val-(j-t),by omega⟩)
      apply (mem_sdiff.mp (sub hi)).2
      refine mem_map.mpr ⟨p,mem_univ _,?_⟩
      apply finProdFinEquiv.symm.injective
      change cell (f p) = cell i
      rw [hf]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [emb,p]; omega))
    have hin : Set.InjOn (fun i : Idx j => (cell i).2.val) ↑u := by
      intro i hi l hl eq
      by_contra ne
      have aux (i l : Idx j) (H : down (stair D) i l) (heq : (cell i).2 = (cell l).2) : False := by
        have h1 := before H.1
        have h2 := H.2
        unfold stair at h2
        rw [heq] at h2
        have := h1.1
        exact (h1.2 (Fin.ext (by omega))).ne heq
      exact (hu i hi l hl ne).elim (fun h => aux i l h (Fin.ext eq)) (fun h => aux l i h (Fin.ext eq.symm))
    have hsub : (u.image fun i => (cell i).2.val) ⊆ range (j-t) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (small i hi)
    have hc' := card_le_card hsub
    rw [card_image_of_injOn hin,card_range] at hc'
    have hsum : ∑ i ∈ u, stair D i ≤ ((j:ℤ)-t)*(D+t) := by
      refine (sum_le_sum (s := u) (fun i hi => show stair D i ≤ D+t by
        have := (edge i).mp (hs i hi)
        unfold stair
        omega)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    apply (add_le_add hsum hc).trans
    by_cases hz : t = 0
    · subst t
      have : 0 ≤ tri j := by rw [tri_eq]; omega
      simp [this,show tri 0 = 0 by simp [tri]]
    have hp := twice (show 0 < t by omega)
    have hj' := twice hj
    have hcomp : (t:ℤ)+1 ≤ j := by omega
    have hdiff := mul_le_mul_of_nonneg_right hcomp (show 0 ≤ (j:ℤ)-t by omega)
    linarith only [hp,hj',hdiff]

#print axioms replace_corner
end Piles
