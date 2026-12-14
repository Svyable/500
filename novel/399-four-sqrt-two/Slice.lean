module

public import Transport

@[expose] public section

/-! Four-coordinate slices forced by degree-four holes. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {q x y : W n} {a b i j : Fin n}

noncomputable def slice (C : Finset (W n)) (S : Finset (Fin n)) (q : W n) :=
  C.filter fun x => ∀ i, i ∉ S → x i ≠ q i

theorem hit_rest (h : Trifferent C) (mx : x ∈ C)
    (pi : PairAt C q i) (pj : PairAt C q j) (ij : i ≠ j)
    (xi : x i = q i) (xj : x j = q j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ x k = q k := by
  obtain ⟨u,_,hu,_⟩ := pi
  obtain ⟨v,_,hv,_⟩ := pj
  obtain ⟨k,r⟩ := h u hu.mem v hv.mem x mx (hu.ne hv ij)
    (fun e => hu.miss j ij.symm (e.symm ▸ xj))
    (fun e => hv.miss i ij (e.symm ▸ xi))
  have ki : k ≠ i := by rintro rfl; exact r.2.1 (hu.hit.trans xi.symm)
  have kj : k ≠ j := by rintro rfl; exact r.2.2 (hv.hit.trans xj.symm)
  exact ⟨k,ki,kj,Classical.byContradiction fun e => three _ _ _ _ (hu.miss _ ki) (hv.miss _ kj) e r⟩

/-- Two hits force all four. The second separation uses contacts agreeing at the third hit. -/
theorem hit_all (h : Trifferent C) (d : (dirs C q).card = 4)
    (mx : x ∈ slice C (dirs C q) q) (ij : i ≠ j)
    (xi : x i = q i) (xj : x j = q j) : ∀ k ∈ dirs C q, x k = q k := by
  obtain ⟨cx,av⟩ := mem_filter.mp mx
  have inside (k : Fin n) (hk : x k = q k) : k ∈ dirs C q := by
    by_contra e
    exact av k e hk
  have pi := mem_dirs.mp (inside i xi)
  have pj := mem_dirs.mp (inside j xj)
  obtain ⟨k,ki,kj,xk⟩ := hit_rest h cx pi pj ij xi xj
  have pk := mem_dirs.mp (inside k xk)
  obtain ⟨u,w,hu,hw,uw⟩ := pi
  obtain ⟨v,_,hv,_,_,e,_⟩ := orient h pj pk kj.symm
    (hu.miss _ ki) (hw.miss _ ki) (opposite h hu hw uw pk ki.symm)
  obtain ⟨l,r⟩ := h u hu.mem v hv.mem x cx (hu.ne hv ij)
    (fun f => hu.miss j ij.symm (f.symm ▸ xj))
    (fun f => hv.miss i ij (f.symm ▸ xi))
  have li : l ≠ i := by rintro rfl; exact r.2.1 (hu.hit.trans xi.symm)
  have lj : l ≠ j := by rintro rfl; exact r.2.2 (hv.hit.trans xj.symm)
  have lk : l ≠ k := by rintro rfl; exact r.1 e.symm
  have xl : x l = q l := by
    by_contra bad
    exact three _ _ _ _ (hu.miss _ li) (hv.miss _ lj) bad r
  have sub : ({l,k,i,j} : Finset _) ⊆ dirs C q := by
    simp [inside l xl,inside k xk,inside i xi,inside j xj]
  have eq := eq_of_subset_of_card_le sub (by simp [d,lk,li,lj,ki,kj,ij])
  rw [← eq]
  simp [xl,xk,xi,xj]

noncomputable def arms (C : Finset (W n)) (q : W n) :=
  (dirs C q).biUnion (row C q)

theorem in_row : x ∈ row C q i ↔ Touch C q i x := by
  rw [row,mem_filter]
  exact ⟨fun ⟨m,e,f⟩ => ⟨m,e,f⟩, fun t => ⟨t.mem,t.hit,t.miss⟩⟩

theorem arms_count (h : Trifferent C) (d : (dirs C q).card = 4) :
    (arms C q).card = 8 := by
  have dis : Set.PairwiseDisjoint (↑(dirs C q) : Set (Fin n)) (row C q) := by
    intro i _ j _ ij
    rw [disjoint_left]
    exact fun x hi hj => (in_row.mp hi).ne (in_row.mp hj) ij rfl
  have twoRows (i : Fin n) (mi : i ∈ dirs C q) : (row C q i).card = 2 := by
    obtain ⟨x,y,hx,hy,xy⟩ := mem_dirs.mp mi
    have eq : row C q i = {x,y} := by
      ext z
      simp only [in_row,mem_insert,mem_singleton]
      exact ⟨fun hz => unique_touch h hx hy hz xy, by rintro (rfl|rfl) <;> assumption⟩
    simp [eq,xy]
  rw [arms,card_biUnion dis,sum_congr rfl twoRows,sum_const,d]
  decide

theorem arm_slice : arms C q ⊆ slice C (dirs C q) q := by
  intro x m
  obtain ⟨i,mi,hx⟩ := mem_biUnion.mp m
  have t := in_row.mp hx
  exact mem_filter.mpr ⟨t.mem,fun k hk => t.miss k (fun e => hk (e.symm ▸ mi))⟩

theorem central (h : Trifferent C) (d : (dirs C q).card = 4)
    (m : x ∈ slice C (dirs C q) q) (no : x ∉ arms C q) :
    ∀ i ∈ dirs C q, x i = q i := by
  obtain ⟨cx,av⟩ := mem_filter.mp m
  obtain ⟨k,mk⟩ := card_pos.mp (show 0 < (dirs C q).card by omega)
  obtain ⟨i,xi⟩ := hole h (mem_dirs.mp mk) cx
  have mi : i ∈ dirs C q := by by_contra bad; exact av _ bad xi
  by_cases ht : ∀ j, j ≠ i → x j ≠ q j
  · exact False.elim (no (mem_biUnion.mpr ⟨i,mi,in_row.mpr ⟨cx,xi,ht⟩⟩))
  push Not at ht
  obtain ⟨j,ji,xj⟩ := ht
  exact hit_all h d m ji xj xi

theorem slice_count (h : Trifferent C) (d : (dirs C q).card = 4) :
    (slice C (dirs C q) q).card = 8 ∨ (slice C (dirs C q) q).card = 9 := by
  let D := slice C (dirs C q) q
  have small : (D \ arms C q).card ≤ 1 := by
    apply card_le_one.mpr
    intro x mx y my
    obtain ⟨sx,nx⟩ := mem_sdiff.mp mx
    obtain ⟨sy,ny⟩ := mem_sdiff.mp my
    have tx := central h d sx nx
    have ty := central h d sy ny
    obtain ⟨cx,ax⟩ := mem_filter.mp sx
    obtain ⟨cy,ay⟩ := mem_filter.mp sy
    obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (dirs C q).card by omega)
    obtain ⟨u,v,hu,hv,uv⟩ := mem_dirs.mp mi
    by_contra xy
    obtain ⟨j,r⟩ := h x cx y cy u hu.mem xy
      (fun e => nx (e.symm ▸ mem_biUnion.mpr ⟨i,mi,in_row.mpr hu⟩))
      (fun e => ny (e.symm ▸ mem_biUnion.mpr ⟨i,mi,in_row.mpr hu⟩))
    by_cases mj : j ∈ dirs C q
    · exact r.1 ((tx _ mj).trans (ty _ mj).symm)
    exact three _ _ _ _ (ax _ mj) (ay _ mj) (hu.miss j (fun e => mj (e.symm ▸ mi))) r
  have sub : arms C q ⊆ D := arm_slice
  rw [card_sdiff_of_subset sub] at small
  have := card_le_card sub
  have := arms_count h d
  change D.card = 8 ∨ D.card = 9
  omega

theorem not_twin (h : Trifferent C) (good : q ∉ faults C) (v : Valid C q a b i) :
    ¬ Twin C q a b i := by
  intro tw
  obtain ⟨A,D,B,E,X,Y,s⟩ := frame_exists h v.2.2.2 v.1 v.2.1 v.2.2.1
  obtain ⟨r,o⟩ := s.exists_other
  obtain ⟨rb,rx,rd,ry,ra,re⟩ := s.regroup o
  have vr : Valid C r a b i :=
    ⟨s.ab,s.ac,s.bc,⟨B,X,rb,rx,s.tb.ne s.tx s.bc⟩,⟨D,Y,rd,ry,s.td.ne s.ty s.ac⟩,
        ⟨A,E,ra,re,s.ta.ne s.te s.ab⟩⟩
  have dr := (small vr (s.no_extension h o tw)).2
  exact good (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun _ mx => hole h v.2.2.2.1 mx⟩,
    Or.inr ⟨a,b,i,v,r,o.1,vr,by omega⟩⟩)

theorem arm_injective (h : Trifferent C) (good : q ∉ faults C)
    (ma : a ∈ dirs C q) (mb : b ∈ dirs C q) (ab : a ≠ b)
    (mx : x ∈ arms C q) (my : y ∈ arms C q) (ea : x a = y a) (eb : x b = y b) :
    x = y := by
  obtain ⟨i,mi,rx⟩ := mem_biUnion.mp mx
  obtain ⟨j,mj,ry⟩ := mem_biUnion.mp my
  have hx := in_row.mp rx
  have hy := in_row.mp ry
  have pa := mem_dirs.mp ma
  have pb := mem_dirs.mp mb
  by_contra xy
  by_cases ij : i = j
  · subst j
    by_cases ia : i = a
    · exact opposite h hx hy xy pb (by exact fun e => ab (ia.symm.trans e)) eb
    exact opposite h hx hy xy pa ia ea
  have ia : i ≠ a := by rintro rfl; exact hy.miss _ ij (ea.symm.trans hx.hit)
  have ib : i ≠ b := by rintro rfl; exact hy.miss _ ij (eb.symm.trans hx.hit)
  have ja : j ≠ a := by rintro rfl; exact hx.miss _ ij.symm (ea.trans hy.hit)
  have jb : j ≠ b := by rintro rfl; exact hx.miss _ ij.symm (eb.trans hy.hit)
  have mate {u : W n} {k : Fin n} (t : Touch C q k u) (mk : k ∈ dirs C q) :
      ∃ w, Touch C q k w ∧ u ≠ w := by
    obtain ⟨v,w,tv,tw,vw⟩ := mem_dirs.mp mk
    by_cases e : u = v
    · subst u; exact ⟨w,tw,vw⟩
    exact ⟨v,tv,e⟩
  obtain ⟨u,hu,xu⟩ := mate hx mi
  obtain ⟨w,hw,yw⟩ := mate hy mj
  have e : u a = w a := by
    have := opposite h hx hu xu pa ia
    have := opposite h hy hw yw pa ja
    have := hx.miss a ia.symm
    have := hu.miss a ia.symm
    have := hw.miss a ja.symm
    omega
  exact not_twin h good ⟨ab,ia.symm,ib.symm,pa,pb,mem_dirs.mp mi⟩
    (match_pair h pb ⟨ja,jb,ij.symm⟩ ib hx hu xu hy hw yw ea e eb)

end Contact399
