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
    (fun e => hu.miss j (Ne.symm ij) (e.symm ▸ xj))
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
    (fun f => hu.miss j (Ne.symm ij) (f.symm ▸ xj))
    (fun f => hv.miss i ij (f.symm ▸ xi))
  have li : l ≠ i := by rintro rfl; exact r.2.1 (hu.hit.trans xi.symm)
  have lj : l ≠ j := by rintro rfl; exact r.2.2 (hv.hit.trans xj.symm)
  have lk : l ≠ k := by rintro rfl; exact r.1 e.symm
  have xl : x l = q l := by
    by_contra bad
    exact three _ _ _ _ (hu.miss _ li) (hv.miss _ lj) bad r
  have sub : ({l,k,i,j} : Finset _) ⊆ dirs C q := by
    intro a ma
    simp only [mem_insert,mem_singleton] at ma
    rcases ma with rfl|rfl|rfl|rfl
    · exact inside _ xl
    · exact inside _ xk
    · exact inside _ xi
    · exact inside _ xj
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
    apply disjoint_left.mpr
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
  have ja : j ≠ a := by rintro rfl; exact hx.miss _ (Ne.symm ij) (ea.trans hy.hit)
  have jb : j ≠ b := by rintro rfl; exact hx.miss _ (Ne.symm ij) (eb.trans hy.hit)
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
    (match_pair h pb ⟨ja,jb,(Ne.symm ij)⟩ ib hx hu xu hy hw yw ea e eb)

abbrev Window (n : ℕ) := Finset (Fin n) × W n

noncomputable def window (C : Finset (W n)) (q : W n) : Window n :=
  (dirs C q, fun i => if i ∈ dirs C q then 0 else q i)

def plane (S : Finset (Fin n)) (D : Finset (W n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    ∀ x ∈ D, ∀ y ∈ D, x i = y i → x j = y j → x = y

theorem slice_plane (h : Trifferent C) (d : (dirs C q).card = 4) (good : q ∉ faults C) :
    plane (dirs C q) (slice C (dirs C q) q) := by
  intro i mi j mj ij x mx y my ei ej
  have eq (u : W n) (ui : u i = q i) (uj : u j = q j) :
      u ∉ arms C q := by
    intro hit
    obtain ⟨k,_,mk⟩ := mem_biUnion.mp hit
    have t := in_row.mp mk
    exact ij ((Classical.byContradiction fun e => t.miss i e ui : i = k).trans
      (Classical.byContradiction fun e => t.miss j e uj : j = k).symm)
  by_cases ax : x ∈ arms C q
  · by_cases ay : y ∈ arms C q
    · exact arm_injective h good mi mj ij ax ay ei ej
    have cy := central h d my ay
    exact False.elim (eq x (ei.trans (cy i mi)) (ej.trans (cy j mj)) ax)
  have cx := central h d mx ax
  have ay := eq y (ei.symm.trans (cx i mi)) (ej.symm.trans (cx j mj))
  have sub : arms C q ⊆ slice C (dirs C q) q := arm_slice
  have cap : (slice C (dirs C q) q \ arms C q).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,arms_count h d]
    have := slice_count h d
    omega
  exact card_le_one.mp cap x (mem_sdiff.mpr ⟨mx,ax⟩) y (mem_sdiff.mpr ⟨my,ay⟩)

theorem missing (h : Trifferent C) (d : (dirs C q).card = 4) (good : q ∉ faults C)
    (m : (slice C (dirs C q) q).card = 8) (mi : i ∈ dirs C q) (mj : j ∈ dirs C q)
    (ij : i ≠ j) :
    (slice C (dirs C q) q).image (fun w => (w i,w j)) = univ.erase (q i,q j) := by
  have sub : arms C q ⊆ slice C (dirs C q) q := arm_slice
  have e := eq_of_subset_of_card_le sub (by rw [m,arms_count h d])
  rw [← e]
  apply eq_of_subset_of_card_le
  · intro z mz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mz
    obtain ⟨k,_,t⟩ := mem_biUnion.mp hx
    have u := in_row.mp t
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro bad
    have a := congrArg Prod.fst bad
    have b := congrArg Prod.snd bad
    by_cases ik : i = k
    · exact u.miss j (fun f => ij (ik.trans f.symm)) b
    exact u.miss i ik a
  · have inj : Set.InjOn (fun w : W n => (w i,w j)) (↑(arms C q) : Set (W n)) :=
      fun _ hx _ hy e' => arm_injective h good mi mj ij hx hy
        (congrArg Prod.fst e') (congrArg Prod.snd e')
    rw [card_image_of_injOn inj,arms_count h d,card_erase_of_mem (mem_univ _)]
    simp [Fintype.card_prod]

def canonical (v : Window n) : Prop :=
  v.1.card = 4 ∧ ∀ i ∈ v.1, v.2 i = 0

noncomputable def weight (C : Finset (W n)) (v : Window n) : ℕ :=
  let D := slice C v.1 v.2
  if canonical v ∧ plane v.1 D then
    if D.card = 8 then 1 else if D.card = 9 then 9 else 0
  else 0

noncomputable def regular (C : Finset (W n)) := holes C \ faults C

theorem data_at {v : Window n} (m : q ∈ regular C) (e : window C q = v) :
    q ∉ faults C ∧ dirs C q = v.1 ∧ canonical v ∧
    slice C (dirs C q) q = slice C v.1 v.2 ∧ ∀ i, i ∉ v.1 → q i = v.2 i := by
  obtain ⟨mq,g⟩ := mem_sdiff.mp m
  have d : (dirs C q).card = 4 := by
    by_contra ne
    exact g (mem_filter.mpr ⟨mq,Or.inl ne⟩)
  subst v
  refine ⟨g,rfl,⟨d,fun i hi => ite_eq_left hi⟩,?_,fun i hi => (ite_eq_right hi).symm⟩
  change slice C (dirs C q) q = slice C (dirs C q) (fun i => if i ∈ dirs C q then 0 else q i)
  unfold slice
  apply filter_congr
  intro x _
  exact ⟨fun f i hi => by simpa [hi] using f i hi, fun f i hi => by simpa [hi] using f i hi⟩

set_option maxHeartbeats 1200000 in
theorem multiplicity (h : Trifferent C) (v : Window n) :
    ((regular C).filter (fun q => window C q = v)).card ≤ weight C v := by
  let T := (regular C).filter (fun q => window C q = v)
  let D := slice C v.1 v.2
  change T.card ≤ weight C v
  rcases T.eq_empty_or_nonempty with emp|⟨q,mq⟩
  · simp [emp]
  have info (r : W n) (mr : r ∈ T) := data_at (mem_filter.mp mr).1 (mem_filter.mp mr).2
  obtain ⟨g,e,can,s,_⟩ := info q mq
  have d : (dirs C q).card = 4 := by rw [e]; exact can.1
  have pl := slice_plane h d g
  have sz := slice_count h d
  rw [s,e] at pl
  rw [s] at sz
  unfold weight
  dsimp only
  rw [ite_eq_left (And.intro can pl)]
  rcases sz with eight|nine
  · rw [ite_eq_left eight]
    have miss (r : W n) (mr : r ∈ T) (i j : Fin n) (mi : i ∈ v.1) (mj : j ∈ v.1) (ij : i ≠ j) :
        D.image (fun w => (w i,w j)) = univ.erase (r i,r j) := by
      obtain ⟨gr,er,_,sr,_⟩ := info r mr
      change (slice C v.1 v.2).image _ = _
      rw [← sr]
      exact missing h (by rw [er]; exact can.1) gr (by rw [sr]; exact eight)
        (by rw [er]; exact mi) (by rw [er]; exact mj) ij
    apply card_le_one.mpr
    intro r mr u mu
    funext i
    by_cases mi : i ∈ v.1
    · obtain ⟨j,mj,ji⟩ := exists_mem_ne (s := v.1) (by rw [can.1]; decide) i
      have ee := (miss r mr i j mi mj ji.symm).symm.trans (miss u mu i j mi mj ji.symm)
      by_contra neq
      have m : (r i,r j) ∈ (univ : Finset (Fin 3 × Fin 3)).erase (u i,u j) :=
        mem_erase.mpr ⟨fun bad => neq (congrArg Prod.fst bad),mem_univ _⟩
      rw [← ee] at m
      exact (mem_erase.mp m).1 rfl
    exact ((info r mr).2.2.2.2 i mi).trans ((info u mu).2.2.2.2 i mi).symm
  · rw [ite_eq_right (by omega : (slice C v.1 v.2).card ≠ 8),ite_eq_left nine]
    let fill (x : W n) : W n := fun i => if i ∈ v.1 then x i else v.2 i
    have sub : T ⊆ D.image fill := by
      intro r mr
      obtain ⟨_,er,_,sr,out⟩ := info r mr
      have dr : (dirs C r).card = 4 := by rw [er]; exact can.1
      have nd : ¬ D ⊆ arms C r := by
        intro bad
        have le := card_le_card bad
        rw [arms_count h dr] at le
        have : D.card = 9 := nine
        omega
      obtain ⟨x,mx,nx⟩ := not_subset.mp nd
      have ct := central h dr (by rw [sr]; exact mx) nx
      rw [er] at ct
      refine mem_image.mpr ⟨x,mx,?_⟩
      funext i
      unfold fill
      split
      next mi => exact ct _ mi
      next mi => exact (out _ mi).symm
    exact (card_le_card sub).trans (card_image_le.trans nine.le)

noncomputable def planeMass (C : Finset (W n)) : ℕ := ∑ v, weight C v

theorem census (h : Trifferent C) : (regular C).card ≤ planeMass C := by
  have le := sum_le_sum (s := univ) fun v _ => multiplicity h v
  have eq := sum_fiberwise (regular C) (window C) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  exact eq.symm.le.trans le

/-- Count the orthogonal arrays directly, with no reference to mask degrees on the right. -/
theorem plane_bound (h : Trifferent C) (hn : 64 ≤ n) :
    4 * (n:ℚ)*density C^2 + 19*density C ≤ 127 + (planeMass C : ℚ)/3^n := by
  have cnt := census h
  have sub : faults C ⊆ holes C := filter_subset _ _
  unfold regular at cnt
  rw [card_sdiff_of_subset sub] at cnt
  have le : ((holes C).card:ℚ) ≤ (faults C).card + (planeMass C:ℚ) := by
    exact_mod_cast (show (holes C).card ≤ (faults C).card + planeMass C by omega)
  have nz : 0 ≤ ∑ I, coll C I := sum_nonneg fun I _ => (coll_range C I).1
  have f : 3^n * density C = (C.card : ℚ) * 2^n := by
    unfold density
    rw [mul_left_comm,← mul_pow]
    norm_num
  have p := pow_pos (by norm_num : (0:ℚ) < 3) n
  have t : toll C * (4 * 3^n) = ((faults C).card : ℚ) :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) p).ne'
  apply (mul_le_mul_iff_left₀ p).mp
  rw [add_mul,add_mul,div_mul_cancel₀ _ p.ne']
  linarith only [mul_le_mul_of_nonneg_right (leading_gap h hn) p.le,t,le,nz,occupancy h,f]

theorem sparse_planes (h : Trifferent C) (hn : 64 ≤ n) (δ : ℚ)
    (sparse : (planeMass C:ℚ) ≤ (1-δ)*3^n) :
    (n:ℚ)*density C^2 ≤ 32 - δ/4 := by
  have le := (div_le_iff₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mpr sparse
  linarith only [plane_bound h hn,le,(density_bounds h).1]

end Contact399
