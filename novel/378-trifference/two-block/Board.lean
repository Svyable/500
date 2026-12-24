import Sound
namespace Trifference.ThreeBlock.Matrix
open Finset
open scoped Classical
set_option autoImplicit false

private theorem encode (d : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < d) :
    ∃ x : ℕ, x < 2^d ∧ ∀ i, x.testBit i = true ↔ i ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Nat.two_pow_pos _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x,_,hx⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi))
    refine ⟨(x ||| 2^a) % 2^d, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    intro i
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_two_pow,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq,hx,mem_insert]
    constructor
    · rintro ⟨_,h|h⟩
      · exact .inr h
      · exact .inl h.symm
    · intro h
      exact ⟨hs i (mem_insert.mpr h),h.symm.imp_right Eq.symm⟩

variable {Y X : Type*} {d : ℕ} {u outside : Finset Y} {a c : Y → X} {b : Y → ℕ}
  {colors tags : Finset X}

structure Board (d : ℕ) (u outside : Finset Y) (a : Y → X) (b : Y → ℕ) (c : Y → X)
    (colors tags : Finset X) : Prop where
  width : colors.card = 10-d
  nine : tags.card = 9
  row : ∀ x ∈ u, b x < d
  col : ∀ x ∈ u, c x ∈ colors
  tag : ∀ x ∈ u, a x ∈ tags
  ocol : ∀ x ∈ outside, c x ∈ colors
  otag : ∀ x ∈ outside, a x ∈ tags
  cell : ∀ x ∈ u, ∀ y ∈ u, b x = b y → c x = c y → x = y
  matchRow : ∀ x ∈ u, ∀ y ∈ u, a x = a y → b x = b y → x = y
  cross : ∀ x ∈ u, ∀ y ∈ u, ∀ z ∈ u, a x = a y → b y = b z → c z = c x → x = y
  distinct : ∀ x ∈ outside, ∀ y ∈ outside, a x = a y → c x = c y → x = y
  missed : ∀ x ∈ outside, ∀ y ∈ u, ∀ z ∈ u, a x = a y → b y = b z → c z = c x → False

private theorem best_le {d z t i x : ℕ} {L : List ℕ}
    (hx : x ∈ L) (eq : x &&& t = 2^i) : fee d z x i ≤ best d z t i L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rw [best]
    rcases List.mem_cons.mp hx with rfl|hy
    · exact le_max_of_le_left (by rw [ite_eq_left eq])
    · exact le_max_of_le_right (ih hy)

private theorem listSum {D : Type*} (s : Finset D) (f : D → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  rw [← List.sum_toFinset f s.nodup_toList,toList_toFinset]

private theorem value_eq {col : X → ℕ} {L : List ℕ}
    (H : Board d u outside a b c colors tags)
    (hcol : ∀ j i, (col j).testBit i = true ↔ ∃ y ∈ u, c y = j ∧ b y = i)
    (perm : L.Perm (colors.toList.map col)) (w : ℕ → ℕ → ℕ) :
    value d L w = ∑ x ∈ u, w (col (c x)) (b x) := by
  classical
  unfold value
  rw [(perm.map _).sum_eq,List.map_map,listSum,← sum_fiberwise_of_maps_to H.col]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply,tot_eq,← sum_filter]
  symm
  apply sum_bij (fun x _ => b x)
  · intro x hx
    obtain ⟨xu,xj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (H.row x xu),(hcol j _).mpr ⟨x,xu,xj,rfl⟩⟩
  · intro x hx y hy e
    obtain ⟨xu,xj⟩ := mem_filter.mp hx
    obtain ⟨yu,yj⟩ := mem_filter.mp hy
    exact H.cell x xu y yu e (xj.trans yj.symm)
  · intro i hi
    obtain ⟨x,xu,xj,xi⟩ := (hcol j i).mp (mem_filter.mp hi).2
    exact ⟨x,mem_filter.mpr ⟨xu,xj⟩,xi⟩
  · intro x hx
    rw [(mem_filter.mp hx).2]

private theorem forbid {col : X → ℕ} {z : ℕ}
    (H : Board d u outside a b c colors tags)
    (hcol : ∀ j i, (col j).testBit i = true ↔ ∃ y ∈ u, c y = j ∧ b y = i)
    (ok : tour d z = true) :
    (∑ x ∈ u, win z (col (c x)) (b x)) ≤ 9 := by
  classical
  have one (j : X) :
      (∑ x ∈ u.filter (fun x => a x = j), win z (col (c x)) (b x)) ≤ 1 := by
    unfold win
    rw [sum_boole]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xu,px⟩ := mem_filter.mp hx
    obtain ⟨yu,py⟩ := mem_filter.mp hy
    obtain ⟨ux,xj⟩ := mem_filter.mp xu
    obtain ⟨uy,yj⟩ := mem_filter.mp yu
    have force (p q : Y) (up : p ∈ u) (uq : q ∈ u) (e : a p = a q)
        (ep : col (c p) &&& req z (b p) = req z (b p))
        (l : (req z (b p)).testBit (b q) = true) : p = q := by
      have test := congrArg (fun v : ℕ => v.testBit (b q)) ep
      simp only [Nat.testBit_and,l,Bool.and_true] at test
      obtain ⟨w,uw,cw,bw⟩ := (hcol _ _).mp test
      exact H.cross p up q uq w uw e bw.symm cw
    unfold tour at ok
    have row := get ok (H.row x ux)
    have dir := get row (H.row y uy)
    rw [Bool.or_eq_true] at dir
    rcases dir with l|l
    · exact force x y ux uy (xj.trans yj.symm) px l
    · exact (force y x uy ux (yj.trans xj.symm) py l).symm
  have K := sum_le_sum (s := tags) (fun j _ => one j)
  rw [sum_fiberwise_of_maps_to H.tag] at K
  simpa [H.nine] using K

private theorem charge {col : X → ℕ} {z : ℕ} {L : List ℕ}
    (H : Board d u outside a b c colors tags)
    (hcol : ∀ j i, (col j).testBit i = true ↔ ∃ y ∈ u, c y = j ∧ b y = i)
    (perm : L.Perm (colors.toList.map col))
    (ok : dual d z L = true) :
    (∑ x ∈ u, fee d z (col (c x)) (b x)) + outside.card ≤ 9 * price z := by
  classical
  have one (j : X) :
      (∑ x ∈ u.filter (fun x => a x = j), fee d z (col (c x)) (b x)) +
      (∑ _x ∈ outside.filter (fun x => a x = j), 1) ≤ price z := by
    let v := u.filter fun x => a x = j
    let o := outside.filter fun x => a x = j
    have inside : ∀ i ∈ v.image b, i < d := by
      intro i h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact H.row x (mem_filter.mp hx).1
    obtain ⟨t,lt,ht⟩ := encode d (v.image b) inside
    have lim := of_decide_eq_true (get ok lt)
    refine le_trans (Nat.add_le_add ?_ ?_) lim
    · rw [tot_eq]
      have inj : Set.InjOn b ↑v := by
        intro x hx y hy e
        obtain ⟨ux,xj⟩ := mem_filter.mp hx
        obtain ⟨uy,yj⟩ := mem_filter.mp hy
        exact H.matchRow x ux y uy (xj.trans yj.symm) e
      apply le_trans _ (sum_le_sum_of_subset (show v.image b ⊆ range d from
        fun i hi => mem_range.mpr (inside i hi)))
      rw [sum_image inj]
      apply sum_le_sum
      intro x hx
      obtain ⟨ux,xj⟩ := mem_filter.mp hx
      have xl : col (c x) ∈ L := perm.mem_iff.mpr
        (List.mem_map.mpr ⟨c x,mem_toList.mpr (H.col x ux),rfl⟩)
      apply best_le xl
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,Nat.testBit_two_pow]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true,hcol,ht,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨w,uw,cw,bw⟩,h⟩
        obtain ⟨y,hy,ey⟩ := mem_image.mp h
        obtain ⟨uy,yj⟩ := mem_filter.mp hy
        exact (congrArg b (H.cross x ux y uy w uw (xj.trans yj.symm)
          (ey.trans bw.symm) cw)).trans ey
      · rintro rfl
        exact ⟨⟨x,ux,rfl,rfl⟩,mem_image_of_mem b hx⟩
    · simp only [sum_const,nsmul_eq_mul,mul_one]
      unfold free
      rw [(perm.filter _).length_eq,List.filter_map,List.length_map]
      let p := colors.toList.filter (fun x => col x &&& t == 0)
      have nd : p.Nodup := colors.nodup_toList.filter _
      change o.card ≤ p.length
      rw [← List.toFinset_card_of_nodup nd]
      apply card_le_card_of_injOn c
      · intro x hx
        obtain ⟨ox,xj⟩ := mem_filter.mp hx
        apply List.mem_toFinset.mpr
        refine List.mem_filter.mpr ⟨mem_toList.mpr (H.ocol x ox), beq_iff_eq.mpr ?_⟩
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        simp only [Nat.zero_testBit,Bool.and_eq_false_imp]
        intro yes
        obtain ⟨w,uw,cw,bw⟩ := (hcol _ _).mp yes
        apply Bool.eq_false_iff.mpr
        intro no
        obtain ⟨y,hy,ey⟩ := mem_image.mp ((ht i).mp no)
        obtain ⟨uy,yj⟩ := mem_filter.mp hy
        exact H.missed x ox y uy w uw (xj.trans yj.symm) (ey.trans bw.symm) cw
      · intro x hx y hy e
        obtain ⟨ox,xj⟩ := mem_filter.mp hx
        obtain ⟨oy,yj⟩ := mem_filter.mp hy
        exact H.distinct x ox y oy (xj.trans yj.symm) e
  have K := sum_le_sum (s := tags) (fun j _ => one j)
  rw [sum_add_distrib,sum_fiberwise_of_maps_to H.tag,sum_fiberwise_of_maps_to H.otag] at K
  simpa [H.nine,nsmul_eq_mul] using K

theorem Board.bound (H : Board d u outside a b c colors tags)
    (cov : ∃ cert, covers d cert = true) :
    u.card < (if d ≤ 3 then d+13 else d+12) ∨
    ((d = 4 ∧ u.card = 16 ∨ d = 5 ∧ (u.card = 17 ∨ u.card = 18)) ∧
      outside.card ≤ limit d u.card) := by
  classical
  by_cases small : u.card < (if d ≤ 3 then d+13 else d+12)
  · exact .inl small
  right
  have ex (j : X) : ∃ x : ℕ, x < 2^d ∧ ∀ i, x.testBit i = true ↔
      ∃ y ∈ u, c y = j ∧ b y = i := by
    let s := (u.filter fun y => c y = j).image b
    obtain ⟨x,l,e⟩ := encode d s (by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact H.row y (mem_filter.mp hy).1)
    refine ⟨x,l,fun i => (e i).trans ?_⟩
    simp only [s,mem_image,mem_filter,and_assoc]
  choose col data using ex
  have hc := fun j => (data j).2
  have size (L : List ℕ) (perm : L.Perm (colors.toList.map col)) :
      mass d L = u.card := by
    have E := value_eq H hc perm (fun _ _ => 1)
    have eq : mass d L = value d L (fun _ _ => 1) := by
      have f : pop d = fun x => ∑ i ∈ range d, if x.testBit i then 1 else 0 := funext (pop_eq d)
      simp only [mass,value,f,tot_eq]
    rw [eq,E]
    simp
  obtain ⟨L,z,P,hz⟩ := sorted_check (colors.toList.map col) cov
    (by simp [H.width]) (by
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact (data j).1)
    (by rw [size _ (List.Perm.refl _)];omega)
  unfold check at hz
  split at hz
  · rw [Bool.and_eq_true] at hz
    obtain ⟨ok,many⟩ := hz
    have lo := of_decide_eq_true many
    rw [value_eq H hc P] at lo
    have hi := forbid H hc ok
    omega
  · rw [Bool.and_eq_true] at hz
    obtain ⟨ok,ineq⟩ := hz
    have E := of_decide_eq_true ineq
    rw [value_eq H hc P,size L P] at E
    have K := charge H hc P ok
    exact ⟨E.1,by omega⟩

end Trifference.ThreeBlock.Matrix
