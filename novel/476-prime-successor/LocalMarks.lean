import SecondVeto

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def Absent (a b : I) (B : Matrix I I K) (x i : I) : Prop :=
  ∀ r : Perm I, r i = x → placed (couple a b 1 B r) = 0

lemma selected_row (B Y : Matrix I I K) (by' : B * Y = 1) (nb : B.det ≠ 0)
    (x r : I) (eq : (B * proj B Y x) r = B r) : r = x := by
  by_contra ne
  have z (t : I) : B r t = 0 := by
    have e : (B * proj B Y x) r t = (B * Y) r x * B x t := by
      simp only [proj,Matrix.mul_apply,of_apply,sum_mul,mul_assoc]
    rw [by',one_apply_ne ne,zero_mul] at e
    exact (congrFun eq t).symm.trans e
  have h := congrArg (fun U : Matrix I I K => U r r) by'
  simp [Matrix.mul_apply,z] at h

lemma keepFirst (a b i j : I) (ab : a ≠ b) (B U V : Matrix I I K)
    (nb : B.det ≠ 0) (hu : FilterRow B U) (hv : FilterRow B V)
    (nz : placed (grid a b i j U V) ≠ 0) :
    ∃ r : Perm I, (B * U) (r i) = B (r i) ∧ placed (couple a b 1 B r) ≠ 0 := by
  let H := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => H k * grid a b i j U V k l
  have g : placed G ≠ 0 := by
    unfold G
    rw [transfer]
    refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) nz
    intro k _
    by_cases e : k = b <;> simp [H,e,nb]
  obtain ⟨q,hq⟩ := can_freeze {b} G g
  have eq (l : I) : G b l (q b l) = B (q b l) := by
    have m : G b l (q b l) = B (q b l) ∨ G b l (q b l) = 0 := by
      simp only [G,H,grid,ite_true,ite_eq_right ab.symm]
      split_ifs
      · exact hu _
      · exact hv _
      · simp
    rcases m with m|m
    · exact m
    exfalso
    apply hq
    apply sum_eq_zero
    intro t _
    have z : (ThreeMarks.col (freeze {b} G q) t l).det = 0 := by
      apply det_eq_zero_of_column_eq_zero b
      intro x
      by_cases e : t b l = q b l <;> simp [ThreeMarks.col,freeze,lock,e,m]
    rw [prod_eq_zero (mem_univ l) z,mul_zero]
  have same : freeze {b} G q = couple a b 1 B (q b) := by
    funext k l
    by_cases e : k = b
    · subst k
      ext r t
      by_cases u : r = q b l <;> simp [freeze,lock,couple,ab.symm,u,eq]
    · simp [freeze,couple,e,H,G,grid]
  exact ⟨q b,by simpa [G,H,grid,ab.symm] using eq i,by rwa [← same]⟩

lemma keep3First (a b i j l₀ : I) (ab : a ≠ b) (B U V Z : Matrix I I K)
    (nb : B.det ≠ 0) (hu : FilterRow B U) (hv : FilterRow B V)
    (hz : FilterRow B Z)
    (nz : placed (net a b i j l₀ U V Z) ≠ 0) :
    ∃ r : Perm I, (B * U) (r i) = B (r i) ∧ placed (couple a b 1 B r) ≠ 0 := by
  let H := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => H k * net a b i j l₀ U V Z k l
  have g : placed G ≠ 0 := by
    unfold G
    rw [transfer]
    refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) nz
    intro k _
    by_cases e : k = b <;> simp [H,e,nb]
  obtain ⟨q,hq⟩ := can_freeze {b} G g
  have eq (l : I) : G b l (q b l) = B (q b l) := by
    have m : G b l (q b l) = B (q b l) ∨ G b l (q b l) = 0 := by
      simp only [G,H,net,ite_true,ite_eq_right ab.symm]
      split_ifs
      · exact hu _
      · exact hv _
      · exact hz _
      · simp
    rcases m with m|m
    · exact m
    exfalso
    apply hq
    apply sum_eq_zero
    intro t _
    have z : (ThreeMarks.col (freeze {b} G q) t l).det = 0 := by
      apply det_eq_zero_of_column_eq_zero b
      intro x
      by_cases e : t b l = q b l <;> simp [ThreeMarks.col,freeze,lock,e,m]
    rw [prod_eq_zero (mem_univ l) z,mul_zero]
  have same : freeze {b} G q = couple a b 1 B (q b) := by
    funext k l
    by_cases e : k = b
    · subst k
      ext r t
      by_cases u : r = q b l <;> simp [freeze,lock,couple,ab.symm,u,eq]
    · simp [freeze,couple,e,H,G,net]
  exact ⟨q b,by simpa [G,H,net,ab.symm] using eq i,by rwa [← same]⟩


theorem packet_absent (he : Even (Fintype.card I)) (size : (Fintype.card I : K) = 1)
    {a b i j k x y z : I} (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix I I K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    
    (l m n : I) (fail : Absent a b B l i) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n) :
    let H := mass3 a b i j k
    packet (table (H x y z) (H k x y) (H k x i) (H k x j) (H j k i))
      (code (ratio B Y l m j i) (ratio B Y l n j i) (ratio B Y m n j i)
        (ratio B Y l m k i) (ratio B Y l n k i) (ratio B Y m n k i)) = 0 := by
  let U := proj B Y l
  let V := proj B Y m
  let Z := proj B Y n
  let v := color B Y l m n i
  let H := mass3 a b i j k
  let w := table (H x y z) (H k x y) (H k x i) (H k x j) (H j k i)
  have nz : placed (net a b i j k U V Z) = 0 := by
    by_contra e
    obtain ⟨r,er,ne⟩ := keep3First a b i j k ab B U V Z nb (filter_proj _ _ by' l)
      (filter_proj _ _ by' m) (filter_proj _ _ by' n) e
    exact ne (fail r (selected_row B Y by' nb l _ er))
  rw [split3 _ _ _ _ _ ab ij ik jk] at nz
  have eq (r s t : I) :
      (mass3 a b i j k r s t : K) * volume U V Z r s t =
      (w (tag i j k r) (tag i j k s) (tag i j k t) : K) * phi (v r) (v s) (v t) := by
    have q : volume U V Z r s t = phi (v r) (v s) (v t) :=
      vol_color B Y flat sign l m n i r s t
    rw [← q]
    by_cases d : r=s ∨ r=t ∨ s=t
    · rw [vol_dup _ _ _ _ _ _ d,mul_zero,mul_zero]
    have cl := classify he ab ij ik jk x0 y0 z0 xy xz yz r s t (by grind) (by grind) (by grind)
    rw [cl]
  simp only [eq] at nz
  rw [collect] at nz
  dsimp only
  rw [← compress B Y flat by' size l m n i j k lm ln mn ij ik jk]
  exact nz


variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable [CharP K p]

lemma generalMoment (h : 2 < p) (a b i j : D) (ab : a ≠ b) (ij : i ≠ j)
    (G : D → D → K) (z : ∀ r, G r r = 0)
    (R S : D → K) (row : ∀ r, ∑ t, G r t = R r) (col : ∀ t, ∑ r, G r t = S t)
    (total : ∑ r, R r = 1) :
    let A := (W a b i j j i : K)
    let c := A - 2 * (M a b i j : K)
    2 * (∑ r, ∑ t, (W a b i j r t : K) * G r t) =
      c - c * (R i + S j) + A * (R j + S i) + c * (G i j - G j i) := by
  intro A c
  have e (r t : D) :
      2 * ((W a b i j r t : K) * G r t) =
      c * G r t - (if r = i then c * G r t else 0) -
        (if t = j then c * G r t else 0) +
        (if r = j then A * G r t else 0) + (if t = i then A * G r t else 0) +
        (if r = i then if t = j then c * G r t else 0 else 0) -
        (if r = j then if t = i then c * G r t else 0 else 0) := by
    by_cases rt : r = t
    · subst r; simp [z]
    by_cases ri : r = i
    · subst r
      rw [W_zero _ _ _ _ _ _ ab ij (.inl rfl)]
      simp [ij,Ne.symm rt]
    by_cases tj : t = j
    · subst t
      rw [W_zero _ _ _ _ _ _ ab ij (.inr (.inl rfl))]
      simp [ri,rt,ij.symm]
    by_cases rj : r = j
    · subst r
      by_cases ti : t = i
      · subst t
        simp [ij,ij.symm,A]
        ring
      rw [edge K h _ _ _ _ _ ab ij ti tj]
      simp [ij.symm,tj,ti,A,c]
      ring
    by_cases ti : t = i
    · subst t
      rw [edge' K h _ _ _ _ _ ab ij ri rj]
      simp [ij,ri,rj,A,c]
      ring
    rw [← mul_assoc,outside K h _ _ _ _ _ _ ab ij ri rj ti tj (Ne.symm rt)]
    simp [ri,rj,ti,tj,c,A]
  have hit (l r : D) (v : K) : (∑ t, if r = l then v * G r t else 0) =
      if r = l then v * R r else 0 := by
    by_cases k : r = l <;> simp [k,← mul_sum,row]
  have two (l k r : D) : (∑ t, if r = l then if t = k then c * G r t else 0 else 0) =
      if r = l then c * G r k else 0 := by
    by_cases u : r = l <;> simp [u]
  rw [mul_sum]
  conv_lhs => arg 2; ext r; rw [mul_sum]; arg 2; ext t; rw [e]
  simp only [sum_add_distrib,sum_sub_distrib,hit,two,← mul_sum,row,col,sum_ite_eq',
    mem_univ,ite_true,total]
  ring

end PrimeRota.Two
