module

public import Collect
public import Opening

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma keep3 (a b i j l₀ : I) (ab : a ≠ b) (B U V Z : Matrix I I K)
    (nb : B.det ≠ 0) (hu : FilterRow B U) (hv : FilterRow B V)
    (hz : FilterRow B Z)
    (nz : placed (net a b i j l₀ U V Z) ≠ 0) :
    ∃ r, placed (couple a b 1 B r) ≠ 0 := by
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
  exact ⟨q b,by rwa [← same]⟩


omit [Fintype I] [DecidableEq I] in
lemma vol_dup (U V Z : Matrix I I K) (r s t : I) (h : r=s ∨ r=t ∨ s=t) :
    volume U V Z r s t = 0 := by
  rcases h with rfl|rfl|rfl <;> unfold volume <;> ring

theorem packet_zero (he : Even (Fintype.card I)) (size : (Fintype.card I : K) = 1)
    {a b i j k x y z : I} (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix I I K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (fail : ∀ r, placed (couple a b 1 B r) = 0)
    (l m n : I) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n) :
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
    obtain ⟨r,ne⟩ := keep3 a b i j k ab B U V Z nb (filter_proj _ _ by' l)
      (filter_proj _ _ by' m) (filter_proj _ _ by' n) e
    exact ne (fail r)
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

end PrimeRota.Two
