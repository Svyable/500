import SecondVeto

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def Absent (a b : I) (B : Matrix I I K) (x i : I) : Prop :=
  ∀ r : Perm I, r i = x → placed (couple a b 1 B r) = 0

lemma selected_row (B Y : Matrix I I K) (by' : B * Y = 1) (_nb : B.det ≠ 0)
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

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
variable {a b : Option (ZMod p)} {B Y : Matrix (Option (ZMod p)) (Option (ZMod p)) K}

omit [CharP K p] in
lemma miss_grid (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x i : D} (e : Absent a b B x i) (j : D) (V : Matrix D D K) (v : FilterRow B V) :
    placed (grid a b i j (proj B Y x) V) = 0 := by
  by_contra nz
  obtain ⟨r,er,ne⟩ := keepFirst a b i j ab B _ V nb (filter_proj _ _ inv x) v nz
  exact ne (e r (selected_row _ _ inv nb _ _ er))

omit [CharP K p] in
lemma miss_one (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x i j : D} (ij : i ≠ j) (e : Absent a b B x i) :
    (M a b i j : K) * (1 - B x i * Y i x) = 0 := by
  rw [← one_mark h a b i j ab ij B Y inv x]
  exact miss_grid ab nb inv e j 1 (fun r => .inl (by rw [mul_one]))

lemma first_eq (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x i j : D} (ij : i ≠ j) (e : Absent a b B x i) : B x i * Y i x = 1 := by
  have t := (mul_eq_zero.mp (miss_one h ab nb inv ij e)).resolve_left (M_ne K h a b i j ab ij)
  exact (sub_eq_zero.mp (by simpa [mul_sub] using t : 1 - B x i * Y i x = 0)).symm

lemma miss_order (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x y i j : D} (xy : x ≠ y) (ij : i ≠ j) (e : Absent a b B x i) :
    let A := (W a b i j j i : K)
    let c := A - 2 * (M a b i j : K)
    c - c * (B x i * Y i x + B y j * Y j y) +
      A * (B x j * Y j x + B y i * Y i y) +
      c * (g B Y x y i j - g B Y x y j i) = 0 := by
  have t := generalMoment h a b i j ab ij (g B Y x y) (diag _ _ _ _)
    (fun r => B x r * Y r x) (fun r => B y r * Y r y) (rows _ _ inv x y xy)
    (fun l => by simp only [fun r => sym B Y y x l r]; exact rows _ _ inv y x xy.symm l)
    (by rw [← Matrix.mul_apply,inv,one_apply_eq])
  dsimp only at t ⊢
  rw [← t]
  unfold g
  rw [← split_W a b i j ab ij,miss_grid ab nb inv e j _ (filter_proj _ _ inv y),mul_zero]

lemma miss_pair (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x y i j : D} (xy : x ≠ y) (ij : i ≠ j)
    (e : Absent a b B x i) (f : Absent a b B x j) :
    (W a b i j j i : K) + (M a b i j : K) * (B y i * Y i y + B y j * Y j y) = 0 := by
  have u := miss_order h ab nb inv xy ij e
  have v := miss_order h ab nb inv xy ij.symm f
  have w : W a b j i i j = W a b i j j i := by
    simpa using relabel (even_size h) a b j i i j (swap i j)
  have m : M a b j i = M a b i j := by
    rw [← row_sum a b j i i,← row_sum a b i j j]
    exact Fintype.sum_equiv (swap i j) _ _ (fun t => by
      simpa using relabel (even_size h) a b j i i t (swap i j))
  dsimp only at u v
  rw [w,m] at v
  rw [first_eq h ab nb inv ij e,first_eq h ab nb inv ij.symm f] at u v
  apply mul_left_cancel₀ (odd_ne K h)
  rw [mul_zero]
  grind


lemma equal_missing (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x y i j k : D} (xy : x ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    (e : Absent a b B x i) (f : Absent a b B x j) (u : Absent a b B x k) :
    B y j * Y j y = B y k * Y k y := by
  have v := miss_pair h ab nb inv xy ij e f
  have w := miss_pair h ab nb inv xy ik e u
  have t : W a b i j j i = W a b i k k i := by
    simpa [swap_apply_of_ne_of_ne ij ik] using relabel (even_size h) a b i j j i (swap j k)
  rw [← t,M_eq (even_size h) a b i j k ij ik] at w
  have r := add_left_cancel (v.trans w.symm)
  exact add_left_cancel (mul_left_cancel₀ (M_ne K h a b i j ab ij) r)

lemma sparse_flat (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    (two : ∀ i, ∃ x z, x ≠ z ∧ Absent a b B x i ∧ Absent a b B z i)
    (three : ∀ x i, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ Absent a b B x j ∧ Absent a b B x k) :
    Flat B Y := by
  intro y i
  obtain ⟨x,z,xz,e,d⟩ := two i
  obtain ⟨j,k,ji,ki,kj,f,u⟩ := three x i
  by_cases xy : x = y
  · subst y; exact first_eq h ab nb inv ji.symm e
  have v := miss_pair h ab nb inv xy ji.symm e f
  have w := miss_pair h ab nb inv xz ji.symm e f
  have r := mul_left_cancel₀ (M_ne K h a b i j ab ji.symm) (add_left_cancel (v.trans w.symm))
  rw [← equal_missing h ab nb inv xy ki kj u e f,
    ← equal_missing h ab nb inv xz ki kj u e f,first_eq h ab nb inv ji.symm d,
    ← two_mul,← two_mul] at r
  exact mul_left_cancel₀ (odd_ne K h) r

lemma count_swap (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    (flat : Flat B Y) {x y i j k : D} (xy : x ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    (e : Absent a b B x i) (u : Absent a b B x k) :
    (W a b i j j i : K) = -2 * (M a b i j : K) := by
  have w := miss_pair h ab nb inv xy ik e u
  have t : W a b i k k i = W a b i j j i := by
    simpa [swap_apply_of_ne_of_ne ik ij] using relabel (even_size h) a b i k k i (swap k j)
  rw [t,M_eq (even_size h) a b i j k ij ik,flat,flat] at w
  grind

lemma sparse_sign (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    (flat : Flat B Y) (abs : ∀ x, ∃ i k, i ≠ k ∧ Absent a b B x i ∧ Absent a b B x k)
    (x y r t : D) : ratio B Y x y r t = 1 ∨ ratio B Y x y r t = -1 := by
  by_cases xy : x = y
  · subst y; left; rw [ratio,flat,flat,one_mul]
  obtain ⟨i,k,ik,e,u⟩ := abs x
  have atI (j : D) : ratio B Y x y i j = 1 ∨ ratio B Y x y i j = -1 := by
    by_cases ij : i = j
    · subst j; left; exact unit_ratio _ _ flat x y i
    have v := miss_order h ab nb inv xy ij e
    dsimp only at v
    rw [count_swap h ab nb inv flat xy ij ik e u,flat,flat,flat,flat] at v
    apply ratio_sign _ _ flat
    have nz := mul_ne_zero (odd_ne K h) (mul_ne_zero (odd_ne K h) (M_ne K h a b i j ab ij))
    apply mul_left_cancel₀ nz
    grind
  have rev : ratio B Y x y r i = 1 ∨ ratio B Y x y r i = -1 := by
    have w := atI r
    have eq : ratio B Y x y r i * ratio B Y x y i r = 1 := by
      unfold ratio
      calc
        _ = (B x i * Y i x)*(B y i * Y i y)*(B x r * Y r x)*(B y r * Y r y) := by ring
        _ = _ := by rw [flat,flat,flat,flat]; simp
    rcases w with w|w <;> rw [w] at eq <;> grind
  have mul : ratio B Y x y r t = ratio B Y x y r i * ratio B Y x y i t := by
    unfold ratio
    calc
      _ = (B x i * Y i x)*(B y i * Y i y)*((B x r * Y r y)*(B y t * Y t x)) := by
        rw [flat,flat,one_mul,one_mul]
      _ = _ := by ring
  rw [mul]
  rcases rev with w|w <;> rcases atI t with v|v <;> simp [w,v]

end PrimeRota.Two

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable {K : Type*} [Field K] [CharP K p]
lemma forced_local (h : 5 ≤ p) {a b i j k x y z : D} (ab : a ≠ b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix D D K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (l m n : D) (el : Absent a b B l i) (em : Absent a b B m i) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (q : ratio B Y l m j i = 1) (r : ratio B Y l n j i = -1)
    (s : ratio B Y l m k i = -1) (t : ratio B Y l n k i = 1) :
    (W a b i j k x : K) = 0 := by
  have hp' : 2 < p := by omega
  have ready := packet_absent (even_size hp') (by simp [ZMod.card] : (Fintype.card D : K) = 1)
    ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
  have e := ready l m n el lm ln mn
  have f := ready l n m el ln lm mn.symm
  have g := ready m n l em mn lm.symm ln.symm
  have v : ratio B Y m n j i = -1 := by
    rw [← ratio_mul B Y flat m l n j i,reverse_ratio B Y flat sign l m,q,r,one_mul]
  have w : ratio B Y m n k i = -1 := by
    rw [← ratio_mul B Y flat m l n k i,reverse_ratio B Y flat sign l m,s,t,mul_one]
  simp only [reverse_ratio B Y flat sign m n,reverse_ratio B Y flat sign l n,
    reverse_ratio B Y flat sign l m,q,r,s,t,v,w] at e f g
  rw [total3 K hp' ab ij ik jk x0 y0 xy]
  exact independent h _ _ _ _ _ e f g


/-- Either one slot admits all but at most one label, or one label
can go into all but at most two slots. -/
theorem sparse_impossible (h : 5 ≤ p) (a b : D) (ab : a ≠ b)
    (B : Matrix D D K) (nb : B.det ≠ 0)
    (two : ∀ i, ∃ x z, x ≠ z ∧ Absent a b B x i ∧ Absent a b B z i)
    (three : ∀ x i, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ Absent a b B x j ∧ Absent a b B x k) :
    False := by
  have odd : 2 < p := by omega
  have inv := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  have flat := sparse_flat odd ab nb inv two three
  have sign := sparse_sign odd ab nb inv flat (fun u => by
    obtain ⟨v,w,_,_,wv,hv,hw⟩ := three u a
    exact ⟨w,v,wv,hw,hv⟩)
  have size : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  obtain ⟨l,m,lm,el,em⟩ := two a
  obtain ⟨n,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l,m} : Finset D).card < (univ : Finset D).card by simp [lm,ZMod.card]; omega)
  simp at hn
  have ln : l ≠ n := Ne.symm hn.1
  have mn : m ≠ n := Ne.symm hn.2
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  obtain ⟨j,q,r⟩ := occurs B B⁻¹ flat sign inv size l m n a lm ln mn 1 (-1)
    (.inl rfl) (.inr rfl)
  obtain ⟨k,s,t⟩ := occurs B B⁻¹ flat sign inv size l m n a lm ln mn (-1) 1
    (.inr rfl) (.inl rfl)
  have aj : a ≠ j := fun e => ne ((unit_ratio _ _ flat l n a).symm.trans (by rwa [← e] at r))
  have ak : a ≠ k := fun e => ne ((unit_ratio _ _ flat l m a).symm.trans (by rwa [← e] at s))
  have jk : j ≠ k := fun e => ne (q.symm.trans (by rwa [← e] at s))
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 h a j k aj ak jk
  have zero := forced_local h ab aj ak jk x0 y0 z0 xy xz yz B B⁻¹ nb inv flat sign
    l m n el em lm ln mn q r s t
  obtain ⟨v,_,va,_,_,ev,_⟩ := three l a
  have sw := count_swap odd ab nb inv flat lm aj va.symm el ev
  have out' := outside K odd a b a j k x ab aj ak.symm jk.symm x0.1 x0.2.1 x0.2.2
  rw [zero,sw] at out'
  have nz := mul_ne_zero (odd_ne K odd) (mul_ne_zero (odd_ne K odd) (M_ne K odd a b a j ab aj))
  apply nz
  grind

lemma spare (S : Finset D) (hs : S.card < p) : ∃ x z, x ≠ z ∧ x ∉ S ∧ z ∉ S := by
  have size : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset D).card by omega)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x S).card < (univ : Finset D).card by rw [card_insert_of_notMem hx]; omega)
  simp at hz
  exact ⟨x,z,Ne.symm hz.1,hx,hz.2⟩

theorem linear_veto (h : 2 < p) (a b : D) (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card < p-1) :
    ∃ r, r ∉ ban ∧ placed (couple a b A B r) ≠ 0 := by
  by_cases big : 5 ≤ p
  · have ne : (B * A⁻¹).det ≠ 0 := by
      rw [det_mul]
      refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
      rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
      exact one_ne_zero
    by_contra! fail
    have miss (x i : D) (u : ∀ r ∈ ban, r i ≠ x) : Absent a b (B * A⁻¹) x i := by
      intro r er
      by_contra good
      exact transport _ _ ab _ _ _ ha good (fail r (fun hr => u r hr er))
    apply sparse_impossible big a b ab _ ne
    · intro i
      obtain ⟨x,z,xz,hx,hz⟩ := spare (ban.image (fun r => r i))
        (lt_of_le_of_lt card_image_le (by omega))
      exact ⟨x,z,xz,miss x i (fun r hr er => hx (mem_image.mpr ⟨r,hr,er⟩)),
        miss z i (fun r hr er => hz (mem_image.mpr ⟨r,hr,er⟩))⟩
    · intro x i
      let S := ban.image (fun r => r.symm x)
      have hs : S.card ≤ ban.card := card_image_le
      have hi := card_insert_le i S
      obtain ⟨j,k,jk,hj,hk⟩ := spare (insert i S) (by omega)
      simp only [mem_insert,not_or] at hj hk
      have f (l : D) (hl : l ∉ S) : Absent a b (B * A⁻¹) x l :=
        miss x l (fun r hr er => hl (mem_image.mpr ⟨r,hr,by simp [← er]⟩))
      exact ⟨j,k,hj.1,hk.1,jk.symm,f j hj.2,f k hk.2⟩
  · have ne : p ≠ 4 := by
      intro z
      have q := hp.out
      rw [z] at q
      exact (by decide : ¬ Nat.Prime 4) q
    by_cases empty : ban = ∅
    · obtain ⟨r,_,hr⟩ := choose_second_avoiding h a b ab A B ha hb 1
      exact ⟨r,by simp [empty],hr⟩
    have one : ban.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp one
    simpa using choose_second_avoiding h a b ab A B ha hb s
theorem no_lookahead_linear_veto {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [CharP K p] (h : 2 < p) :
    ∀ (a : Option (ZMod p)) (A : Matrix (Option (ZMod p)) (Option (ZMod p)) K),
      A.det ≠ 0 →
      ∀ b : Option (ZMod p), b ≠ a →
      ∀ B : Matrix (Option (ZMod p)) (Option (ZMod p)) K, B.det ≠ 0 →
      ∀ ban : Finset (Perm (Option (ZMod p))), ban.card < p-1 → ∃ r : Perm (Option (ZMod p)),
        r ∉ ban ∧ Wins (p - 1) {a, b}
          (Function.update (Function.update (fun _ => 1) a A) b B)
          (Function.update (fun _ => 1) b r) := by
  intro a A ha b ba B hb ban small
  obtain ⟨r, hr, q⟩ := linear_veto h a b ba.symm A B ha hb ban small
  refine ⟨r, hr, play (p - 1) ?_ ?_⟩
  · simp [ba.symm, ZMod.card]
    omega
  · unfold ready
    convert q using 2
    funext i j
    by_cases ia : i = a
    · subst i; simp [couple, ba.symm]
    by_cases ib : i = b
    · subst i; simp [couple, ba]
    simp [couple, ia, ib]


/-- After the first two bases are revealed at distinct row indices, at
least p−1 different replies retain an adaptive winning strategy. -/
theorem safe_second_card (h : 2 < p) (a b : D) (ba : b ≠ a)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    p - 1 ≤ (univ.filter (fun r : Perm D => Wins (p - 1) {a, b}
      (Function.update (Function.update (fun _ => 1) a A) b B)
      (Function.update (fun _ => 1) b r))).card := by
  by_contra! few
  obtain ⟨r,notin,win⟩ := no_lookahead_linear_veto K h a A ha b ba B hb _ few
  exact notin (mem_filter.mpr ⟨mem_univ _,win⟩)


/-- Either one slot can receive at least p labels or one label can be
placed in at least p−1 slots, each with an adaptive winning continuation. -/
theorem winning_projections (h : 5 ≤ p) (a b : D) (ba : b ≠ a)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    let S := univ.filter (fun r : Perm D => Wins (p - 1) {a, b}
      (Function.update (Function.update (fun _ => 1) a A) b B)
      (Function.update (fun _ => 1) b r))
    (∃ i, p ≤ (S.image (fun r => r i)).card) ∨
      ∃ x, p - 1 ≤ (S.image (fun r => r.symm x)).card := by
  intro S
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have win (r : Perm D) (q : placed (couple a b 1 (B * A⁻¹) r) ≠ 0) : r ∈ S := by
    have t := transport _ _ ba.symm _ _ _ ha q
    refine mem_filter.mpr ⟨mem_univ _,play (p - 1) ?_ ?_⟩
    · simp [ba.symm, ZMod.card]
      omega
    · unfold ready
      convert t using 2
      funext i j
      by_cases ia : i = a
      · subst i; simp [couple, ba.symm]
      by_cases ib : i = b
      · subst i; simp [couple, ba]
      simp [couple, ia, ib]
  by_contra! few
  apply sparse_impossible h a b ba.symm _ ne
  · intro i
    obtain ⟨x,z,xz,hx,hz⟩ := spare _ (few.1 i)
    have m (l : D) (hl : l ∉ S.image (fun r => r i)) : Absent a b (B * A⁻¹) l i := by
      intro r er
      by_contra good
      exact hl (mem_image.mpr ⟨r,win r good,er⟩)
    exact ⟨x,z,xz,m x hx,m z hz⟩
  · intro x i
    let T := S.image (fun r => r.symm x)
    have hs : T.card < p-1 := few.2 x
    have hi := card_insert_le i T
    obtain ⟨j,k,jk,hj,hk⟩ := spare (insert i T) (by omega)
    simp only [mem_insert,not_or] at hj hk
    have m (l : D) (hl : l ∉ T) : Absent a b (B * A⁻¹) x l := by
      intro r er
      by_contra good
      exact hl (mem_image.mpr ⟨r,win r good,by simp [← er]⟩)
    exact ⟨j,k,hj.1,hk.1,jk.symm,m j hj.2,m k hk.2⟩

end PrimeRota.Two
#print axioms PrimeRota.Two.sparse_impossible
#print axioms PrimeRota.Two.no_lookahead_linear_veto
#print axioms PrimeRota.Two.safe_second_card
#print axioms PrimeRota.Two.winning_projections
