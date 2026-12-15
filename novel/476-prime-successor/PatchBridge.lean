import PatchWeights

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
set_option maxHeartbeats 5000000

def gather (T : I → F) (v : I → K × K × K) (a : F) : K × K × K :=
  (∑ r with T r = a, (v r).1, ∑ r with T r = a, (v r).2.1,
    ∑ r with T r = a, (v r).2.2)

omit [DecidableEq I] in
lemma gather_det (T : I → F) (u v z : I → K × K × K) (w : F → F → F → K) :
    (∑ r, ∑ s, ∑ t, w (T r) (T s) (T t) * det3 (u r) (v s) (z t)) =
    ∑ a, ∑ b, ∑ c, w a b c * det3 (gather T u a) (gather T v b) (gather T z c) := by
  have last (r s : I) :
      (∑ t, w (T r) (T s) (T t) * det3 (u r) (v s) (z t)) =
      ∑ c, w (T r) (T s) c * det3 (u r) (v s) (gather T z c) := by
    rw [group T (fun c t => w (T r) (T s) c * det3 (u r) (v s) (z t))]
    refine sum_congr rfl fun c _ => ?_
    simp only [← mul_sum,det3,sum_add_distrib,sum_sub_distrib,gather]
  have mid (r : I) (c : F) :
      (∑ s, w (T r) (T s) c * det3 (u r) (v s) (gather T z c)) =
      ∑ b, w (T r) b c * det3 (u r) (gather T v b) (gather T z c) := by
    rw [group T (fun b s => w (T r) b c * det3 (u r) (v s) (gather T z c))]
    refine sum_congr rfl fun b _ => ?_
    simp only [← mul_sum,← sum_mul,det3,sum_add_distrib,sum_sub_distrib,gather]
  have first (b c : F) :
      (∑ r, w (T r) b c * det3 (u r) (gather T v b) (gather T z c)) =
      ∑ a, w a b c * det3 (gather T u a) (gather T v b) (gather T z c) := by
    rw [group T (fun a r => w a b c * det3 (u r) (gather T v b) (gather T z c))]
    refine sum_congr rfl fun a _ => ?_
    simp only [← mul_sum,← sum_mul,det3,sum_add_distrib,sum_sub_distrib,gather]
  simp only [last]
  conv_lhs => arg 2; ext r; rw [sum_comm]; simp only [mid]; rw [sum_comm]
  rw [sum_comm,sum_comm (f := fun a b => ∑ c, w a b c *
    det3 (gather T u a) (gather T v b) (gather T z c))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm,sum_comm (f := fun a c => w a b c *
    det3 (gather T u a) (gather T v b) (gather T z c))]
  exact sum_congr rfl fun c _ => first b c

lemma gather_row {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (f : I → K × K × K) (d a b c r v z l : K)
    (sa : ∑ t, (f t).1 = a) (sb : ∑ t, (f t).2.1 = b) (sc : ∑ t, (f t).2.2 = c)
    (fi : f i = (r*v,r*z,r*l)) (fj : f j = (d,d,d)) (fk : f k = (d,d,d)) :
    gather (tag i j k) f = lumps d a b c r v z l := by
  funext e
  unfold gather
  rw [congrFun (totals i j k ij ik jk (fun t => (f t).1)) e,
      congrFun (totals i j k ij ik jk (fun t => (f t).2.1)) e,
      congrFun (totals i j k ij ik jk (fun t => (f t).2.2)) e]
  rw [sa,sb,sc,fi,fj,fk]
  have twice (w : K) : w-d-d = w-2*d := by ring
  fin_cases e <;> simp [lumps,twice]

def localRow (B Y : Matrix I I K) (L R : I → K) (x y z u t : I) : K × K × K :=
  (L u * (B u t * Y t x) * R x, L u * (B u t * Y t y) * R y, L u * (B u t * Y t z) * R z)

omit [Fintype I] [DecidableEq I] in
lemma local_volume (B Y : Matrix I I K) (L R : I → K) (lr : ∀ u, L u * R u = 1)
    (x y z r s t : I) :
    volume (proj B Y x) (proj B Y y) (proj B Y z) r s t =
      det3 (localRow B Y L R x y z x r) (localRow B Y L R x y z y s)
        (localRow B Y L R x y z z t) := by
  conv_lhs => rw [← one_mul (volume _ _ _ _ _ _),← lr x]
  calc
    _ = L x * R x * (L y * R y) * (L z * R z) *
        volume (proj B Y x) (proj B Y y) (proj B Y z) r s t := by rw [lr y,lr z,mul_one,mul_one]
    _ = _ := by simp only [proj,of_apply,volume,localRow,det3]; ring

lemma row_total {B Y : Matrix I I K} (by' : B * Y = 1)
    (L R : I → K) (lr : ∀ u, L u * R u = 1) (u v : I) :
    ∑ t, L u * (B u t * Y t v) * R v = if u=v then 1 else 0 := by
  rw [← sum_mul,← mul_sum,← Matrix.mul_apply,by',Matrix.one_apply]
  by_cases e : u = v
  · subst v; simp [lr]
  simp [e]

omit [Fintype I] [DecidableEq I] in
lemma table_scale (O U T P C : ℤ) (m o u t e c : K)
    (ho : (O : K) = m*o) (hu : (U : K) = m*u) (ht : (T : K) = m*t)
    (he : (P : K) = m*e) (hc : (C : K) = m*c) (a b j : F) :
    ((table O U T P C a b j : ℤ) : K) = m * table o u t e c a b j := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [table,ho,hu,ht,he,hc]

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "D" => Option (ZMod p)

/-- No flatness or global sign assumption. The normalizing factors act only
on the three local rows and cancel from each determinant. -/
theorem patch_of_absence (h : 2 < p) {a b i j k x y z : D}
    (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (d o : K)
    (hd : (W a b a b b a : K) - 2*(M a b a b : K) + 4*(M a b a b : K)*d = 0)
    (ho : (mass3 a b i j k x y z : K) = (M a b a b : K)*o)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (L R : D → K) (lr : ∀ u, L u * R u = 1)
    (l m n : D) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (u w g v s q : K)
    (fi : localRow B Y L R l m n l i = (u*v,u*s,u*q))
    (gi : localRow B Y L R l m n m i = (w*v,w*s,w*q))
    (hi : localRow B Y L R l m n n i = (g*v,g*s,g*q))
    (rep : ∀ r ∈ ({l,m,n} : Finset D), ∀ t ∈ ({j,k} : Finset D),
      localRow B Y L R l m n r t = (d,d,d))
    (miss : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = l → r j = m → r k ≠ n) :
    patch d o u w g v s q = 0 := by
  let U := proj B Y l
  let V := proj B Y m
  let Z := proj B Y n
  let f := localRow B Y L R l m n
  let T := tag i j k
  let A := table o (2*o-d) (2*d-1) (6*o-7*d+1) (12*o-18*d+3)
  have nz : placed (net a b i j k U V Z) = 0 := by
    by_contra bad
    obtain ⟨r,hr,keep⟩ := select_marks ab B Y nb by'
      (fun t => if t = i then some l else if t = j then some m else if t = k then some n else none)
      (fun t => if t = i then U else if t = j then V else if t = k then Z else 1)
      (by intro t; split_ifs <;> rfl) bad
    exact miss r hr (keep i l (by simp)) (keep j m (by simp [ij.symm]))
      (keep k n (by simp [ik.symm,jk.symm]))
  obtain ⟨hu,ht,he,hc⟩ := patch_weights h ab ij ik jk x0 y0 z0 xy xz yz d o hd ho
  have eq (r b' t : D) :
      (mass3 a b i j k r b' t : K) * volume U V Z r b' t =
      (M a b a b : K) * (A (T r) (T b') (T t) * det3 (f l r) (f m b') (f n t)) := by
    have ev : volume U V Z r b' t = det3 (f l r) (f m b') (f n t) :=
      local_volume B Y L R lr l m n r b' t
    rw [← ev]
    by_cases dup : r=b' ∨ r=t ∨ b'=t
    · rw [vol_dup _ _ _ _ _ _ dup,mul_zero,mul_zero,mul_zero]
    have cl := classify (even_size h) ab ij ik jk x0 y0 z0 xy xz yz r b' t
      (by grind) (by grind) (by grind)
    rw [cl,← mul_assoc]
    exact congrArg (fun a' => a' * volume U V Z r b' t)
      (table_scale _ _ _ _ _ _ _ _ _ _ _ ho hu ht he hc (T r) (T b') (T t))
  have r1 : gather T (f l) = lumps d 1 0 0 u v s q := by
    refine gather_row ij ik jk _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ fi (rep l (by simp) j (by simp))
      (rep l (by simp) k (by simp))
    all_goals
      simp only [f,localRow]
      rw [row_total by' L R lr]
      split <;> grind
  have r2 : gather T (f m) = lumps d 0 1 0 w v s q := by
    refine gather_row ij ik jk _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ gi (rep m (by simp) j (by simp))
      (rep m (by simp) k (by simp))
    all_goals
      simp only [f,localRow]
      rw [row_total by' L R lr]
      split <;> grind
  have r3 : gather T (f n) = lumps d 0 0 1 g v s q := by
    refine gather_row ij ik jk _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ hi (rep n (by simp) j (by simp))
      (rep n (by simp) k (by simp))
    all_goals
      simp only [f,localRow]
      rw [row_total by' L R lr]
      split <;> grind
  rw [split3 _ _ _ _ _ ab ij ik jk] at nz
  simp only [eq,← mul_sum] at nz
  rw [gather_det T (f l) (f m) (f n) A,r1,r2,r3] at nz
  exact (mul_eq_zero.mp nz).resolve_left (M_ne K h a b a b ab ab)

end PrimeRota.Two
#print axioms PrimeRota.Two.patch_of_absence
