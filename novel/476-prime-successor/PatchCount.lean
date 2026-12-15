import PatchBridge

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 3000000

lemma outside_move (he : Even (Fintype.card I)) {a b i j k r s t x y z u v w : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (u0 : out r s t u) (v0 : out r s t v) (w0 : out r s t w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    mass3 a b i j k x y z = mass3 a b r s t u v w := by
  let f : Perm I := swap i r
  have fi : f i = r := swap_apply_left _ _
  have rj : r ≠ f j := by rw [← fi]; exact f.injective.ne ij
  let g := f.trans (swap (f j) s)
  have gi : g i = r := by simp [g,fi,swap_apply_of_ne_of_ne rj rs]
  have gj : g j = s := by simp [g]
  have rk : r ≠ g k := by rw [← gi]; exact g.injective.ne ik
  have sk : s ≠ g k := by rw [← gj]; exact g.injective.ne jk
  let e := g.trans (swap (g k) t)
  have ei : e i = r := by simp [e,gi,swap_apply_of_ne_of_ne rk rt]
  have ej : e j = s := by simp [e,gj,swap_apply_of_ne_of_ne sk st]
  have ek : e k = t := by simp [e]
  have tr (l : I) (hl : out i j k l) : out r s t (e l) := by
    rw [← ei,← ej,← ek]
    exact ⟨e.injective.ne hl.1,e.injective.ne hl.2.1,e.injective.ne hl.2.2⟩
  rw [move3 he a b i j k x y z e,ei,ej,ek]
  exact align he (tr x x0) (tr y y0) (tr z z0) (e.injective.ne xy)
    (e.injective.ne xz) (e.injective.ne yz) u0 v0 w0 uv uw vw

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
local notation "D" => Option (ZMod p)

/-- Count ordered pairs inside a single assignment fiber. -/
theorem patch_scores (h : 5 ≤ p) {a b i j k x y z : D}
    (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (d o : K)
    (hd : (W a b a b b a : K) - 2*(M a b a b : K) + 4*(M a b a b : K)*d = 0)
    (ho : (mass3 a b i j k x y z : K) = (M a b a b : K)*o)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (L R : D → K) (lr : ∀ u, L u * R u = 1)
    (l m n : D) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (u w g v s q : K) (c : D)
    (fi : localRow B Y L R l m n l c = (u*v,u*s,u*q))
    (gi : localRow B Y L R l m n m c = (w*v,w*s,w*q))
    (hi : localRow B Y L R l m n n c = (g*v,g*s,g*q))
    (T : Finset D) (ct : c ∉ T)
    (rep : ∀ r ∈ ({l,m,n} : Finset D), ∀ t ∈ T,
      localRow B Y L R l m n r t = (d,d,d))
    (nz : patch d o u w g v s q ≠ 0) :
    T.card * T.card - T.card ≤
      (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0 ∧ r c = l)).card := by
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0 ∧ r c = l)
  have sub : T.offDiag ⊆ S.image (fun r => (r.symm m,r.symm n)) := by
    rintro ⟨e,f⟩ hef
    obtain ⟨et,ft,ef⟩ := mem_offDiag.mp hef
    have ce : c ≠ e := fun eq => ct (eq.symm ▸ et)
    have cf : c ≠ f := fun eq => ct (eq.symm ▸ ft)
    obtain ⟨x',y',z',hx,hy,hz,hxy,hxz,hyz⟩ := fresh3 h c e f ce cf ef
    have odd : 2 < p := by omega
    have newO : (mass3 a b c e f x' y' z' : K) = (M a b a b : K)*o := by
      rw [← outside_move (even_size odd) ij ik jk ce cf ef x0 y0 z0 xy xz yz
        hx hy hz hxy hxz hyz,ho]
    by_contra miss
    apply nz
    apply patch_of_absence odd ab ce cf ef hx hy hz hxy hxz hyz d o hd newO nb by'
      L R lr l m n lm ln mn u w g v s q fi gi hi
    · intro r hr t ht
      apply rep r hr t
      simp at ht
      rcases ht with rfl | rfl
      · exact et
      exact ft
    intro r hr rc re rf
    apply miss
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr,rc⟩,
      Prod.ext (r.symm_apply_eq.mpr re.symm) (r.symm_apply_eq.mpr rf.symm)⟩
  have le := (card_le_card sub).trans card_image_le
  rw [offDiag_card] at le
  exact le

/-- A large repeated class forces the normalized base equation. -/
theorem forced_base (h : 5 ≤ p) {a b i j k x y z : D}
    (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (d o : K)
    (hd : (W a b a b b a : K) - 2*(M a b a b : K) + 4*(M a b a b : K)*d = 0)
    (ho : (mass3 a b i j k x y z : K) = (M a b a b : K)*o)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (L R : D → K) (lr : ∀ u, L u * R u = 1)
    (l m n : D) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (T : Finset D)
    (rep : ∀ r ∈ ({l,m,n} : Finset D), ∀ t ∈ T, localRow B Y L R l m n r t = (d,d,d))
    (few : (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card <
      T.card * ((T.card-1)*(T.card-1)-(T.card-1))) :
    (1+3*d)*o = 6*d^2 := by
  apply sub_eq_zero.mp
  rw [← patch_base]
  by_contra nz
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  let cost := (T.card-1)*(T.card-1)-(T.card-1)
  have each (c : D) (hc : c ∈ T) : cost ≤ (S.filter (fun r => r.symm l = c)).card := by
    have q := patch_scores h ab ij ik jk x0 y0 z0 xy xz yz d o hd ho nb by' L R lr
      l m n lm ln mn 1 1 1 d d d c
      (by simpa using rep l (by simp) c hc) (by simpa using rep m (by simp) c hc)
      (by simpa using rep n (by simp) c hc) (T.erase c) (by simp)
      (fun r hr t ht => rep r hr t (mem_erase.mp ht).2) nz
    rw [card_erase_of_mem hc] at q
    refine q.trans (card_le_card ?_)
    intro r hr
    obtain ⟨hu,hs,hrc⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hs⟩,r.symm_apply_eq.mpr hrc.symm⟩
  have w := sum_le_sum (s := T) (f := fun _ => cost)
    (g := fun c => (S.filter (fun r => r.symm l = c)).card) each
  rw [sum_card_fiberwise_eq_card_filter] at w
  apply few.not_ge
  simpa [cost] using w.trans (card_filter_le _ _)

end PrimeRota.Two
#print axioms PrimeRota.Two.patch_scores
#print axioms PrimeRota.Two.forced_base
