import Eight

/-! Rooted length spectra for genuine two-attachment gluing.
The actual cubic carrier and cycle predicate are Eight.Graph and Eight.Cycle.
The number in a rooted length counts vertices, including both endpoints:
closing by one virtual edge would give that cycle length. -/
namespace Eight.Cut

variable {n : Nat} {G : Graph n}

/-- A path on exactly k distinct vertices. -/
structure Path (G : Graph n) (p : Nat → V n) (k : Nat) : Prop where
  adj : ∀ i, i+1 < k → G.E (p i) (p (i+1))
  inj : ∀ i j, i < j → j < k → p i ≠ p j

def Spectrum (G : Graph n) (side : V n → Bool) (b : Bool)
    (u v : V n) (k : Nat) : Prop :=
  0 < k ∧ ∃ p, p 0 = u ∧ p (k-1) = v ∧ Path G p k ∧
    ∀ i, i < k → side (p i) = b

theorem reverse_path {p : Nat → V n} {k : Nat}
    (h : Path G p k) : Path G (fun i => p (k-1-i)) k := by
  constructor
  · intro i hi
    change G.E (p (k-1-i)) (p (k-1-(i+1)))
    rw [show k-1-i = k-1-(i+1)+1 by omega]
    exact G.symm (h.adj _ (by omega))
  · intro i j ij hj
    change p (k-1-i) ≠ p (k-1-j)
    exact (h.inj _ _ (by omega) (by omega)).symm

theorem reverse_spectrum {side : V n → Bool} {b : Bool} {u v : V n} {k : Nat} :
    Spectrum G side b u v k ↔ Spectrum G side b v u k := by
  have flip {x y : V n} (h : Spectrum G side b x y k) :
      Spectrum G side b y x k := by
    obtain ⟨hk,p,hx,hy,hp,hs⟩ := h
    refine ⟨hk,fun i => p (k-1-i),?_,?_,reverse_path hp,?_⟩
    · simpa using hy
    · simpa using hx
    · intro i hi
      exact hs _ (by omega)
  exact ⟨flip,flip⟩

/-- Exact splice. The path values outside their finite index ranges are
irrelevant. The two internal carriers must be disjoint. -/
theorem splice {p q : Nat → V n} {a b : Nat}
    (ha : 0 < a) (hb : 0 < b)
    (hp : Path G p a) (hq : Path G q b)
    (apart : ∀ i j, i < a → j < b → p i ≠ q j)
    (e₁ : G.E (p (a-1)) (q 0)) (e₂ : G.E (q (b-1)) (p 0)) :
    Cycle G (a+b) := by
  let f := fun i => if i < a then p i else if i < a+b then q (i-a) else p 0
  have hL (i : Nat) (hi : i < a) : f i = p i := by simp [f,hi]
  have hR (i : Nat) (lo : a ≤ i) (hi : i < a+b) : f i = q (i-a) := by
    simp [f,show ¬ i<a by omega,hi]
  have hEnd : f (a+b) = p 0 := by simp [f,show ¬ a+b<a by omega]
  refine ⟨f,by rw [hL 0 ha,hEnd],?_,?_⟩
  · intro i hi
    by_cases h : i+1 < a
    · rw [hL i (by omega),hL (i+1) h]
      exact hp.adj i h
    by_cases h' : i < a
    · rw [hL i h',hR (i+1) (by omega) (by omega),
        show i=a-1 by omega,show a-1+1-a=0 by omega]
      exact e₁
    by_cases h'' : i+1 < a+b
    · rw [hR i (by omega) hi,hR (i+1) (by omega) h'',
        show i+1-a=i-a+1 by omega]
      exact hq.adj _ (by omega)
    rw [hR i (by omega) hi,show i+1=a+b by omega,hEnd,
      show i-a=b-1 by omega]
    exact e₂
  · intro i j ij hj
    by_cases h : j < a
    · rw [hL i (by omega),hL j h]
      exact hp.inj i j ij h
    by_cases h' : i < a
    · rw [hL i h',hR j (by omega) hj]
      exact apart i (j-a) h' (by omega)
    rw [hR i (by omega) (by omega),hR j (by omega) hj]
    exact hq.inj _ _ (by omega) (by omega)

theorem spectrum_sum {side : V n → Bool} {u v w z : V n} {a b : Nat}
    (hL : Spectrum G side false u v a) (hR : Spectrum G side true w z b)
    (e₁ : G.E v w) (e₂ : G.E z u) : Cycle G (a+b) := by
  obtain ⟨ha,p,hp0,hpa,hp,hs⟩ := hL
  obtain ⟨hb,q,hq0,hqb,hq,ht⟩ := hR
  apply splice ha hb hp hq
  · intro i j hi hj he
    have h := hs i hi
    rw [he,ht j hj] at h
    contradiction
  · simpa only [hpa,hq0] using e₁
  · simpa only [hqb,hp0] using e₂

/-- Same local tariff after reversing the second attachment order.
This is path reflection, not an asserted automorphism of the whole graph. -/
theorem reflected_sum {side : V n → Bool} {u v w z : V n} {a b : Nat}
    (hL : Spectrum G side false u v a) (hR : Spectrum G side true w z b)
    (e₁ : G.E v z) (e₂ : G.E w u) : Cycle G (a+b) :=
  spectrum_sum hL (reverse_spectrum.mp hR) e₁ e₂

/-- One forbidden sum rules out a simultaneous pair of root signatures. -/
theorem forbidden_sum {side : V n → Bool} {u v w z : V n} {a b : Nat}
    (e₁ : G.E v w) (e₂ : G.E z u) (no : ¬ Cycle G (a+b))
    (hL : Spectrum G side false u v a) : ¬ Spectrum G side true w z b :=
  fun hR => no (spectrum_sum hL hR e₁ e₂)

/-- In particular a root of size k excludes the same size on the other
side whenever length 2k is forbidden. -/
theorem disjoint_power_signature {side : V n → Bool} {u v w z : V n} {k : Nat}
    (e₁ : G.E v w) (e₂ : G.E z u) (no : ¬ Cycle G (2*k))
    (hL : Spectrum G side false u v k) : ¬ Spectrum G side true w z k := by
  apply forbidden_sum e₁ e₂ _ hL
  rwa [show 2*k=k+k by omega] at no

/-- If one carrier realizes all three small root lengths, the opposite
carrier cannot realize any of them in a graph avoiding 8,16,32. This is
a finite pruning condition for the order-102 decomposition route. -/
theorem full_signature_excludes {side : V n → Bool} {u v w z : V n}
    (e₁ : G.E v w) (e₂ : G.E z u)
    (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) (h32 : ¬ Cycle G 32)
    (h4L : Spectrum G side false u v 4)
    (h8L : Spectrum G side false u v 8)
    (h16L : Spectrum G side false u v 16) :
    ¬ Spectrum G side true w z 4 ∧
    ¬ Spectrum G side true w z 8 ∧
    ¬ Spectrum G side true w z 16 := by
  exact ⟨disjoint_power_signature e₁ e₂ h8 h4L,
    disjoint_power_signature e₁ e₂ h16 h8L,
    disjoint_power_signature e₁ e₂ h32 h16L⟩

/-- Degree-tally preflight: two cut edges in a cubic bipartite side must
meet opposite colors. The hypotheses explicitly supply the actual
incidence counts: m internal edges, x,y external incidences. -/
theorem two_cut_color_balance {l r m x y : Nat}
    (hL : 3*l=m+x) (hR : 3*r=m+y) (hcut : x+y=2) :
    l=r ∧ x=1 ∧ y=1 := by omega

/-- The same tally excludes a one-edge cut (a bridge). -/
theorem bridge_impossible {l r m x y : Nat}
    (hL : 3*l=m+x) (hR : 3*r=m+y) (hcut : x+y=1) : False := by omega

-- Complementary unequal signatures also matter, while arbitrary unequal
-- powers do not automatically produce a power length.
theorem length_controls : 6+10=16 ∧ 4+12=16 ∧
    ¬ (4+8=8 ∨ 4+8=16 ∨ 4+8=32) := by decide

end Eight.Cut

#print axioms Eight.Cut.reverse_path
#print axioms Eight.Cut.reverse_spectrum
#print axioms Eight.Cut.splice
#print axioms Eight.Cut.spectrum_sum
#print axioms Eight.Cut.reflected_sum
#print axioms Eight.Cut.forbidden_sum
#print axioms Eight.Cut.disjoint_power_signature
#print axioms Eight.Cut.full_signature_excludes
#print axioms Eight.Cut.two_cut_color_balance
#print axioms Eight.Cut.bridge_impossible
#print axioms Eight.Cut.length_controls
