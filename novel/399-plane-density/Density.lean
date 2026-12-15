/-!
Exact density threshold for filling parallel ternary affine subspaces.

Coordinates and parameter types are arbitrary. The two permutation identities
encode the two translations of the subtraction table of the parameter space.
-/
namespace TernaryDensity
variable {I X A : Type}

abbrev Word (I : Type) := I → Fin 3
def sep (x y z : Word I) : Prop :=
  ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i

def word (f : A → Word I) (u : X → Word I) (a : A) (x : X) : Word I :=
  fun i => f a i + u x i

def Good (f : A → Word I) (u : X → Word I) (keep : A → X → Bool) : Prop :=
  ∀ a x b y c z, keep a x → keep b y → keep c z →
    word f u a x ≠ word f u b y → word f u a x ≠ word f u c z →
    word f u b y ≠ word f u c z →
    sep (word f u a x) (word f u b y) (word f u c z)

def size (L : List X) (keep : A → X → Bool) (a : A) : Nat :=
  (L.filter (keep a)).length

private theorem meet (L : List X) (p q r : X → Bool)
    (h : 2*L.length < (L.filter p).length + (L.filter q).length + (L.filter r).length) :
    ∃ t, p t = true ∧ q t = true ∧ r t = true := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases e : p a = true ∧ q a = true ∧ r a = true
    · exact ⟨a,e⟩
    apply ih
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp [hp,hq,hr] at e h <;> omega

private theorem amount (L : List X) (t : X → X) (p : X → Bool)
    (e : (L.map t).Perm L) : (L.filter (p ∘ t)).length = (L.filter p).length := by
  have h := (e.filter p).length_eq
  rwa [List.filter_map,List.length_map] at h

private theorem transport (f : A → Word I) (u : X → Word I)
    (L : List X) (keep : A → X → Bool) (good : Good f u keep)
    (a b c : A) (x y z : Word I) (tx ty tz : X → X)
    (px : (L.map tx).Perm L) (py : (L.map ty).Perm L) (pz : (L.map tz).Perm L)
    (g : X → I → Fin 3 → Fin 3)
    (inj : ∀ t i v w, g t i v = g t i w → v = w)
    (ex : ∀ t i, word f u a (tx t) i = g t i (x i))
    (ey : ∀ t i, word f u b (ty t) i = g t i (y i))
    (ez : ∀ t i, word f u c (tz t) i = g t i (z i))
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (n : 2*L.length < size L keep a + size L keep b + size L keep c) :
    sep x y z := by
  have bound : 2*L.length < (L.filter (keep a ∘ tx)).length +
      (L.filter (keep b ∘ ty)).length + (L.filter (keep c ∘ tz)).length := by
    rw [amount L tx _ px,amount L ty _ py,amount L tz _ pz]
    exact n
  obtain ⟨t,hx,hy,hz⟩ := meet _ _ _ _ bound
  have distinct (r s : Word I) (p q : Word I)
      (rp : ∀ i, p i = g t i (r i)) (sq : ∀ i, q i = g t i (s i)) (ne : r ≠ s) : p ≠ q := by
    intro h
    apply ne
    funext i
    exact inj t i _ _ ((rp i).symm.trans ((congrFun h i).trans (sq i)))
  obtain ⟨i,h1,h2,h3⟩ := good a _ b _ c _ hx hy hz
    (distinct x y _ _ (ex t) (ey t) xy) (distinct x z _ _ (ex t) (ez t) xz)
    (distinct y z _ _ (ey t) (ez t) yz)
  simp only [ex,ey,ez] at h1 h2 h3
  exact ⟨i,fun h => h1 (congrArg _ h),fun h => h2 (congrArg _ h),fun h => h3 (congrArg _ h)⟩

/-- No trifference of the common direction is assumed. -/
theorem completion (f : A → Word I) (u : X → Word I)
    (L : List X) (op : X → X → X)
    (lin : ∀ x t i, u (op x t) i = u x i - u t i)
    (left : ∀ x, (L.map (op x)).Perm L)
    (right : ∀ x, (L.map (fun t => op t x)).Perm L)
    (keep : A → X → Bool) (good : Good f u keep)
    (many : ∀ a : A, ∃ b, a ≠ b)
    (threshold : ∀ a b, a ≠ b →
      2*L.length < 2*size L keep a + size L keep b ∨
      2*L.length < 2*size L keep b + size L keep a) :
    Good f u (fun _ _ => true) := by
  have direct (a b c : A) (x y z : X)
      (xy : word f u a x ≠ word f u b y) (xz : word f u a x ≠ word f u c z)
      (yz : word f u b y ≠ word f u c z)
      (n : 2*L.length < size L keep a + size L keep b + size L keep c) :
      sep (word f u a x) (word f u b y) (word f u c z) := by
    have sub (a : A) (x t : X) (i : I) :
        word f u a (op x t) i = word f u a x i - u t i := by
      unfold word
      rw [lin]
      exact (show ∀ a b c : Fin 3, a+(b-c)=a+b-c by decide) _ _ _
    exact transport f u L keep good a b c _ _ _ _ _ _ (left x) (left y) (left z)
      (fun t i d => d - u t i)
      (fun t i => (show ∀ a b c : Fin 3, b-a=c-a → b=c by decide) (u t i))
      (sub a x) (sub b y) (sub c z) xy xz yz n
  have pair (a b : A) (x y z : X)
      (xy : word f u a x ≠ word f u a y) (xz : word f u a x ≠ word f u b z)
      (yz : word f u a y ≠ word f u b z) :
      sep (word f u a x) (word f u a y) (word f u b z) := by
    by_cases k : 2*L.length < size L keep a + size L keep a + size L keep b
    · exact direct a a b x y z xy xz yz k
    obtain ⟨c,d,hd,hn⟩ : ∃ c d, (a = b ∧ c = d ∨ c = b ∧ d = a) ∧
        2*L.length < size L keep c + size L keep c + size L keep d := by
      by_cases e : a = b
      · subst b
        obtain ⟨c,hc⟩ := many a
        have h := threshold a c hc
        exact ⟨c,c,Or.inl ⟨rfl,rfl⟩,by omega⟩
      · have h := threshold a b e
        exact ⟨b,a,Or.inr ⟨rfl,rfl⟩,by omega⟩
    let g := fun t i (v : Fin 3) => f a i + f c i + u t i - v
    have flip (x t : X) (i : I) : word f u c (op t x) i = g t i (word f u a x i) := by
      unfold word g
      rw [lin]
      exact (show ∀ a b c d : Fin 3, b + (c-d) = a+b+c-(a+d) by decide) _ _ _ _
    have last (t : X) (i : I) : word f u d (op t z) i = g t i (word f u b z i) := by
      rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact flip _ _ _
      · unfold word g
        rw [lin]
        exact (show ∀ a b c d : Fin 3, a + (c-d) = a+b+c-(b+d) by decide) _ _ _ _
    exact transport f u L keep good c c d _ _ _ _ _ _ (right x) (right y) (right z) g
      (fun t i => (show ∀ a b c : Fin 3, a-b=a-c → b=c by decide)
        (f a i + f c i + u t i))
      (flip x) (flip y) last xy xz yz hn
  intro a x b y c z _ _ _ xy xz yz
  by_cases ab : a = b
  · subst b
    exact pair a c x y z xy xz yz
  by_cases ac : a = c
  · subst c
    obtain ⟨i,h,k,v⟩ := pair a b x z y xz xy yz.symm
    exact ⟨i,k,h,v.symm⟩
  by_cases bc : b = c
  · subst c
    obtain ⟨i,h,k,v⟩ := pair b a y z x yz xy.symm xz.symm
    exact ⟨i,k.symm,v.symm,h⟩
  apply direct a b c x y z xy xz yz
  have h := threshold a b ab
  have k := threshold a c ac
  have v := threshold b c bc
  omega
end TernaryDensity

#print axioms TernaryDensity.completion
