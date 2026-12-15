import AllDimensions

/-!
# Sharp completion for any finite number of parallel ternary cosets

A bad pair can be isolated inside a family of arbitrarily many cosets.
The remaining cosets can all be full, with no other obstruction introduced.
-/
namespace TernaryDensity.Family
open Tower
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

variable {A X I : Type}

/-- A profile forces completion when every trifferent selection of the
specified sizes forces the whole family to be trifferent. -/
def Forces (M : Nat) (n : A → Nat) : Prop :=
  ∀ (X I : Type), (∃ l : List I, ∀ i, i ∈ l) →
    ∀ (L : List X), L.length = M → L.Nodup → (∀ x, x ∈ L) →
    ∀ (op : X → X → X) (v : X → Word I) (g : A → Word I),
      (∀ x y i, v (op x y) i = v x i - v y i) →
      (∀ x, (L.map (op x)).Perm L) → (∀ x, (L.map (fun t => op t x)).Perm L) →
      (∀ c x d y, word g v c x = word g v d y → c = d ∧ x = y) →
      ∀ keep, (∀ c, size L keep c = n c) →
      Good g v keep → Good g v (fun _ _ => true)

/-- The larger of each pair of sizes carries the coefficient two. -/
def Test (M : Nat) (n : A → Nat) : Prop :=
  ∀ a b, a ≠ b → 2*M < 2*n a + n b ∨ 2*M < 2*n b + n a

theorem upper {M : Nat} {n : A → Nat} (many : ∀ a : A, ∃ b, a ≠ b)
    (test : Test M n) : Forces M n := by
  intro X I _ L len _ _ op v g lin left right _ keep sizes good
  apply completion g v L op lin left right keep good many
  intro a b ne
  rw [sizes,sizes,len]
  exact test a b ne

/-- A pure tag block and shifted copies of the old coordinates. -/
abbrev Index (A I : Type) := (A × A) ⊕ (A × F × I)

theorem finite (af : ∃ l : List A, ∀ a, a ∈ l) (hf : ∃ l : List I, ∀ i, i ∈ l) :
    ∃ l : List (Index A I), ∀ i, i ∈ l := by
  obtain ⟨L,h⟩ := af
  obtain ⟨K,w⟩ := hf
  have tag := list_product L L h h
  have copy := list_product L _ h (list_product field K (by decide) w)
  let M := field.flatMap fun i => K.map fun j => (i,j)
  refine ⟨List.map Sum.inl (L.flatMap fun i => L.map fun j => (i,j)) ++
    List.map Sum.inr (L.flatMap fun i => M.map fun j => (i,j)),?_⟩
  rintro (j|i)
  · exact List.mem_append_left _ (List.mem_map_of_mem (tag j))
  · exact List.mem_append_right _ (List.mem_map_of_mem (copy i))

section
variable [DecidableEq A] (a b : A) (g : Bool → Word I) (v : X → Word I)

/-- Give the distinguished pair one tag, with all other tags distinct. -/
def tag (c : A) := if c = b then a else c
def side (c : A) : Bool := decide (c = b)

def shift (c : A) : Word (Index A I)
  | .inl (p,q) => if tag a b c = p then 0 else if tag a b c = q then 1 else 2
  | .inr (p,t,i) => (if tag a b c = p then t else 0) + g (side b c) i

def direction (x : X) : Word (Index A I)
  | .inl _ => 0
  | .inr (_,_,i) => v x i

abbrev W := word (shift a b g) (direction (A := A) v)

omit [DecidableEq A] in
theorem linear (op : X → X → X) (lin : ∀ x y i, v (op x y) i = v x i - v y i)
    (x y : X) (i : Index A I) :
    direction v (op x y) i = direction v x i - direction v y i := by
  rcases i with _|⟨_,_,i⟩
  · rfl
  · exact lin x y i

private theorem pure (c : A) (x : X) (p q : A) :
    W a b g v c x (.inl (p,q)) =
      (if tag a b c = p then 0 else if tag a b c = q then 1 else 2) :=
  (show ∀ i : F, i + 0 = i by decide) _

private theorem mixed (c : A) (x : X) (p : A) (t : F) (i : I) :
    W a b g v c x (.inr (p,t,i)) =
      (if tag a b c = p then t else 0) + word g v (side b c) x i :=
  (show ∀ i j k : F, i + j + k = i + (j + k) by decide) _ _ _

private theorem project (c : A) (x : X) (i : I) :
    W a b g v c x (.inr (a,0,i)) = word g v (side b c) x i := by
  rw [mixed,ite_self]
  exact (show ∀ j : F, 0+j=j by decide) _

theorem inject (inj : ∀ d x e y, word g v d x = word g v e y → d=e ∧ x=y)
    (c : A) (x : X) (d : A) (y : X) (eq : W a b g v c x = W a b g v d y) :
    c = d ∧ x = y := by
  have tags : tag a b c = tag a b d := by
    apply Classical.byContradiction; intro n
    have h := congrFun eq (.inl (tag a b c,tag a b d))
    rw [pure,pure] at h
    simp [Ne.symm n] at h
  obtain ⟨sides,xy⟩ := inj (side b c) x (side b d) y (by
    funext i
    rw [← project a,← project a,eq])
  refine ⟨?_,xy⟩
  unfold tag at tags
  unfold side at sides
  split at tags <;> split at tags <;> simp_all

def allowed (keep : Bool → X → Bool) (c : A) (x : X) :=
  if tag a b c = a then keep (side b c) x else true

private theorem common (c : A) (x : X) (d : A) (y : X)
    (same : tag a b c = tag a b d) (ne : W a b g v c x ≠ W a b g v d y) :
    word g v (side b c) x ≠ word g v (side b d) y := by
  intro eq
  apply ne
  funext j
  rcases j with ⟨p,q⟩|⟨p,t,i⟩
  · rw [pure,pure,same]
  · rw [mixed,mixed,same,eq]

private theorem twice (c : A) (x : X) (d : A) (y : X) (e : A) (z : X)
    (same : tag a b c = tag a b d) (other : tag a b c ≠ tag a b e)
    (ne : W a b g v c x ≠ W a b g v d y) :
    sep (W a b g v c x) (W a b g v d y) (W a b g v e z) := by
  have witness : ∃ i, word g v (side b c) x i ≠ word g v (side b d) y i := by
    apply Classical.byContradiction
    intro h
    exact common a b g v c x d y same ne
      (funext fun i => Classical.byContradiction (fun n => h ⟨i,n⟩))
  obtain ⟨i,hi⟩ := witness
  obtain ⟨t,w⟩ := (show ∀ u v w : F, u ≠ v → ∃ t : F,
    0+u ≠ 0+v ∧ 0+u ≠ t+w ∧ 0+v ≠ t+w by decide) _ _ (word g v (side b e) z i) hi
  refine ⟨.inr (tag a b e,t,i),?_⟩
  simp only [mixed,← same,ite_eq_right other, ite_true]
  exact w

theorem extend (keep : Bool → X → Bool) (good : Good g v keep)
    (tri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → sep (v x) (v y) (v z)) :
    Good (shift a b g) (direction v) (allowed a b keep) := by
  intro c x d y e z hx hy hz xy xz yz
  by_cases cd : tag a b c = tag a b d
  · by_cases ce : tag a b c = tag a b e
    · have h := common a b g v _ _ _ _ cd xy
      have k := common a b g v _ _ _ _ ce xz
      have l := common a b g v _ _ _ _ (cd.symm.trans ce) yz
      have ex : sep (word g v (side b c) x) (word g v (side b d) y) (word g v (side b e) z) := by
        by_cases ca : tag a b c = a
        · simp only [allowed, ← cd, ← ce, ite_eq_left ca] at hx hy hz
          exact good _ _ _ _ _ _ hx hy hz h k l
        have out (r : A) (eq : tag a b c = tag a b r) : side b r = false := by
          have rn : r ≠ b := by
            intro rb
            exact ca (eq.trans (by simp [tag,rb]))
          simp [side,rn]
        simp only [out c rfl,out d cd,out e ce] at h k l ⊢
        obtain ⟨i,h₁,h₂,h₃⟩ := tri x y z
          (fun e => h (by rw [e])) (fun e => k (by rw [e])) (fun e => l (by rw [e]))
        have add : ∀ p q r : F, q ≠ r → p + q ≠ p + r := by decide
        exact ⟨i,add _ _ _ h₁, add _ _ _ h₂, add _ _ _ h₃⟩
      obtain ⟨i,hi⟩ := ex
      exact ⟨.inr (a,0,i), by simp only [project]; exact hi⟩
    exact twice a b g v c x d y e z cd ce xy
  by_cases ce : tag a b c = tag a b e
  · obtain ⟨i,h,k,l⟩ := twice a b g v c x e z d y ce cd xz
    exact ⟨i,k,h,l.symm⟩
  by_cases de : tag a b d = tag a b e
  · obtain ⟨i,h,k,l⟩ := twice a b g v d y e z c x de (Ne.symm cd) yz
    exact ⟨i,k.symm,l.symm,h⟩
  refine ⟨.inl (tag a b c,tag a b d),?_⟩
  simp [pure,Ne.symm cd,Ne.symm ce,Ne.symm de]

private def lab (s : Bool) := if s then b else a

theorem preserve (ne : a ≠ b)
    (good : Good (shift a b g) (direction v) (fun _ _ => true)) :
    Good g v (fun _ _ => true) := by
  have side' (c : Bool) : side b (lab a b c) = c := by cases c <;> simp [side,lab,ne]
  have tag' (c : Bool) : tag a b (lab a b c) = a := by cases c <;> simp [tag,lab]
  have diff (c d : Bool) (x y : X) (w : word g v c x ≠ word g v d y) :
      W a b g v (lab a b c) x ≠ W a b g v (lab a b d) y := by
    intro e
    apply w
    funext i
    have h := congrFun e (.inr (a,0,i))
    rw [project,project,side',side'] at h
    exact h
  intro c x d y e z _ _ _ xy xz yz
  obtain ⟨i,h,k,l⟩ := good _ _ _ _ _ _ rfl rfl rfl (diff _ _ _ _ xy)
    (diff _ _ _ _ xz) (diff _ _ _ _ yz)
  rcases i with ⟨p,q⟩|⟨p,t,i⟩
  · change W _ _ _ _ _ _ _ ≠ W _ _ _ _ _ _ _ at h
    rw [pure,pure,tag',tag'] at h
    exact False.elim (h rfl)
  · simp only [mixed,tag',side'] at h k l
    exact ⟨i,fun q => h (by rw [q]),fun q => k (by rw [q]),fun q => l (by rw [q])⟩

end

/-- The failing pair may be prescribed independently of the sizes of all
other cosets. The common direction in this construction is trifferent. -/
theorem counter {m : Nat} (S : Space m) {n : A → Nat} (af : ∃ l : List A, ∀ x, x ∈ l)
    (hi : ∀ x, n x ≤ 3*m) (a b : A) (ne : a ≠ b)
    (ord : n b ≤ n a) (small : 2*n a + n b ≤ 2*(3*m)) :
    ¬Forces (3*m) n := by
  classical
  obtain ⟨K,ka,kb,good⟩ := selected_profile S (n a) (n b) ord (hi a) small
  let D := step S
  let keep := allowed a b K
  have cap (c : A) : n c ≤ ((pts S).filter (keep c)).length := by
    change n c ≤ size (pts S) keep c
    by_cases ca : c = a
    · subst c
      have q : keep a = K false := by funext x; simp [keep,allowed,side,tag,ne]
      unfold size at ka ⊢
      rw [q,ka]; exact Nat.le_refl _
    by_cases cb : c = b
    · subst c
      have q : keep b = K true := by funext x; simp [keep,allowed,side,tag]
      unfold size at kb ⊢
      rw [q,kb]; exact Nat.le_refl _
    have q : keep c = fun _ => true := by funext x; simp [keep,allowed,tag,ca,cb]
    unfold size
    rw [q,List.filter_eq_self.mpr (fun _ _ => rfl),pts_card]
    exact hi c
  have choose (c : A) := thin (pts S) (nodup S) (keep c) (n c) (cap c)
  let p := fun c => Classical.choose (choose c)
  have sub (c : A) : size (pts S) p c = n c ∧ ∀ x, p c x → keep c x :=
    Classical.choose_spec (choose c)
  have good' : Good (shift a b (f S)) (direction (u S)) p := by
    intro c x d y e z hx hy hz
    exact extend a b (f S) (u S) K good D.tri c x d y e z
      ((sub c).2 _ hx) ((sub d).2 _ hy) ((sub e).2 _ hz)
  intro force
  apply fail S
  apply preserve a b _ _ ne
  exact force D.X (Index A D.I) (finite af D.fin) D.L D.len D.nd D.all D.op
    (direction D.u) (shift a b (f S)) (linear D.u D.op D.lin) D.left D.right
    (inject a b (f S) D.u (Tower.inject S)) p (fun c => (sub c).1) good'

/-- The exact criterion for every finite family, allowing ambient length to vary. -/
theorem exact_profile (k : Nat) (n : A → Nat) (af : ∃ l : List A, ∀ x, x ∈ l)
    (many : ∀ a : A, ∃ b, a ≠ b) (hi : ∀ x, n x ≤ 3^(k+1)) :
    Forces (3^(k+1)) n ↔ Test (3^(k+1)) n := by
  rw [Nat.pow_succ,Nat.mul_comm (3^k) 3] at hi ⊢
  refine ⟨?_,upper many⟩
  intro force a b ne
  by_cases ord : n b ≤ n a
  · exact Or.inl (Nat.lt_of_not_ge (fun h => counter (tower k) af hi a b ne ord h force))
  exact Or.inr (Nat.lt_of_not_ge
    (fun h => counter (tower k) af hi b a (Ne.symm ne) (by omega) h force))

end TernaryDensity.Family

#print axioms TernaryDensity.Family.linear
#print axioms TernaryDensity.Family.inject
#print axioms TernaryDensity.Family.extend
#print axioms TernaryDensity.Family.preserve
#print axioms TernaryDensity.Family.counter
#print axioms TernaryDensity.Family.exact_profile
