/-! Atlas 475. A convex-geometric sufficient condition for strictness
simultaneously for an entire family of projections. The analytic input
producing boundary profiles in this position remains open. -/
namespace Atlas.HotSpots

variable {V L : Type} {seg : V → V → V → Prop}

/-- P is exactly the leaf support of a tree of strictly positive binary
    mixtures. seg a x b means that x is between a and b. -/
inductive Mixture (seg : V → V → V → Prop) : (V → Prop) → V → Prop where
  | leaf (v : V) : Mixture seg (fun w => w = v) v
  | join {P Q : V → Prop} {a x b : V} : Mixture seg P a → Mixture seg Q b →
      seg a x b → Mixture seg (fun w => P w ∨ Q w) x

variable [LT L]

def Projects (seg : V → V → V → Prop) (f : V → L) : Prop :=
  ∀ a x b, seg a x b →
    (f a = f x ∧ f b = f x) ∨ (f a < f x ∧ f x < f b) ∨ (f b < f x ∧ f x < f a)

def Straddle (P : V → Prop) (f : V → L) (x : V) :=
  (∃ y, P y ∧ f y < f x) ∧ (∃ z, P z ∧ f x < f z)

theorem inhabited {P : V → Prop} {x : V} (t : Mixture seg P x) : ∃ y, P y := by
  induction t with
  | leaf v => exact ⟨v,rfl⟩
  | join _ _ _ ih _ =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨y,Or.inl hy⟩

theorem alternatives (trans : ∀ a b c : L, a < b → b < c → a < c)
    {f : V → L} (proj : Projects seg f) {P : V → Prop} {x : V}
    (t : Mixture seg P x) : (∀ y, P y → f y = f x) ∨ Straddle P f x := by
  have below {S : V → Prop} {u v : V} (m : Mixture seg S u)
      (h : (∀ y, S y → f y = f u) ∨ Straddle S f u) (lt : f u < f v) :
      ∃ y, S y ∧ f y < f v := by
    rcases h with eq | ⟨⟨y,hy,le⟩,_⟩
    · obtain ⟨y,hy⟩ := inhabited m
      exact ⟨y,hy,by rw [eq y hy]; exact lt⟩
    · exact ⟨y,hy,trans _ _ _ le lt⟩
  have above {S : V → Prop} {u v : V} (m : Mixture seg S u)
      (h : (∀ y, S y → f y = f u) ∨ Straddle S f u) (lt : f v < f u) :
      ∃ y, S y ∧ f v < f y := by
    rcases h with eq | ⟨_,⟨y,hy,gt⟩⟩
    · obtain ⟨y,hy⟩ := inhabited m
      exact ⟨y,hy,by rw [eq y hy]; exact lt⟩
    · exact ⟨y,hy,trans _ _ _ lt gt⟩
  induction t with
  | leaf v => exact Or.inl (fun y h => congrArg f h)
  | @join P Q a x b l r s il ir =>
    rcases proj a x b s with ⟨e,d⟩|⟨u,v⟩|⟨u,v⟩
    · rcases il with hl|⟨⟨y,hy,ly⟩,⟨z,hz,gz⟩⟩
      · rcases ir with hr|⟨⟨y,hy,ly⟩,⟨z,hz,gz⟩⟩
        · left
          intro w hw
          exact hw.elim (fun p => (hl w p).trans e) (fun q => (hr w q).trans d)
        · rw [d] at ly gz
          exact Or.inr ⟨⟨y,Or.inr hy,ly⟩,⟨z,Or.inr hz,gz⟩⟩
      · rw [e] at ly gz
        exact Or.inr ⟨⟨y,Or.inl hy,ly⟩,⟨z,Or.inl hz,gz⟩⟩
    · obtain ⟨y,hy,ly⟩ := below l il u
      obtain ⟨z,hz,gz⟩ := above r ir v
      exact Or.inr ⟨⟨y,Or.inl hy,ly⟩,⟨z,Or.inr hz,gz⟩⟩
    · obtain ⟨y,hy,ly⟩ := below r ir u
      obtain ⟨z,hz,gz⟩ := above l il v
      exact Or.inr ⟨⟨y,Or.inr hy,ly⟩,⟨z,Or.inl hz,gz⟩⟩

/-- One mixture per interior profile works for every projection in F.
    For eigenfunction evaluations, the missing input is to build these
    mixtures with support separating every nonzero coefficient vector. -/
theorem entire_family (trans : ∀ a b c : L, a < b → b < c → a < c)
    (interior boundary : V → Prop) (F : (V → L) → Prop)
    (affine : ∀ f, F f → Projects seg f)
    (cert : ∀ x, interior x → ∃ P, Mixture seg P x ∧ (∀ y, P y → boundary y) ∧
      ∀ f, F f → ∃ y z, P y ∧ P z ∧ f y ≠ f z) :
    ∀ f, F f → ∀ x, interior x → Straddle boundary f x := by
  intro f hf x hx
  obtain ⟨P,t,sub,separates⟩ := cert x hx
  rcases alternatives trans (affine f hf) t with eq|⟨⟨y,hy,lo⟩,⟨z,hz,hi⟩⟩
  · obtain ⟨y,z,hy,hz,ne⟩ := separates f hf
    exact False.elim (ne ((eq y hy).trans (eq z hz).symm))
  · exact ⟨⟨y,sub y hy,lo⟩,⟨z,sub z hz,hi⟩⟩

#print axioms alternatives
#print axioms entire_family
end Atlas.HotSpots
