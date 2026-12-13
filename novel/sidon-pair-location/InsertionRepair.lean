import SidonPairLocation

/-!
# Sharp deletion obstruction for a one-point Sidon extension

For a candidate outside a Sidon set, each old vertex owns at most one
mixed collision as its head and at most one as either of its two tails.
Hence deleting d old vertices can eliminate at most 2*d distinct mixed
collision certificates. The coefficient two is attained.
-/

namespace SidonInsertionRepair

open SidonPairLocation

structure Triple where
  head : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Valid (A : List Nat) (x : Nat) (p : Triple) : Prop :=
  p.head ∈ A ∧ p.lo ∈ A ∧ p.hi ∈ A ∧ p.lo ≤ p.hi ∧
    x + p.head = p.lo + p.hi

private def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l =>
    let r := distinct l
    if a ∈ r then r else a :: r

private theorem mem_distinct {α : Type} [DecidableEq α] (l : List α) (b : α) :
    b ∈ distinct l ↔ b ∈ l := by
  induction l generalizing b with
  | nil => simp [distinct]
  | cons a l ih =>
    change b ∈ (if a ∈ distinct l then distinct l else a :: distinct l) ↔ b ∈ a :: l
    split
    · rename_i h
      rw [ih b, List.mem_cons]
      constructor
      · exact Or.inr
      · intro hb
        rcases hb with he | hb
        · exact he.symm ▸ (ih a).mp h
        · exact hb
    · rw [List.mem_cons, List.mem_cons, ih b]

private theorem distinct_nodup {α : Type} [DecidableEq α] (l : List α) :
    (distinct l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    change (if a ∈ distinct l then distinct l else a :: distinct l).Nodup
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

private def rawTriples (A : List Nat) : List Triple :=
  A.flatMap fun h => A.flatMap fun l => A.map fun r => ⟨h, l, r⟩

private theorem mem_rawTriples (A : List Nat) (p : Triple) :
    p ∈ rawTriples A ↔ p.head ∈ A ∧ p.lo ∈ A ∧ p.hi ∈ A := by
  unfold rawTriples
  constructor
  · intro hp
    obtain ⟨h, hh, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hp
    subst p
    exact ⟨hh, hl, hr⟩
  · rintro ⟨hh, hl, hr⟩
    exact List.mem_flatMap.mpr ⟨p.head, hh,
      List.mem_flatMap.mpr ⟨p.lo, hl,
        List.mem_map.mpr ⟨p.hi, hr, by cases p; rfl⟩⟩⟩

/-- All distinct mixed certificates, including diagonal tail pairs. -/
def collisions (A : List Nat) (x : Nat) : List Triple :=
  distinct ((rawTriples A).filter fun p =>
    decide (p.lo ≤ p.hi ∧ x + p.head = p.lo + p.hi))

theorem mem_collisions (A : List Nat) (x : Nat) (p : Triple) :
    p ∈ collisions A x ↔ Valid A x p := by
  simp only [collisions, mem_distinct, List.mem_filter, mem_rawTriples,
    decide_eq_true_eq, Valid, and_assoc]

theorem collisions_nodup (A : List Nat) (x : Nat) :
    (collisions A x).Nodup :=
  distinct_nodup _

/-- Each head occurs in at most one normalized mixed certificate. -/
theorem head_unique {A : List Nat} {x : Nat} (hA : IsSidon A)
    {p q : Triple} (hp : Valid A x p) (hq : Valid A x q)
    (he : p.head = q.head) : p = q := by
  rcases hp with ⟨hph, hpl, hpr, hpo, hpe⟩
  rcases hq with ⟨hqh, hql, hqr, hqo, hqe⟩
  have hs : p.lo + p.hi = q.lo + q.hi := by omega
  obtain ⟨hl, hr⟩ := sum_owner_unique hA hpl hpr hql hqr hpo hqo hs
  cases p
  cases q
  simp_all

private def other (p : Triple) (v : Nat) : Nat :=
  if p.lo = v then p.hi else p.lo

private theorem other_spec {A : List Nat} {x : Nat} {p : Triple} {v : Nat}
    (hp : Valid A x p) (hv : p.lo = v ∨ p.hi = v) :
    v ∈ A ∧ other p v ∈ A ∧ v + other p v = p.lo + p.hi := by
  rcases hp with ⟨_, hl, hr, _, _⟩
  by_cases he : p.lo = v
  · refine ⟨he ▸ hl, ?_, ?_⟩
    · simpa [other, he] using hr
    · simp [other, he]
  · have hr' := hv.resolve_left he
    refine ⟨hr' ▸ hr, ?_, ?_⟩
    · simpa [other, he] using hl
    · simp [other, he, hr', Nat.add_comm]

/-- A vertex cannot occur in the tail pair of two different certificates. -/
theorem tail_unique {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    {p q : Triple} (hp : Valid A x p) (hq : Valid A x q) {v : Nat}
    (hpv : p.lo = v ∨ p.hi = v) (hqv : q.lo = v ∨ q.hi = v) : p = q := by
  obtain ⟨hv, hpother, hep⟩ := other_spec hp hpv
  obtain ⟨_, hqother, heq⟩ := other_spec hq hqv
  have ep := hp.2.2.2.2
  have eq := hq.2.2.2.2
  have hsum : p.head + other q v = q.head + other p v := by omega
  rcases hA p.head hp.1 (other q v) hqother q.head hq.1
      (other p v) hpother hsum with ⟨h, _⟩ | ⟨h, _⟩
  · exact head_unique hA hp hq h
  · have he : x = v := by omega
    exact (hx (he.symm ▸ hv)).elim

private theorem unique_length_le_one {α : Type} (l : List α) (hn : l.Nodup)
    (hu : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b t =>
      have he := hu a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
      exfalso
      apply (List.nodup_cons.mp hn).1
      rw [he]
      exact List.mem_cons_self

private theorem filter_partition {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem loss_le_one {α : Type} (p : α → Bool) (l : List α)
    (hn : l.Nodup)
    (hu : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) :
    l.length ≤ (l.filter fun a => !p a).length + 1 := by
  have hn' : (l.filter p).Nodup := List.Pairwise.filter p hn
  have h1 := unique_length_le_one (l.filter p) hn' (by
    intro a ha b hb
    exact hu a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
      (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2)
  have h2 := filter_partition p l
  omega

/-- The complete two-role charging inequality for an arbitrary deletion cover. -/
theorem cover_bound {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    (D : List Nat) (L : List Triple) (hn : L.Nodup)
    (hvalid : ∀ c ∈ L, Valid A x c)
    (hhit : ∀ c ∈ L, c.head ∈ D ∨ c.lo ∈ D ∨ c.hi ∈ D) :
    L.length ≤ 2 * D.length := by
  induction D generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons c cs =>
      have h := hhit c List.mem_cons_self
      simp at h
  | cons v D ih =>
    let p : Triple → Bool := fun c => decide (c.head = v)
    let q : Triple → Bool := fun c => decide (c.lo = v ∨ c.hi = v)
    let L₁ := L.filter fun c => !p c
    let L₂ := L₁.filter fun c => !q c
    have hn₁ : L₁.Nodup := List.Pairwise.filter _ hn
    have hn₂ : L₂.Nodup := List.Pairwise.filter _ hn₁
    have hvalid₁ : ∀ c ∈ L₁, Valid A x c := fun c hc =>
      hvalid c (List.mem_filter.mp hc).1
    have hvalid₂ : ∀ c ∈ L₂, Valid A x c := fun c hc =>
      hvalid₁ c (List.mem_filter.mp hc).1
    have h₁ : L.length ≤ L₁.length + 1 := loss_le_one p L hn (by
      intro c hc e he hpc hpe
      have hc' : c.head = v := by simpa [p] using hpc
      have he' : e.head = v := by simpa [p] using hpe
      exact head_unique hA (hvalid c hc) (hvalid e he) (hc'.trans he'.symm))
    have h₂ : L₁.length ≤ L₂.length + 1 := loss_le_one q L₁ hn₁ (by
      intro c hc e he hqc hqe
      have hc' : c.lo = v ∨ c.hi = v := by simpa [q] using hqc
      have he' : e.lo = v ∨ e.hi = v := by simpa [q] using hqe
      exact tail_unique hA hx (hvalid₁ c hc) (hvalid₁ e he) hc' he')
    have hhit₂ : ∀ c ∈ L₂, c.head ∈ D ∨ c.lo ∈ D ∨ c.hi ∈ D := by
      intro c hc
      have hc₂ := List.mem_filter.mp (show c ∈ L₁.filter (fun c => !q c) from hc)
      have hc₁ := List.mem_filter.mp (show c ∈ L.filter (fun c => !p c) from hc₂.1)
      have nh : c.head ≠ v := by
        intro he
        have hbad := hc₁.2
        simp [p, he] at hbad
      have nt : ¬ (c.lo = v ∨ c.hi = v) := by
        intro he
        have hbad := hc₂.2
        simp [q] at hbad
        rcases he with he | he
        · exact hbad.1 he
        · exact hbad.2 he
      rcases hhit c hc₁.1 with h | h | h
      · exact Or.inl ((List.mem_cons.mp h).resolve_left nh)
      · exact Or.inr (Or.inl ((List.mem_cons.mp h).resolve_left
          (fun he => nt (Or.inl he))))
      · exact Or.inr (Or.inr ((List.mem_cons.mp h).resolve_left
          (fun he => nt (Or.inr he))))
    have h₃ := ih L₂ hn₂ hvalid₂ hhit₂
    simp only [List.length_cons]
    omega

/-- The old vertices not selected for deletion. -/
def remaining (A D : List Nat) : List Nat :=
  A.filter fun a => decide (a ∉ D)

private theorem hit_of_insert {A D : List Nat} {x : Nat} (hx : x ∉ A)
    (hR : IsSidon (x :: remaining A D)) {c : Triple} (hc : Valid A x c) :
    c.head ∈ D ∨ c.lo ∈ D ∨ c.hi ∈ D := by
  by_cases h : c.head ∈ D ∨ c.lo ∈ D ∨ c.hi ∈ D
  · exact h
  · exfalso
    rcases hc with ⟨hh, hl, hr, _, he⟩
    have nh : c.head ∉ D := fun hm => h (Or.inl hm)
    have nl : c.lo ∉ D := fun hm => h (Or.inr (Or.inl hm))
    have nr : c.hi ∉ D := fun hm => h (Or.inr (Or.inr hm))
    have keep (a : Nat) (ha : a ∈ A) (hd : a ∉ D) : a ∈ x :: remaining A D :=
      List.mem_cons_of_mem x (List.mem_filter.mpr ⟨ha, by simp [hd]⟩)
    rcases hR x List.mem_cons_self c.head (keep _ hh nh)
        c.lo (keep _ hl nl) c.hi (keep _ hr nr) he with ⟨e, _⟩ | ⟨e, _⟩
    · exact hx (e.symm ▸ hl)
    · exact hx (e.symm ▸ hr)

/-- Every successful insertion after deleting D destroys at least all mixed
certificates, and each deleted vertex can destroy at most two of them.
The enumerated count is exact (all normalized triples, no duplicates). -/
theorem insertion_deletion_lower_bound {A D : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hR : IsSidon (x :: remaining A D)) :
    (collisions A x).length ≤ 2 * D.length := by
  have hv : ∀ c ∈ collisions A x, Valid A x c :=
    fun c hc => (mem_collisions A x c).mp hc
  exact cover_bound hA hx D (collisions A x) (collisions_nodup A x) hv
    (fun c hc => hit_of_insert hx hR (hv c hc))

/-- Sharpness: the two certificates (2;1,1) and (4;2,2) are both
destroyed by deleting 2. The retained Sidon set admits the new vertex 0. -/
theorem two_is_sharp :
    IsSidon [1, 2, 4] ∧ 0 ∉ ([1, 2, 4] : List Nat) ∧
      IsSidon (0 :: remaining [1, 2, 4] [2]) ∧
      (collisions [1, 2, 4] 0).length = 2 * ([2] : List Nat).length := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · exact (checkSidon_iff.mp (show checkSidon [1, 2, 4] = true from by decide)).2
  · exact (checkSidon_iff.mp
      (show checkSidon (0 :: remaining [1, 2, 4] [2]) = true from by decide)).2

example : (collisions [] 0).length = 0 := by decide
example : (collisions [1, 2, 4] 0).length = 2 := by decide
example : checkSidon (0 :: remaining [1, 2, 4] []) = false := by decide

#print axioms mem_collisions
#print axioms collisions_nodup
#print axioms head_unique
#print axioms tail_unique
#print axioms cover_bound
#print axioms insertion_deletion_lower_bound
#print axioms two_is_sharp

end SidonInsertionRepair
