import Barrier
namespace Patterson
open Mixed
set_option maxHeartbeats 3000000

/-- Positions where the incoming edge switches between hub and predecessor. -/
def changed (xs ys : List Nat) (i : Nat) :=
  0<i ∧ i≤xs.sum ∧ begins xs i ≠ begins ys i

/-- Only changed positions participate in the reassignment. No constraints
on relative leg lengths or the number of consecutive joins. -/
def Exchange (xs ys : List Nat) (f : Lab) :=
  ∃ pay : Nat → Nat,
    (∀ i, changed xs ys i → changed xs ys (pay i)) ∧
    (∀ i j, changed xs ys i → changed xs ys j → pay i=pay j → i=j) ∧
    (∀ i, changed xs ys i → edge ys f i=edge xs f (pay i))

theorem exchange {xs ys : List Nat} {f : Lab} (h : Graceful xs f)
    (sz : xs.sum=ys.sum) (e : Exchange xs ys f) : Graceful ys f := by
  obtain ⟨pay,inside,inj,cost⟩ := e
  unfold Graceful at *
  rw [← sz]
  refine ⟨h.1,h.2.1,?_⟩
  intro i j pi pj hi hj eq
  have same (u) (p : 0<u) (b : u≤xs.sum) (t : ¬ changed xs ys u) :
      edge ys f u=edge xs f u := by
    have v : begins xs u=begins ys u := Classical.byContradiction fun k => t ⟨p,b,k⟩
    simp only [edge,v]
  by_cases a : changed xs ys i
  · obtain ⟨u,v,_⟩ := inside i a
    rw [cost i a] at eq
    by_cases b : changed xs ys j
    · obtain ⟨r,s,_⟩ := inside j b
      rw [cost j b] at eq
      exact inj i j a b (h.2.2 _ _ u r v s eq)
    rw [same j pj hj b] at eq
    exact absurd ((h.2.2 _ _ u pj v hj eq) ▸ inside i a : changed xs ys j) b
  rw [same i pi hi a] at eq
  by_cases b : changed xs ys j
  · obtain ⟨r,s,_⟩ := inside j b
    rw [cost j b] at eq
    exact absurd ((h.2.2 _ _ pi r hi s eq).symm ▸ inside j b : changed xs ys i) a
  rw [same j pj hj b] at eq
  exact h.2.2 _ _ pi pj hi hj eq

private theorem covers {xs : List Nat} {f : Lab} (h : Graceful xs f)
    (w : Nat) (pw : 0<w) (hw : w≤xs.sum) : ∃ i, 0<i ∧ i≤xs.sum ∧ edge xs f i=w := by
  have bound (i) (hi : i≤xs.sum) : edge xs f i≤xs.sum := by
    have := h.1 i hi
    have := h.1 (if begins xs i then 0 else i-1) (by split <;> omega)
    unfold edge dist; omega
  have zero : edge xs f 0=0 := by simp [edge,dist]
  have pos (i) (pi : 0<i) (hi : i≤xs.sum) : edge xs f i≠0 := by
    have lt : (if begins xs i then 0 else i-1)<i := by split <;> omega
    intro eq
    unfold edge dist at eq
    have := h.2.1 _ i (Nat.le_trans (Nat.le_of_lt lt) hi) hi (by omega)
    omega
  have inj (i j) (hi : i≤xs.sum) (hj : j≤xs.sum) (e : edge xs f i=edge xs f j) : i=j := by
    by_cases a : i=0
    · subst i; rw [zero] at e
      by_cases b : j=0
      · omega
      exact absurd e.symm (pos j (by omega) hj)
    by_cases b : j=0
    · subst j; rw [zero] at e; exact absurd e (pos i (by omega) hi)
    exact h.2.2 _ _ (by omega) (by omega) hi hj e
  obtain ⟨i,b,e⟩ := onto bound inj w hw
  exact ⟨i,by by_cases a : i=0; subst i; omega; omega,b,e⟩

/-- The boundary test is also necessary for reusing the same labels. -/
theorem exchangeIff {xs ys : List Nat} {f : Lab} (h : Graceful xs f)
    (sz : xs.sum=ys.sum) : Graceful ys f ↔ Exchange xs ys f := by
  refine ⟨fun g => ?_,exchange h sz⟩
  have find (i) (a : changed xs ys i) :
      ∃ j, changed xs ys j ∧ edge ys f i=edge xs f j := by
    have pi := a.1
    have hi := a.2.1
    have lt : (if begins ys i then 0 else i-1)<i := by split <;> omega
    have b := h.1 i hi
    have c := h.1 _ (Nat.le_trans (Nat.le_of_lt lt) hi)
    have u : 0<edge ys f i := by
      have t : f (if begins ys i then 0 else i-1)≠f i :=
        fun e => absurd (h.2.1 _ _ (Nat.le_trans (Nat.le_of_lt lt) hi) hi e) (by omega)
      unfold edge dist; omega
    obtain ⟨j,pj,hj,e⟩ := covers h _ u (by unfold edge dist; omega)
    refine ⟨j,⟨pj,hj,?_⟩,e.symm⟩
    intro same
    have eq : edge ys f j=edge ys f i := by rw [← e]; simp only [edge,same]
    have v := g.2.2 _ _ pj pi (by omega) (by omega) eq
    subst j; exact a.2.2 same
  classical
  let pay := fun i => if a : changed xs ys i then Classical.choose (find i a) else i
  have spec (i) (a : changed xs ys i) :
      changed xs ys (pay i) ∧ edge ys f i=edge xs f (pay i) := by
    simpa only [pay,dite_eq_left a] using Classical.choose_spec (find i a)
  refine ⟨pay,fun i a => (spec i a).1,?_,fun i a => (spec i a).2⟩
  intro i j a b eq
  apply g.2.2 _ _ a.1 b.1 (sz ▸ a.2.1) (sz ▸ b.2.1)
  rw [(spec i a).2,(spec j b).2,eq]

private def donor : Lab := fun i => [2,7,1,8,0,4,5,6,3][i]?.getD 0

/-- Two joins exchange weights 1 and 3. Neither join works in isolation. -/
theorem crossed422 : ∃ f, Graceful [4,1,1,1,1] f ∧ f 4=0 ∧
    Exchange [4,1,1,1,1] [4,2,2] f ∧ Graceful [4,2,2] f ∧ ¬ Cuttable422 f := by
  let xs := [4,1,1,1,1]
  let ys := [4,2,2]
  have b : ∀ i : Fin 9, donor i≤8 := by decide +kernel
  have u : ∀ i j : Fin 9, donor i=donor j → i=j := by decide +kernel
  have w : ∀ i j : Fin 9, 0<i.val → 0<j.val →
      edge xs donor i=edge xs donor j → i=j := by unfold xs; decide +kernel
  have h : Graceful xs donor :=
    ⟨fun i hi => b ⟨i,Nat.lt_succ_of_le hi⟩,
     fun i j hi hj e => congrArg Fin.val (u ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ e),
     fun i j pi pj hi hj e => congrArg Fin.val (w ⟨i,Nat.lt_succ_of_le hi⟩
        ⟨j,Nat.lt_succ_of_le hj⟩ pi pj e)⟩
  have cuts (i) (a : changed xs ys i) : i=6 ∨ i=8 := by
    obtain ⟨pi,hi,ne⟩ := a
    change i≤8 at hi
    have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact absurd rfl ne
  have e : Exchange xs ys donor := by
    refine ⟨fun i => 14-i,?_,?_,?_⟩
    · intro i a; rcases cuts i a with rfl|rfl <;> unfold changed xs ys <;> decide
    · intro i j a b t
      have := cuts i a; have := cuts j b; dsimp only at t; omega
    · intro i a; rcases cuts i a with rfl|rfl <;> unfold xs ys <;> decide
  have good := exchange h (ys:=ys) rfl e
  exact ⟨donor,h,rfl,e,good,noSingleCut _ good rfl⟩
