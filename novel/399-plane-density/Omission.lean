import ManyCosets

/-!
The exact aggregate omission budget, including all failure profiles on
the boundary. Here u=3^k and each coset has 3u words.
-/
namespace TernaryDensity.Family
variable {A : Type}

def omissions (M : Nat) (n : A → Nat) (L : List A) : Nat :=
  (L.map (fun c => M - n c)).sum

private theorem split_off (a b : A) {L : List A} (all : ∀ c, c ∈ L) (ne : a ≠ b) :
    ∃ R, L.Perm (a :: b :: R) := by
  classical
  have q := List.perm_cons_erase (all a)
  have h : b ∈ L.erase a := (List.mem_erase_of_ne ne.symm).mpr (all b)
  exact ⟨_,q.trans (.cons a (List.perm_cons_erase h))⟩

private theorem add_pair {a b : A} {L R : List A} (M : Nat) (n : A → Nat)
    (perm : L.Perm (a :: b :: R)) :
    omissions M n L = (M - n a) + ((M - n b) + omissions M n R) := by
  have sum_eq {P Q : List Nat} (pr : P.Perm Q) : P.sum = Q.sum := by
    induction pr with
    | nil => rfl
    | cons _ _ h => simp only [List.sum_cons,h]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ h j => exact h.trans j
  unfold omissions
  rw [sum_eq (perm.map (fun c => M - n c))]
  rfl

private theorem zero_iff {M : Nat} {n : A → Nat} (hi : ∀ c, n c ≤ M) (R : List A) :
    omissions M n R = 0 ↔ ∀ c ∈ R, n c = M := by
  induction R with
  | nil => simp [omissions]
  | cons a R ih =>
    change (M - n a) + omissions M n R = 0 ↔ _
    simp only [Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    apply and_congr_left'
    have := hi a
    omega

/-- Below the threshold completion is forced in every finite length. -/
theorem few_omissions {u : Nat} {n : A → Nat}
    (many : ∀ a : A, ∃ b, a ≠ b) {L : List A} (all : ∀ c, c ∈ L)
    (low : omissions (3*u) n L < 2*u) :
    Forces (3*u) n := by
  apply upper many
  intro a b ne
  obtain ⟨R,pr⟩ := split_off a b all ne
  rw [add_pair _ _ pr] at low
  omega

/-- At or below the boundary, exactly two equal deficits can fail.
The reverse implication constructs a failure in some finite length. -/
theorem equality_profile {k : Nat} {n : A → Nat}
    (many : ∀ a : A, ∃ b, a ≠ b) {L : List A} (all : ∀ c, c ∈ L)
    (hi : ∀ x, n x ≤ 3*3^k) (low : omissions (3*3^k) n L ≤ 2*3^k) :
    ¬ Forces (3*3^k) n ↔
      ∃ a b, a ≠ b ∧ n a = 2*3^k ∧ n b = 2*3^k ∧
        ∀ c, c ≠ a → c ≠ b → n c = 3*3^k := by
  have eq := exact_profile k n ⟨L,all⟩ many
  rw [Nat.pow_succ,Nat.mul_comm (3^k) 3] at eq
  rw [eq hi]
  constructor
  · intro bad
    apply Classical.byContradiction; intro h
    apply bad
    intro a b ne
    obtain ⟨R,pr⟩ := split_off a b all ne
    rw [add_pair _ _ pr] at low
    apply Classical.byContradiction; intro no
    apply h
    refine ⟨a,b,ne,by omega,by omega,?_⟩
    have rest : omissions (3*3^k) n R = 0 := by omega
    intro c ca cb
    apply (zero_iff hi R).mp rest
    have mem := pr.mem_iff.mp (all c)
    simpa [ca,cb] using mem
  · rintro ⟨a,b,ne,ha,hb,_⟩ test
    have := test a b ne
    omega

/-- Every designated pair realizes the boundary while all others are full. -/
theorem attained (k : Nat) (a b : A) (ne : a ≠ b) {L : List A}
    (all : ∀ c, c ∈ L) (nd : L.Nodup) :
    ∃ n : A → Nat, (∀ c, n c ≤ 3*3^k) ∧ omissions (3*3^k) n L = 2*3^k ∧
      n a = 2*3^k ∧ n b = 2*3^k ∧ (∀ c, c ≠ a → c ≠ b → n c = 3*3^k) ∧
      ¬ Forces (3*3^k) n := by
  classical
  let n := fun c => if c = a ∨ c = b then 2*3^k else 3*3^k
  obtain ⟨R,pr⟩ := split_off a b all ne
  have hi : ∀ c, n c ≤ 3*3^k := by intro c; unfold n; split <;> omega
  have ha : n a = 2*3^k := by simp [n]
  have hb : n b = 2*3^k := by simp [n]
  have other : ∀ c, c ≠ a → c ≠ b → n c = 3*3^k := by
    intro c ca cb; simp [n,ca,cb]
  have rest : omissions (3*3^k) n R = 0 := by
    apply (zero_iff hi R).mpr
    have h := List.nodup_cons.mp (pr.nodup_iff.mp nd)
    intro c hc
    exact other c (fun q => h.1 (List.mem_cons_of_mem _ (q ▸ hc)))
      (fun q => (List.nodup_cons.mp h.2).1 (q ▸ hc))
  refine ⟨n,hi,?_,ha,hb,other,?_⟩
  · rw [add_pair _ _ pr,rest]; omega
  exact counter (Tower.tower k) ⟨L,all⟩ hi a b ne (by omega) (by omega)

end TernaryDensity.Family

#print axioms TernaryDensity.Family.few_omissions
#print axioms TernaryDensity.Family.equality_profile
#print axioms TernaryDensity.Family.attained
