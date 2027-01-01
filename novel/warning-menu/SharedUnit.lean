import SharedCap

/-!
With at most one strike at each site, a joint budget can only reduce
the universal witness size. The sharp bound is min(K,p−1).
-/

namespace Warning.SharedCap
open Warning.Witness
variable {I P A B : Type} {p d K : Nat}

/-- If every attack fits within the pool then the independent criterion applies. -/
theorem independent_iff (s : List I) (f : P → I → A) (g : P → I → B)
    (room : s.length*d ≤ K) : Fails d K s f g ↔ Witness.Fails d s f g := by
  unfold Fails Witness.Fails
  rw [liveComparison,liveComparison]
  apply not_congr
  constructor
  · intro sim x hit
    obtain ⟨y,sub⟩ := sim ⟨x,Nat.le_trans (cost_le s x) room⟩ hit
    exact ⟨y.val,sub⟩
  · intro sim x hit
    obtain ⟨y,sub⟩ := sim x.val hit
    exact ⟨⟨y,Nat.le_trans (cost_le s y) room⟩,sub⟩

theorem unit_upper (hp : 2 ≤ p) (s : List I) (nd : s.Nodup)
    (f : Fin p → I → A) (g : Fin p → I → B) (bad : Fails 1 K s f g) :
    ∃ t : List I, t ⊆ s ∧ t.Nodup ∧ t.length ≤ min K (p-1) ∧ Fails 1 K t f g := by
  obtain ⟨u,us,dn,small,b⟩ := upper s nd f g bad
  have b' := (independent_iff u f g (by simpa using small : u.length*1 ≤ K)).mp b
  obtain ⟨t,tu,dt,ht,bt⟩ := Witness.upper (by decide) hp u dn f g b'
  have tk := Nat.le_trans (dt.length_le_of_subset tu) small
  have h : bound p 1 ≤ p-1 := (bound_le (by decide) hp).mpr (by omega)
  exact ⟨t,fun _ hi => us (tu hi),dt,by omega,
    (independent_iff t f g (by simpa using tk)).mpr bt⟩

/-- Collapse the tail of the roster onto the last of r options. -/
def capped (r : Nat) (q : Fin p) (_ : Nat) := min q.val (r-1)

private theorem length_bound (s : List Nat) (x : Out Nat Nat 1) :
    (s.flatMap fun i => (x i).val).length ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have : (x i).val.length ≤ 1 := (x i).property
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem unit_necessary {r : Nat} (rp : r < p) (t : List Nat)
    (bad : Fails 1 K t (capped (p := p) r) distinct) : r ≤ t.length := by
  obtain ⟨x,_,hit,_⟩ := (failure_iff _ _ _).mp bad
  have sub : List.range r ⊆ t.flatMap (fun i => (x i).val) := by
    intro a ha
    have h := List.mem_range.mp ha
    obtain ⟨i,hi,hx⟩ := hit ⟨a,by omega⟩
    have eq : min a (r-1) = a := by omega
    exact List.mem_flatMap.mpr ⟨i,hi,by simpa only [capped,eq] using hx⟩
  have n := List.nodup_range.length_le_of_subset sub
  rw [List.length_range] at n
  exact Nat.le_trans n (length_bound t x)

theorem unit_sharp (hp : 2 ≤ p) (hK : 0 < K) :
    let r := min K (p-1)
    Fails 1 K (List.range r) (capped (p := p) r) distinct ∧
    ∀ t : List Nat, t.length < r → ¬ Fails 1 K t (capped (p := p) r) distinct := by
  let r := min K (p-1)
  have pos : 0 < r := by unfold r; omega
  have rp : r < p := by unfold r; omega
  refine ⟨?_,fun t small bad => Nat.not_le_of_lt small (unit_necessary rp t bad)⟩
  have room : (List.range r).length * 1 ≤ K := by simp [r]; omega
  apply (independent_iff _ _ _ room).mpr
  apply (Witness.failure_iff _ _ _).mpr
  let x : Out Nat Nat 1 := fun i => ⟨[i],Nat.le_refl _⟩
  refine ⟨x,?_,r-1,List.mem_range.mpr (by omega),?_⟩
  · intro q
    exact ⟨min q.val (r-1),List.mem_range.mpr (by omega),by simp [x,capped,r]⟩
  · rintro ⟨l,hl,sub⟩
    have h₀ : r-1 ∈ l := sub ⟨r-1,by omega⟩ (by simp [x,capped,r])
    have h₁ : r ∈ l := sub ⟨r,rp⟩ (by simp [x,capped]; omega)
    have nd : [r-1,r].Nodup := by simp; omega
    have inList : [r-1,r] ⊆ l := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> assumption
    have low := nd.length_le_of_subset inList
    simp at low
    omega

end Warning.SharedCap
