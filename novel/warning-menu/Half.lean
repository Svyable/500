import HalfBlocks

/-! # Sharp supremum for four-symbol menus -/

namespace Warning.Half
open Warning.Seven
open Warning.Third (agreements risk)
open Role

variable {k n : Nat}

def Reply (m : Table) (r : Nat) :=
  ∀ x : Quad, ∃ a : Mode, ∃ b : Bool, four x (m (row regular a b)) ≤ r

theorem coreReplies : Reply left 2 ∧ Reply right 0 := by
  constructor <;> rintro ⟨a,b,c,d⟩ <;> revert a b c d <;> decide +kernel

private theorem tagReply (x : Triple) : ∃ t : Mode, three x (t,t,t) = 0 := by
  rcases x with ⟨a,b,c⟩
  revert a b c
  decide +kernel

private theorem sum_le (s : List (Fin k)) (f : Fin k → Nat) (r : Nat)
    (h : ∀ i, f i ≤ r) : (s.map f).sum ≤ s.length*r := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h i
    omega

/-- Against an arbitrary outage, choose each ordinary block independently
and choose a tag missing all three final symbols. -/
theorem respond (m : Table) (r : Nat) (h : Reply m r) (x : Word (4*k+3)) :
    ∃ p : Plan k, risk (menu m) x p ≤ k*r := by
  obtain ⟨w,u,rfl⟩ := unpack x
  obtain ⟨t,ht⟩ := tagReply u
  let a := fun i => Classical.choose (h (w i))
  let b := fun i => Classical.choose (Classical.choose_spec (h (w i)))
  let p : Plan k := ⟨a, b, none, t, by simp⟩
  have hi (i : Fin k) : four (w i) (m (index p i)) ≤ r :=
    Classical.choose_spec (Classical.choose_spec (h (w i)))
  have s := sum_le (List.finRange k) _ r hi
  rw [List.length_finRange] at s
  refine ⟨p,?_⟩
  rw [risk,menu,pack_agree,show flags p = (t,t,t) from rfl, ht,Nat.add_zero]
  exact s

private theorem budget_aux (s : List (Fin k)) (hs : s.Nodup) (f : Fin k → Nat)
    (m : Option (Fin k)) (h : ∀ i, m ≠ some i → 2 ≤ f i) :
    s.length*2 ≤ (s.map f).sum + (if ∃ i ∈ s, m = some i then 2 else 0) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hs
    have e := ih nd
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    by_cases hi : m = some i
    · simp [hi,fresh] at e ⊢
      omega
    · have u := h i hi
      split at e
      · rename_i marked
        obtain ⟨j,hj,hmark⟩ := marked
        have keep : ∃ j ∈ i::s, m = some j :=
          ⟨j,List.mem_cons.mpr (.inr hj),hmark⟩
        simp only [keep,ite_true]
        omega
      · split <;> omega

/-- A marked block may lose the two forced hits. Its tag restores both. -/
theorem zero_outage (p : Plan k) :
    k*2 ≤ risk (menu left) (pack k (fun _ => (0,0,0,0)) (0,0,0)) p := by
  let f := fun i => four (0,0,0,0) (left (index p i))
  have hi (i : Fin k) (h : p.mark ≠ some i) : 2 ≤ f i := by
    have ok (r : Role) (c : Mode) (b : Bool) (hr : r ≠ focus) :
        2 ≤ four (0,0,0,0) (left (row r c b)) := by
      cases r <;> revert c b hr <;> decide +kernel
    apply ok
    cases e : p.mark with
    | none => simp [role]
    | some j =>
      have ne : j ≠ i := fun he => h (he ▸ e)
      simp [role,ne]
  have hm := budget_aux (List.finRange k) (List.nodup_finRange k) f p.mark hi
  rw [List.length_finRange] at hm
  rw [risk,menu,pack_agree]
  apply Nat.le_trans hm
  refine Nat.add_le_add (Nat.le_refl _) ?_
  split
  · rename_i h
    obtain ⟨i,_,e⟩ := h
    have ef : flags p = (0,0,p.tag) := by simp [flags,e]
    rw [ef]
    change 2 ≤ 1 + 1 + bit 0 p.tag
    omega
  · exact Nat.zero_le _

theorem exactLeft (k : Nat) : Sharp (risk (menu (k := k) left)) (k*2) :=
  ⟨respond left 2 coreReplies.1, pack k (fun _ => (0,0,0,0)) (0,0,0), zero_outage⟩

theorem exactRight (k : Nat) : Sharp (risk (menu (k := k) right)) 0 := by
  have h := respond (k := k) right 0 coreReplies.2
  rw [Nat.mul_zero] at h
  exact ⟨h,fun _ => 0,fun _ => Nat.zero_le _⟩


/- Finiteness is part of the statement. Enumerate the flat words, take
the inverse of the left menu on its image, and remove repetitions. -/
private theorem allWords (n : Nat) : ∃ l : List (Word n), ∀ x, x ∈ l := by
  induction n with
  | zero =>
    refine ⟨[fun _ => 0],fun x => List.mem_singleton.mpr ?_⟩
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨(List.finRange 4).flatMap fun a => l.map (prepend a),fun x => ?_⟩
    refine List.mem_flatMap.mpr ⟨x 0,List.mem_finRange _,List.mem_map.mpr
      ⟨fun i => x i.succ,h _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem prune {P : Type} (l : List P) : ∃ r : List P, r.Nodup ∧ l ⊆ r := by
  classical
  induction l with
  | nil => exact ⟨[], by simp, fun _ h => h⟩
  | cons p l ih =>
    obtain ⟨s,nd,h⟩ := ih
    by_cases hp : p ∈ s
    · exact ⟨s,nd,fun _ e => (List.mem_cons.mp e).elim (fun a => a.symm ▸ hp) (fun b => h b)⟩
    · exact ⟨p::s,List.nodup_cons.mpr ⟨hp,nd⟩, fun _ e =>
        List.mem_cons.mpr ((List.mem_cons.mp e).imp_right fun m => h m)⟩

theorem roster (k : Nat) : ∃ l : List (Plan k), l.Nodup ∧ ∀ p, p ∈ l := by
  classical
  let A := menu (k := k) left
  let decode := fun x => if h : ∃ p, A p = x then Classical.choose h
    else (⟨fun _ => 0, fun _ => false, none, 0, by simp⟩ : Plan k)
  obtain ⟨all,ha⟩ := allWords (4*k+3)
  obtain ⟨l,nd,h⟩ := prune (all.map decode)
  refine ⟨l,nd,fun p => h (List.mem_map.mpr ⟨A p,ha _,?_⟩)⟩
  have ex : ∃ q, A q = A p := ⟨p,rfl⟩
  simp only [decode,ex,dite_true]
  exact (distinctBoth k).1 (Classical.choose_spec ex)

/-- Two finite, duplicate-free menus with the same labels, the same
symbol counts at each site, and the same agreement (hence distance)
matrix. Both costs require a strategy and a matching witness. -/
def Realized (n a b : Nat) : Prop :=
  ∃ (P : Type) (l : List P) (A B : P → Word n),
    l.Nodup ∧ (∀ p, p ∈ l) ∧ Function.Injective A ∧ Function.Injective B ∧
    (∀ i u, frequency l A i u = frequency l B i u) ∧
    (∀ p q, agreements (A p) (A q) = agreements (B p) (B q)) ∧
    Sharp (risk A) a ∧ Sharp (risk B) b

theorem family (k : Nat) : Realized (4*k+3) (k*2) 0 := by
  obtain ⟨l,nd,h⟩ := roster k
  exact ⟨Plan k,l,menu left,menu right,nd,h,(distinctBoth k).1,(distinctBoth k).2,
    equalCounts l nd h,same_agreements,exactLeft k,exactRight k⟩

/-- W6 has a positive answer already on eleven sites. -/
theorem breakThird : Realized 11 4 0 ∧ 11 < 3*(4-0) :=
  ⟨family 2,by decide⟩

/-- The least upper bound is one half, expressed without analysis.
Both gap directions obey the bound, and every smaller nonnegative
rational threshold is beaten at arbitrarily large positive lengths. -/
theorem half_is_supremum :
    (∀ n a b, Realized n a b → 2*(a-b) ≤ n ∧ 2*(b-a) ≤ n) ∧
    (∀ r s N : Nat, 2*r < s → ∃ n a, N ≤ n ∧ 0 < n ∧
      Realized n a 0 ∧ r*n < s*a) := by
  constructor
  · rintro n a b ⟨P,l,A,B,_,_,_,_,_,same,ha,hb⟩
    exact Third.halfGap A B same ha hb
  · intro r s N h
    let k := N+2*r+1
    refine ⟨4*k+3,k*2,by unfold k; omega,by omega,family k,?_⟩
    have lower := Nat.mul_le_mul_right (k*2) (show 2*r+1 ≤ s from h)
    have e : (2*r+1)*(k*2) = r*(4*k)+2*k := by grind
    rw [Nat.mul_add r]
    have : 3*r < 2*k := by unfold k; omega
    omega

end Warning.Half
