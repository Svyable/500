import Rotate
namespace SpiderFive

-- An injection of the hub and 5k row entries into [0,5k] fills the interval.
theorem cover {k r : Nat} {f : Rows} (hr : r ≤ 5*k)
    (hv : ∀ i, i < k → ∀ d, atD (f i) d ≤ 5*k ∧ atD (f i) d ≠ r)
    (u : Unique k f) (x : Nat) (hx : x ≤ 5*k) :
    x = r ∨ ∃ i, i < k ∧ ∃ d, atD (f i) d = x := by
  let g (a : Nat) := atD (f (a/5)) ⟨a%5, by omega⟩
  let l := (List.range (5*k)).map g
  have nd : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro a b ha hb ne eq
    simp only [List.mem_range] at ha hb
    obtain ⟨i,j⟩ := u (a/5) (b/5) (by omega) (by omega) ⟨a%5, by omega⟩ ⟨b%5, by omega⟩ eq
    have := congrArg Fin.val j
    dsimp at this
    exact ne (by omega)
  have row (y) (hy : y ∈ l) : ∃ i, i < k ∧ ∃ d, atD (f i) d = y := by
    obtain ⟨a,h,e⟩ := List.mem_map.mp hy
    exact ⟨a/5, by have := List.mem_range.mp h; omega, ⟨a%5, by omega⟩, e⟩
  have valid (y) (hy : y ∈ l) : y ≤ 5*k ∧ y ≠ r := by
    obtain ⟨i,hi,d,rfl⟩ := row y hy
    exact hv i hi d
  by_cases eq : x = r
  · exact .inl eq
  right
  by_cases mem : x ∈ l
  · exact row x mem
  have extra : (x :: r :: l).Nodup :=
    List.nodup_cons.mpr ⟨by simp [eq, mem], List.nodup_cons.mpr ⟨fun h => (valid r h).2 rfl, nd⟩⟩
  have sub : x :: r :: l ⊆ List.range (5*k+1) := by
    intro y hy
    simp only [List.mem_cons] at hy
    apply List.mem_range.mpr
    rcases hy with rfl|rfl|h
    · omega
    · omega
    · exact Nat.lt_succ_of_le (valid y h).1
  have := extra.length_le_of_subset sub
  simp [l] at this
  omega

abbrev Vertex (k : Nat) := Option (Fin k × Fin 5)
def label {k} (r : Nat) (f : Rows) : Vertex k → Nat
  | none => r
  | some (i,d) => atD (f i.val) d

def flip (t i : Nat) := if i = t then 0 else if i = 0 then t else i

theorem move {k r : Nat} {f : Rows} (h : Graceful k r f) (t : Fin k) :
    Graceful k r (fun i => f (flip t.val i)) := by
  have b (i) (hi : i < k) : flip t.val i < k := by
    unfold flip
    repeat' split
    all_goals omega
  have inj (i j) (e : flip t.val i = flip t.val j) : i = j := by
    unfold flip at e
    repeat' split at e
    all_goals omega
  refine ⟨h.hub, fun i hi => h.vertex _ (b i hi), fun i hi => h.weight _ (b i hi), ?_, ?_⟩
  · intro i j hi hj d e eq
    obtain ⟨a,c⟩ := h.labels _ _ (b i hi) (b j hj) d e eq
    exact ⟨inj i j a,c⟩
  · intro i j hi hj d e eq
    obtain ⟨a,c⟩ := h.weights _ _ (b i hi) (b j hj) d e eq
    exact ⟨inj i j a,c⟩

def Hit (k : Nat) (d : Fin 5) := ∃ r f, Graceful k r f ∧ atD (f 0) d = 0

theorem both {k r : Nat} {f : Rows} {d e : Fin 5} (h : Graceful k r f)
    (a : atD (f 0) d = 0) (b : atD (f 0) e = 5*k) : Hit k d ∧ Hit k e := by
  refine ⟨⟨r,f,h,a⟩, 5*k-r, _, transport h (5*k - ·) (by intros; omega)
    (by intros; omega) rfl (by intros; unfold gap; omega), ?_⟩
  simp [b]

theorem allDepths (k : Nat) (hk : 0 < k) : ∀ d, Hit k d := by
  have first : Hit k 0 := by
    refine ⟨5*k-0, _, transport (start k) (5*k - ·) (by intros; omega)
      (by intros; omega) rfl (by intros; unfold gap; omega), ?_⟩
    rw [coord]; change 5*k - (5*k - 5*0) = 0; omega
  have mid : Hit k 1 ∧ Hit k 2 := by
    match k with
    | 0 => omega
    | 1 => exact both one rfl rfl
    | n+2 =>
      rw [Nat.add_comm n 2]
      apply both (middle n) rfl
      change 5*n+10 = 5*(2+n)
      omega
  have tail : Hit k 3 ∧ Hit k 4 := by
    match k with
    | 0 => omega
    | n+1 =>
      rw [Nat.add_comm n 1]
      apply both (lastPair n) rfl
      change 5*n+5 = 5*(1+n)
      omega
  exact five first mid.1 mid.2 tail.1 tail.2

theorem zeroRotatable (k : Nat) (hk : 0 < k) (v : Vertex k) :
    ∃ r f, Graceful k r f ∧ label r f v = 0 ∧
      (∀ x, x ≤ 5*k → ∃ u : Vertex k, label r f u = x) ∧
      (∀ x, 0 < x → x ≤ 5*k → ∃ i, i < k ∧ ∃ d, atD (edges r (f i)) d = x) := by
  have hit : ∃ r f, Graceful k r f ∧ label r f v = 0 := by
    match v with
    | none => exact ⟨0,_,start k,rfl⟩
    | some (i,d) =>
      obtain ⟨r,f,h,a⟩ := allDepths k hk d
      exact ⟨r,_,move h i,by simp [label, flip, a]⟩
  obtain ⟨r,f,h,a⟩ := hit
  refine ⟨r,f,h,a,?_,?_⟩
  · intro x hx
    rcases cover h.hub h.vertex h.labels x hx with eq|⟨i,hi,d,e⟩
    · exact ⟨none,eq.symm⟩
    · exact ⟨some (⟨i,hi⟩,d),e⟩
  · intro x pos hx
    apply Or.resolve_left (cover (r := 0) (by omega) _ h.weights x hx) (by omega)
    intro i hi d
    have := h.weight i hi d
    exact ⟨this.2, Nat.ne_of_gt this.1⟩

#print axioms zeroRotatable
