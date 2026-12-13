/- Binary incidence vectors. Packing counts occupied entries in each column. -/
namespace Kleitman
abbrev Row := List Bool
abbrev Family := List Row

def Packing : Nat → Family → Prop
  | 0, _ => True
  | n+1, f => (f.filter (fun a => a.headD false)).length ≤ 1 ∧
    Packing n (f.map List.tail)

def Avoid (n s : Nat) (f : Family) : Prop :=
  ∀ g : Family, g ⊆ f → g.Nodup → g.length = s → ¬Packing n g

def build : List Nat → Nat → Family
  | [], k => if k = 0 then [[]] else []
  | w::ws, k => (build ws k).map (false :: ·) ++ (build ws (k-w)).map (true :: ·)

theorem valid (ws : List Nat) (k : Nat) :
    (build ws k).Nodup ∧ ∀ a ∈ build ws k, a.length = ws.length := by
  induction ws generalizing k with
  | nil => simp [build]; split <;> simp
  | cons w ws ih =>
    have h := ih k
    have g := ih (k-w)
    constructor
    · rw [build, List.nodup_append]
      simp only [List.Nodup, List.pairwise_map]
      refine ⟨h.1.imp (by simp), g.1.imp (by simp), ?_⟩
      simp
    · simp only [build, List.mem_append, List.mem_map]
      rintro a (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)
      · simp [h.2 b hb]
      · simp [g.2 b hb]

def wt : List Nat → Row → Nat
  | [], _ => 0
  | w::ws, a => (if a.headD false then w else 0) + wt ws a.tail

theorem heavy (ws : List Nat) (k : Nat) (a : Row) (ha : a ∈ build ws k) :
    k ≤ wt ws a := by
  induction ws generalizing k a with
  | nil => simp [build] at ha; simp [ha.1]
  | cons w ws ih =>
    simp only [build, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
    · simpa [wt] using ih k b hb
    · have := ih (k-w) b hb
      simp [wt]; omega

theorem splitWt (g : Family) (w : Nat) (ws : List Nat) :
    (g.map (wt (w::ws))).sum = (g.filter (fun a => a.headD false)).length * w +
      ((g.map List.tail).map (wt ws)).sum := by
  induction g with
  | nil => simp
  | cons a g ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases h : a.headD false <;>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, wt,
        Bool.false_eq_true, ite_true, ite_false, List.length_cons, Nat.succ_mul] <;> omega

theorem capacity (ws : List Nat) (g : Family) (h : Packing ws.length g) :
    (g.map (wt ws)).sum ≤ ws.sum := by
  induction ws generalizing g with
  | nil => clear h; induction g <;> simp_all [wt]
  | cons w ws ih =>
    rw [splitWt, List.sum_cons]
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_right w h.1) (ih _ h.2)

theorem avoid_build (ws : List Nat) (k s : Nat) (h : ws.sum < s*k) :
    Avoid ws.length s (build ws k) := by
  intro g sub nd len pack
  have lb : g.length*k ≤ (g.map (wt ws)).sum := by
    clear len pack h nd
    induction g with
    | nil => simp
    | cons a g ih =>
      have ha := heavy ws k a (sub (by simp))
      have hg := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
      rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
      rw [Nat.add_comm (wt ws a)]
      exact Nat.add_le_add hg ha
  exact Nat.not_le_of_lt h (len ▸ (Nat.le_trans lb (capacity ws g pack)) : s*k ≤ ws.sum)

def C (n k : Nat) := (build (List.replicate n 1) k).length

theorem counts (n : Nat) :
    C n 0 = 2^n ∧ C n 1 + 1 = 2^n ∧ C n 2 + 1 + n = 2^n ∧
    6*C n 3 + 6 + 3*n + 3*n*n = 6*2^n ∧
    6*C n 4 + 6 + 5*n + n*n*n = 6*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have step (k : Nat) : C (n+1) k = C n k + C n (k-1) := by
      simp [C, List.replicate_succ, build]
    simp only [step, Nat.pow_succ]
    grind

def ground (m k : Nat) := List.replicate k 2 ++ List.replicate m 1

theorem volume (m k : Nat) :
    6*(build (ground m k) 4).length + 6 + 5*m + m*m*m + 6*k*(1+m) = 6*2^(m+k) := by
  have h := counts m
  have aux (i : Nat) :
      (build (ground m i) 0).length = 2^(m+i) ∧
      (build (ground m i) 2).length + 1 + m = 2^(m+i) ∧
      6*(build (ground m i) 4).length + 6 + 5*m + m*m*m + 6*i*(1+m) = 6*2^(m+i) := by
    induction i with
    | zero => simpa [ground,C] using And.intro h.1 (And.intro h.2.2.1 h.2.2.2.2)
    | succ i ih =>
      have step (j : Nat) : (build (ground m (i+1)) j).length =
          (build (ground m i) j).length + (build (ground m i) (j-2)).length := by
        simp [ground, List.replicate_succ, build]
      simp only [step, ← Nat.add_assoc, Nat.pow_succ]
      grind
  exact (aux k).2.2

def Achievable (n s v : Nat) : Prop :=
  ∃ f : Family, f.Nodup ∧ (∀ a ∈ f, a.length = n) ∧ Avoid n s f ∧ f.length = v

theorem sumRep (n w : Nat) : (List.replicate n w).sum = n*w := by
  induction n <;> simp_all [List.replicate_succ, Nat.succ_mul, Nat.add_comm]

theorem realize (ws : List Nat) (k n s : Nat) (len : ws.length = n)
    (budget : ws.sum < s*k) : Achievable n s (build ws k).length := by
  subst n
  exact ⟨_, (valid ws k).1, (valid ws k).2, avoid_build ws k s budget, rfl⟩

theorem all_lines (s l : Nat) (lo : 2 ≤ l) (hi : l < s) :
    let n := 4*s-l
    let m := n-(l-1)
    ∃ v, Achievable n s v ∧ 6*v + 6 + 5*m + m*m*m + 6*(l-1)*(1+m) = 6*2^n := by
  intro n m
  have he : m + (l-1) = n := by omega
  refine ⟨_, realize (ground m (l-1)) 4 n s ?_ ?_, ?_⟩
  · simp [ground]; omega
  · simp [ground]; omega
  · simpa only [he] using volume m (l-1)

theorem core (n : Nat) (s : Nat) (h : n < s*3) :
    Achievable (n+2) s (4*C n 3) := by
  let ws := 0 :: 0 :: List.replicate n 1
  have b : (build ws 3).length = 4*C n 3 := by
    simp only [ws, build, Nat.sub_zero, List.length_append, List.length_map, C]
    omega
  rw [← b]
  exact realize ws 3 (n+2) s (by simp [ws]) (by simpa [ws] using h)

theorem core19 : Achievable 19 6 523672 := by
  have a := core 17 6 (by decide)
  have c := (counts 17).2.2.2.1
  have calc19 (x : Nat) (hx : 6*x+6+3*17+3*17*17 = 6*2^17) : 4*x = 523672 := by omega
  have d := calc19 _ c
  rw [d] at a
  exact a

#print axioms all_lines
#print axioms core19
end Kleitman
