/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Tactic
open Sat
namespace Erdos539CNF
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def L (i j l : ℕ) := i*30+j*5+l
def R (c l k : ℕ) := 180+c*20+l*4+k
def T (c i j k : ℕ) := 260+c*144+i*24+j*4+k
abbrev p := Literal.pos
abbrev m := Literal.neg
def N : List (Fin 6) := List.finRange 6
def Q : List (Fin 5) := List.finRange 5
def C : List (Fin 4) := List.finRange 4

def labels : Fmla := N.flatMap fun (i : Fin 6) => N.flatMap fun (j : Fin 6) =>
  [Q.map fun (a : Fin 5) => p (L i j a)] ++
    Q.flatMap (fun (a : Fin 5) => (Q.filter fun (b : Fin 5) => a < b).map fun (b : Fin 5) => [m (L i j a),m (L i j b)])

def orders : Fmla := N.flatMap fun (i : Fin 6) => N.flatMap fun (j : Fin 6) =>
  if j < i then Q.flatMap (fun (a : Fin 5) => (Q.filter fun (b : Fin 5) => a ≤ b).map fun (b : Fin 5) =>
    [m (L i j a),m (L j i b)]) else []

def rankRules (c : Fin 4) : Fmla := Q.flatMap fun (l : Fin 5) => C.flatMap fun (k : Fin 4) =>
  (if l=0 then [[m (R c l k)]] else []) ++
  (if 0 < k then [[m (R c l k),p (R c l (k.val-1))]] else [])

def connections (c : Fin 4) : Fmla := N.flatMap fun (i : Fin 6) => N.flatMap fun (j : Fin 6) =>
  C.flatMap (fun (k : Fin 4) => Q.flatMap fun (l : Fin 5) =>
     [[m (L i j l),m (T c i j k),p (R c l k)],
      [m (L i j l),p (T c i j k),m (R c l k)]]) ++
    [[m (T c i j 0),m (T c j i 0)]]

def nest (c : Fin 4) (i j k : Fin 6) : Fmla :=
  C.flatMap fun (l : Fin 4) =>
    if l.val < 3 then
      [[m (T c i j 0),m (T c j k 0),m (T c i j l),p (T c i k (l.val+1))],
       [m (T c i j 0),m (T c j k 0),m (T c j k l),p (T c i k (l.val+1))]]
    else
      [[m (T c i j 0),m (T c j k 0),m (T c i j l)],
       [m (T c i j 0),m (T c j k 0),m (T c j k l)]]

def ties (c : Fin 4) (i j k : Fin 6) : Fmla := C.flatMap fun (l : Fin 4) =>
  [[p (T c i j 0),p (T c j i 0),m (T c i k l),p (T c j k l)],
   [p (T c i j 0),p (T c j i 0),m (T c k i l),p (T c k j l)]]

def triples (c : Fin 4) : Fmla := N.flatMap fun (i : Fin 6) => N.flatMap fun (j : Fin 6) => N.flatMap fun (k : Fin 6) =>
  ([[p (T c i j 0),p (T c j k 0),m (T c i k 0)]] : Fmla) ++ nest c i j k ++ ties c i j k

def formula : Fmla := labels ++ orders ++ C.flatMap fun (c : Fin 4) =>
  rankRules c ++ connections c ++ triples c ++ ([[p (R c (c.val+1) 0)]] : Fmla)

structure Model where
  lab : Fin 6 → Fin 6 → Fin 5
  rank : Fin 4 → Fin 5 → Fin 5
  dist : Fin 4 → Fin 6 → Fin 6 → Fin 5
  ordered : ∀ (i j : Fin 6), j < i → lab j i < lab i j
  zeroRank : ∀ c, rank c 0 = 0
  link : ∀ c i j, dist c i j = rank c (lab i j)
  opposite : ∀ c i j, dist c i j = 0 ∨ dist c j i = 0
  transit : ∀ c i j k, dist c i j = 0 → dist c j k = 0 → dist c i k = 0
  nested : ∀ c i j k, 0 < dist c i j → 0 < dist c j k →
    dist c i j < dist c i k ∧ dist c j k < dist c i k
  tied : ∀ c i j k, dist c i j = 0 → dist c j i = 0 →
    dist c i k = dist c j k ∧ dist c k i = dist c k j
  witness : ∀ c, 0 < rank c c.succ

def valuation (s : Model) : Valuation := fun n =>
  (∃ i j l : Fin 6, ∃ a : Fin 5, n=L i j a ∧ s.lab i j=a ∧ l=0) ∨
  (∃ c : Fin 4, ∃ l : Fin 5, ∃ k : Fin 4, n=R c l k ∧ k.val < (s.rank c l).val) ∨
  (∃ c : Fin 4, ∃ i j : Fin 6, ∃ k : Fin 4, n=T c i j k ∧ k.val < (s.dist c i j).val)

lemma L_val (s : Model) (i j : Fin 6) (a : Fin 5) :
    valuation s (L i j a) ↔ s.lab i j=a := by
  constructor
  · rintro (⟨i',j',_,a',h,h',_⟩|⟨c,l,k,h,_⟩|⟨c,i',j',k,h,_⟩)
    · have hi : i=i' := Fin.ext (by unfold L at h; omega)
      have hj : j=j' := Fin.ext (by unfold L at h; omega)
      have ha : a=a' := Fin.ext (by unfold L at h; omega)
      simpa [hi,hj,ha] using h'
    · unfold L R at h; omega
    · unfold L T at h; omega
  · intro h
    exact Or.inl ⟨i,j,0,a,rfl,h,rfl⟩

lemma R_val (s : Model) (c : Fin 4) (a : Fin 5) (k : Fin 4) :
    valuation s (R c a k) ↔ k.val < (s.rank c a).val := by
  constructor
  · rintro (⟨i,j,_,l,h,_,_⟩|⟨c',a',k',h,h'⟩|⟨c',i,j,k',h,_⟩)
    · unfold R L at h; omega
    · have hc : c=c' := Fin.ext (by unfold R at h; omega)
      have ha : a=a' := Fin.ext (by unfold R at h; omega)
      have hk : k=k' := Fin.ext (by unfold R at h; omega)
      simpa [hc,ha,hk] using h'
    · unfold R T at h; omega
  · intro h
    exact Or.inr (Or.inl ⟨c,a,k,rfl,h⟩)

lemma T_val (s : Model) (c : Fin 4) (i j : Fin 6) (k : Fin 4) :
    valuation s (T c i j k) ↔ k.val < (s.dist c i j).val := by
  constructor
  · rintro (⟨i',j',_,l,h,_,_⟩|⟨c',a,k',h,_⟩|⟨c',i',j',k',h,h'⟩)
    · unfold T L at h; omega
    · unfold T R at h; omega
    · have hc : c=c' := Fin.ext (by unfold T at h; omega)
      have hi : i=i' := Fin.ext (by unfold T at h; omega)
      have hj : j=j' := Fin.ext (by unfold T at h; omega)
      have hk : k=k' := Fin.ext (by unfold T at h; omega)
      simpa [hc,hi,hj,hk] using h'
  · intro h
    exact Or.inr (Or.inr ⟨c,i,j,k,rfl,h⟩)

lemma T_zero (s : Model) (c : Fin 4) (i j : Fin 6) :
    valuation s (T c i j 0) ↔ 0 < (s.dist c i j).val := T_val s c i j 0

lemma R_zero (s : Model) (c : Fin 4) (a : Fin 5) :
    valuation s (R c a 0) ↔ 0 < (s.rank c a).val := R_val s c a 0

lemma sat_flatMap {α : Type*} (v : Valuation) (xs : List α) (f : α → Fmla)
    (h : ∀ a ∈ xs, v.satisfies_fmla (f a)) :
    v.satisfies_fmla (xs.flatMap f) := by
  constructor
  intro cl hc
  obtain ⟨a, ha, hcl⟩ := List.mem_flatMap.mp hc
  exact (h a ha).prop cl hcl

lemma sat_map {α : Type*} (v : Valuation) (xs : List α) (f : α → Clause)
    (h : ∀ a ∈ xs, v.satisfies (f a)) : v.satisfies_fmla (xs.map f) := by
  constructor
  intro cl hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact h a ha

lemma sat_append (v : Valuation) (a b : Fmla)
    (ha : v.satisfies_fmla a) (hb : v.satisfies_fmla b) : v.satisfies_fmla (a++b) := by
  constructor
  intro cl hc
  rcases List.mem_append.mp hc with h|h
  · exact ha.prop _ h
  · exact hb.prop _ h

lemma sat_one (v : Valuation) (a : Clause) (h : v.satisfies a) :
    v.satisfies_fmla [a] := by
  constructor
  intro cl hc
  have he : cl=a := List.mem_singleton.mp hc
  rwa [he]

lemma sat_two (v : Valuation) (a b : Clause) (ha : v.satisfies a) (hb : v.satisfies b) :
    v.satisfies_fmla [a,b] := by
  exact sat_append v [a] [b] (sat_one v a ha) (sat_one v b hb)

lemma sat_nil (v : Valuation) : v.satisfies_fmla [] := ⟨by simp⟩

lemma sat_of_mem (v : Valuation) (l : Literal) (cl : List Literal)
    (h : l ∈ cl) (hn : ¬ v.neg l) : v.satisfies cl := by
  induction cl with
  | nil => simp at h
  | cons a as ih =>
    simp only [Valuation.satisfies]
    intro hna
    rcases List.mem_cons.mp h with rfl|h
    · exact (hn hna).elim
    · exact ih h

lemma all_pos_clause (s : Model) (i j : Fin 6) :
    (valuation s).satisfies (Q.map fun a => p (L i j a)) := by
  refine sat_of_mem _ (p (L i j (s.lab i j))) _ ?_ ?_
  · exact List.mem_map.mpr ⟨s.lab i j,by simp [Q],rfl⟩
  · exact fun hn => hn ((L_val s i j (s.lab i j)).mpr rfl)

lemma satisfies_labels (s : Model) : (valuation s).satisfies_fmla labels := by
  unfold labels
  apply sat_flatMap
  intro i _
  apply sat_flatMap
  intro j _
  apply sat_append
  · exact sat_one _ _ (all_pos_clause s i j)
  · apply sat_flatMap
    intro a _
    apply sat_map
    intro b hb
    have hab : a < b := of_decide_eq_true (List.mem_filter.mp hb).2
    simp only [Valuation.satisfies,Valuation.neg,L_val]
    intro h1 h2
    exact (ne_of_lt hab) (h1.symm.trans h2)

lemma satisfies_orders (s : Model) : (valuation s).satisfies_fmla orders := by
  unfold orders
  apply sat_flatMap
  intro i _
  apply sat_flatMap
  intro j _
  split
  · rename_i hji
    apply sat_flatMap
    intro a _
    apply sat_map
    intro b hb
    have hab : a ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
    simp only [Valuation.satisfies,Valuation.neg,L_val]
    intro hi hj
    have hh := s.ordered i j hji
    rw [hi,hj] at hh
    omega
  · exact sat_nil _

lemma satisfies_rank (s : Model) (c : Fin 4) : (valuation s).satisfies_fmla (rankRules c) := by
  unfold rankRules
  apply sat_flatMap
  intro a _
  apply sat_flatMap
  intro k _
  apply sat_append
  · split
    · rename_i ha
      apply sat_one
      simp only [Valuation.satisfies,Valuation.neg,R_val,ha,s.zeroRank]
      omega
    · exact sat_nil _
  · split
    · rename_i hk
      apply sat_one
      let k' : Fin 4 := ⟨k.val-1,by omega⟩
      change (valuation s).satisfies [m (R c a k), p (R c a k')]
      simp only [Valuation.satisfies,Valuation.neg,R_val]
      intro h1 h2
      dsimp [k'] at h2
      omega
    · exact sat_nil _

lemma satisfies_connections (s : Model) (c : Fin 4) :
    (valuation s).satisfies_fmla (connections c) := by
  unfold connections
  apply sat_flatMap
  intro i _
  apply sat_flatMap
  intro j _
  apply sat_append
  · apply sat_flatMap
    intro k _
    apply sat_flatMap
    intro a _
    apply sat_two
    · simp only [Valuation.satisfies,Valuation.neg,L_val,R_val,T_val]
      intro hl ht hr
      have hh := s.link c i j
      rw [hl] at hh
      omega
    · simp only [Valuation.satisfies,Valuation.neg,L_val,R_val,T_val]
      intro hl ht hr
      have hh := s.link c i j
      rw [hl] at hh
      omega
  · apply sat_one
    simp only [Valuation.satisfies,Valuation.neg,T_zero]
    intro h1 h2
    rcases s.opposite c i j with hh|hh <;> omega

lemma satisfies_nest (s : Model) (c : Fin 4) (i j k : Fin 6) :
    (valuation s).satisfies_fmla (nest c i j k) := by
  unfold nest
  apply sat_flatMap
  intro l _
  split
  · rename_i hl
    let l' : Fin 4 := ⟨l.val+1,by omega⟩
    apply sat_two
    · change (valuation s).satisfies [m (T c i j 0),m (T c j k 0),m (T c i j l),p (T c i k l')]
      simp only [Valuation.satisfies,Valuation.neg,T_val,T_zero]
      intro h1 h2 h3 h4
      have h := (s.nested c i j k (by omega) (by omega)).1
      change ¬ (l.val+1 < (s.dist c i k).val) at h4
      omega
    · change (valuation s).satisfies [m (T c i j 0),m (T c j k 0),m (T c j k l),p (T c i k l')]
      simp only [Valuation.satisfies,Valuation.neg,T_val,T_zero]
      intro h1 h2 h3 h4
      have h := (s.nested c i j k (by omega) (by omega)).2
      change ¬ (l.val+1 < (s.dist c i k).val) at h4
      omega
  · rename_i hl
    apply sat_two <;> simp only [Valuation.satisfies,Valuation.neg,T_val,T_zero] <;> intro h1 h2 h3
    · have h := (s.nested c i j k (by omega) (by omega)).1
      omega
    · have h := (s.nested c i j k (by omega) (by omega)).2
      omega

lemma satisfies_ties (s : Model) (c : Fin 4) (i j k : Fin 6) :
    (valuation s).satisfies_fmla (ties c i j k) := by
  unfold ties
  apply sat_flatMap
  intro l _
  apply sat_two <;> simp only [Valuation.satisfies,Valuation.neg,T_val,T_zero] <;> intro h1 h2 h3 h4
  · have hh := (s.tied c i j k (by omega) (by omega)).1
    omega
  · have hh := (s.tied c i j k (by omega) (by omega)).2
    omega

lemma satisfies_triples (s : Model) (c : Fin 4) :
    (valuation s).satisfies_fmla (triples c) := by
  unfold triples
  apply sat_flatMap
  intro i _
  apply sat_flatMap
  intro j _
  apply sat_flatMap
  intro k _
  apply sat_append
  · apply sat_append
    · apply sat_one
      simp only [Valuation.satisfies,Valuation.neg,T_zero]
      intro h1 h2 h3
      have hh := s.transit c i j k (by omega) (by omega)
      omega
    · exact satisfies_nest s c i j k
  · exact satisfies_ties s c i j k

theorem satisfies (s : Model) : (valuation s).satisfies_fmla formula := by
  unfold formula
  apply sat_append
  · apply sat_append
    · exact satisfies_labels s
    · exact satisfies_orders s
  · apply sat_flatMap
    intro c _
    apply sat_append
    · apply sat_append
      · apply sat_append
        · exact satisfies_rank s c
        · exact satisfies_connections s c
      · exact satisfies_triples s c
    · apply sat_one
      change (valuation s).satisfies [p (R c c.succ (0 : Fin 4))]
      simp only [Valuation.satisfies,Valuation.neg,R_val]
      intro hn
      have h := s.witness c
      omega

#print axioms satisfies
end Erdos539CNF
