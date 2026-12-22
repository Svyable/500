module
public import Init
@[expose] public section

namespace Eight

/-- Two sides with n labels each. -/
abbrev V (n : Nat) := Bool × Fin n

/-- Cubic bipartite graph with the three neighbors numbered locally.
After arrival from u, the two exits at v other than u are also numbered. -/
structure Graph (n : Nat) where
  E : V n → V n → Prop
  symm : ∀ {u v}, E u v → E v u
  side : ∀ {u v}, E u v → v.1 = !u.1
  start : V n → Fin 3 → V n
  adj : ∀ x i, E x (start x i)
  inj : ∀ x i j, start x i = start x j → i = j
  turn : V n → V n → Fin 2 → V n
  exit : ∀ {u v}, E u v → ∀ i, E v (turn u v i) ∧ u ≠ turn u v i
  distinct : ∀ {u v}, E u v → ∀ i j, turn u v i = turn u v j → i = j
  cover : ∀ {u v w}, E u v → E v w → u ≠ w → ∃ i, turn u v i = w

variable {n : Nat} (G : Graph n)

/-- A nonbacktracking walk, ignoring values beyond its length. -/
structure Walk (p : Nat → V n) (k : Nat) : Prop where
  edge : ∀ i, i < k → G.E (p i) (p (i+1))
  skip : ∀ i, i+1 < k → p i ≠ p (i+2)

/-- Short-path characterization of girth at least ten in a bipartite graph.
Two nonbacktracking walks between the same vertices of combined length
at most eight must coincide. The empty walk is allowed. -/
def GirthTen : Prop :=
  ∀ {p q i j}, Walk G p i → Walk G q j → p 0 = q 0 → p i = q j →
    i + j ≤ 8 → i = j ∧ ∀ t, t ≤ i → p t = q t

/-- A simple cycle of k edges (used only for k ≥ 4), starting at an arbitrary vertex. -/
def Cycle (k : Nat) : Prop :=
  ∃ p : Nat → V n, p 0 = p k ∧ (∀ i, i < k → G.E (p i) (p (i+1))) ∧
    ∀ i j, i < j → j < k → p i ≠ p j

variable {G} {p q : Nat → V n}

theorem Walk.cut {k} (h : Walk G p k) (i : Nat) (hi : i ≤ k) : Walk G p i :=
  ⟨fun j hj => h.edge j (by omega), fun j hj => h.skip j (by omega)⟩

def rev (p : Nat → V n) (i : Nat) := p (8-i)

theorem Walk.reverse (h : Walk G p 8) : Walk G (rev p) 8 := by
  constructor
  · intro i hi
    unfold rev
    rw [show 8-i = 8-(i+1)+1 by omega]
    exact G.symm (h.edge _ (by omega))
  · intro i hi
    unfold rev
    rw [show 8-i = 8-(i+2)+2 by omega]
    exact Ne.symm (h.skip _ (by omega))

theorem simple (g : GirthTen G) (h : Walk G p 8) (i j : Nat)
    (lt : i < j) (le : j ≤ 8) : p i ≠ p j := by
  intro e
  let r := fun t => p (i+t)
  have w : Walk G r (j-i) := by
    constructor
    · intro t ht
      unfold r
      rw [← Nat.add_assoc]
      exact h.edge _ (by omega)
    · intro t ht
      unfold r
      rw [← Nat.add_assoc]
      exact h.skip _ (by omega)
  have a := (g w (w.cut 0 (by omega)) rfl (by unfold r; rw [show i+(j-i)=j by omega]; exact e.symm)
    (by omega)).1
  omega

theorem meet (g : GirthTen G) (a : Walk G p 8) (b : Walk G q 8)
    (s : p 0 = q 0) (e : p 8 = q 8) (l : p 1 ≠ q 1) (r : p 7 ≠ q 7)
    (i j : Nat) (hi : 0 < i) (hj : 0 < j) (ui : i < 8) (uj : j < 8) : p i ≠ q j := by
  intro eq
  by_cases h : i+j ≤ 8
  · exact l ((g (a.cut i (by omega)) (b.cut j (by omega)) s eq h).2 1 hi)
  · have f : rev p (8-i) = rev q (8-j) := by
      unfold rev
      rwa [show 8-(8-i)=i by omega, show 8-(8-j)=j by omega]
    exact r ((g (a.reverse.cut (8-i) (by omega)) (b.reverse.cut (8-j) (by omega))
      e f (by omega)).2 1 (by omega))

theorem fork (g : GirthTen G) (c : ¬ Cycle G 16) (a : Walk G p 8) (b : Walk G q 8)
    (s : p 0 = q 0) (e : p 8 = q 8) (l : p 1 ≠ q 1) : p 7 = q 7 := by
  apply Classical.byContradiction
  intro r
  apply c
  let f := fun i => if i ≤ 8 then p i else q (16-i)
  have left (i) (h : i ≤ 8) : f i = p i := ite_eq_left h
  have right (i) (h : 8 ≤ i) : f i = q (16-i) := by
    by_cases hi : i ≤ 8
    · have : i = 8 := by omega
      subst i
      exact e
    exact ite_eq_right hi
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [left 0 (by decide), right 16 (by decide)]
    exact s
  · intro i hi
    by_cases u : i < 8
    · rw [left i (by omega), left (i+1) (by omega)]
      exact a.edge i u
    rw [right i (by omega), right (i+1) (by omega), show 16-i=16-(i+1)+1 by omega]
    exact G.symm (b.edge _ (by omega))
  · intro i j h k
    by_cases u : j ≤ 8
    · rw [left i (by omega), left j u]
      exact simple g a _ _ h u
    by_cases v : 8 ≤ i
    · rw [right i v, right j (by omega)]
      exact Ne.symm (simple g b _ _ (by omega) (by omega))
    rw [left i (by omega), right j (by omega)]
    by_cases z : i = 0
    · rw [z, s]
      exact simple g b _ _ (by omega) (by omega)
    exact meet g a b s e l r _ _ (by omega) (by omega) (by omega) (by omega)

def digit (w : Fin 384) (i : Nat) : Fin 2 := ⟨w.val / 2^i % 2, by omega⟩

def route (G : Graph n) (x : V n) (w : Fin 384) : Nat → V n
  | 0 => x
  | 1 => G.start x ⟨w.val / 128, by omega⟩
  | i+2 => G.turn (route G x w i) (route G x w (i+1)) (digit w i)

theorem valid (x : V n) (w : Fin 384) : Walk G (route G x w) 8 := by
  have a (i : Nat) : G.E (route G x w i) (route G x w (i+1)) := by
    induction i with
    | zero => exact G.adj _ _
    | succ i ih => exact (G.exit ih (digit w i)).1
  exact ⟨fun i _ => a i, fun i _ => (G.exit (a i) (digit w i)).2⟩

theorem uniqueCode {x : V n} {u v : Fin 384}
    (h : ∀ i, i ≤ 8 → route G x u i = route G x v i) : u = v := by
  have lead := congrArg Fin.val (G.inj x ⟨u.val/128, by omega⟩ ⟨v.val/128, by omega⟩ (h 1 (by decide)))
  have d (i : Nat) (hi : i < 7) : u.val / 2^i % 2 = v.val / 2^i % 2 := by
    have e := h (i+2) (by omega)
    rw [route, route, h i (by omega), h (i+1) (by omega)] at e
    exact congrArg Fin.val (G.distinct ((valid (G:=G) x v).edge i (by omega)) _ _ e)
  have down (k : Nat) (h : k ≤ 7) (eq : u.val / 2^k = v.val / 2^k) : u.val = v.val := by
    induction k with
    | zero => simpa using eq
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at eq
      apply ih (by omega)
      have := d k h
      omega
  exact Fin.ext (down 7 (by decide) lead)

noncomputable def bit (G : Graph n) (p : Nat → V n) (i : Nat) : Fin 2 :=
  if G.turn (p i) (p (i+1)) 0 = p (i+2) then 0 else 1

theorem readBit (a : Walk G p 8) (i : Nat) (h : i < 7) :
    G.turn (p i) (p (i+1)) (bit G p i) = p (i+2) := by
  obtain ⟨d, hd⟩ := G.cover (a.edge i (by omega)) (a.edge (i+1) (by omega)) (a.skip i (by omega))
  unfold bit
  split
  · assumption
  · have : d = 1 := by
      have : d ≠ 0 := by intro e; subst d; contradiction
      omega
    rwa [← this]

noncomputable def tag (G : Graph n) (p : Nat → V n) : Nat :=
  (bit G p 0).val + 2*(bit G p 1).val + 4*(bit G p 2).val

theorem recover (g : GirthTen G) (a : Walk G p 8) (b : Walk G q 8)
    (s : p 0 = q 0) (e : p 8 = q 8) (l : p 1 = q 1) (t : tag G p = tag G q) :
    ∀ i, i ≤ 8 → p i = q i := by
  unfold tag at t
  have step (i : Nat) (hi : i < 7) (h : bit G p i = bit G q i)
      (u : p i = q i) (v : p (i+1) = q (i+1)) : p (i+2) = q (i+2) := by
    rw [← readBit a i hi, ← readBit b i hi, h, u, v]
  have f := step 0 (by decide) (by omega) s l
  have j := step 1 (by decide) (by omega) l f
  have k := step 2 (by decide) (by omega) f j
  intro i hi
  by_cases z : i ≤ 4
  · exact (g (a.cut 4 (by decide)) (b.cut 4 (by decide)) s k (by decide)).2 i z
  have r := (g (a.reverse.cut 4 (by decide)) (b.reverse.cut 4 (by decide)) e k
    (by decide)).2 (8-i) (by omega)
  unfold rev at r
  rwa [show 8-(8-i) = i by omega] at r

def uniform (G : Graph n) (x y : V n) : Prop :=
  ∀ p q, Walk G p 8 → Walk G q 8 → p 0 = x → q 0 = x → p 8 = y → q 8 = y → p 1 = q 1

open Classical in
noncomputable def label (G : Graph n) (p : Nat → V n) : Nat :=
  if uniform G (p 0) (p 8) then tag G p else tag G (rev p)

theorem label_lt : label G p < 8 := by
  unfold label
  split <;> unfold tag <;> omega

theorem decode (g : GirthTen G) (c : ¬ Cycle G 16) (a : Walk G p 8) (b : Walk G q 8)
    (s : p 0 = q 0) (e : p 8 = q 8) (t : label G p = label G q) :
    ∀ i, i ≤ 8 → p i = q i := by
  unfold label at t
  rw [s,e] at t
  split at t
  next h => exact recover g a b s e (h p q a b s rfl e rfl) t
  next h =>
    have l : p 7 = q 7 := by
      apply Classical.byContradiction
      intro ne
      apply h
      have same (w) (d : Walk G w 8) (x : w 0 = q 0) (y : w 8 = q 8) : w 1 = q 1 := by
        by_cases z : w 7 = q 7
        · have f : w 1 = p 1 := by
            apply Classical.byContradiction
            intro k
            exact ne ((fork g c a d (s.trans x.symm) (e.trans y.symm) (Ne.symm k)).trans z)
          exact f.trans (Classical.byContradiction fun k => ne (fork g c a b s e k))
        exact Classical.byContradiction fun k => z (fork g c d b x y k)
      exact fun w u d f x z y v => (same w d x y).trans (same u f z v).symm
    intro i hi
    have z := recover g a.reverse b.reverse e s l t (8-i) (by omega)
    unfold rev at z
    rwa [show 8-(8-i)=i by omega] at z

theorem side (a : Walk G p 8) : (p 8).1 = (p 0).1 := by
  have h (i : Nat) (hi : i < 7) : (p (i+2)).1 = (p i).1 := by
    rw [G.side (a.edge (i+1) (by omega)), G.side (a.edge i (by omega)), Bool.not_not]
  exact (h 6 (by decide)).trans ((h 4 (by decide)).trans ((h 2 (by decide)).trans (h 0 (by decide))))

/-- The order is at least 98 in the girth-ten branch. -/
theorem order (G : Graph n) (hn : 0 < n) (g : GirthTen G) (c : ¬ Cycle G 16) : 98 ≤ 2*n := by
  let x : V n := (false, ⟨0,hn⟩)
  let f := route G x
  let code := fun w => 8 * ((f w 8).2.val - 1) + label G (f w)
  have pos (w) : 0 < (f w 8).2.val := by
    apply Classical.byContradiction
    intro h
    apply simple g (valid x w) 0 8 (by decide) (by decide)
    exact Prod.ext (side (valid x w)).symm (Fin.ext (show 0 = (f w 8).2.val by omega))
  have inj {u v} (e : code u = code v) : u = v := by
    have a := pos u
    have b := pos v
    have d := label_lt (G:=G) (p:=f u)
    have k := label_lt (G:=G) (p:=f v)
    unfold code at e
    apply uniqueCode (G:=G) (x:=x)
    exact decode g c (valid x u) (valid x v) rfl
      (Prod.ext ((side (valid x u)).trans (side (valid x v)).symm)
        (Fin.ext (show (f u 8).2.val = (f v 8).2.val by omega)))
      (show label G (f u) = label G (f v) by omega)
  have nd : ((List.finRange 384).map code).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (R := fun a b => a ≠ b)
      (fun h e => h (inj e)) (List.nodup_finRange 384))
  have sub : (List.finRange 384).map code ⊆ List.range (8*(n-1)) := by
    intro i hi
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hi
    apply List.mem_range.mpr
    have := label_lt (G:=G) (p:=f w)
    unfold code
    have := pos w
    omega
  have := nd.length_le_of_subset sub
  rw [List.length_map,List.length_finRange,List.length_range] at this
  omega


theorem Walk.shift {k} (a : Walk G p k) (i j : Nat) (b : i+j ≤ k) :
    Walk G (fun t => p (i+t)) j := by
  constructor
  · intro t h
    rw [← Nat.add_assoc]
    exact a.edge _ (by omega)
  · intro t h
    rw [← Nat.add_assoc]
    exact a.skip _ (by omega)

theorem parity {k} (a : Walk G p k) (t : Nat) (h : t ≤ k) :
    (p t).1 = if t % 2 = 0 then (p 0).1 else !(p 0).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [G.side (a.edge t h), ih (by omega)]
    split <;> split <;> first | omega | simp

theorem openWalk (h4 : ¬ Cycle G 4) (h6 : ¬ Cycle G 6) (h8 : ¬ Cycle G 8)
    {k} (a : Walk G p k) (pos : 0 < k) (cap : k ≤ 8) : p 0 ≠ p k := by
  induction k using Nat.strongRecOn generalizing p with
  | ind k ih =>
    intro e
    have even : k % 2 = 0 := by
      have f := parity a k (by omega)
      rw [← e] at f
      split at f
      · assumption
      · cases h : (p 0).1 <;> simp [h] at f
    have cy : Cycle G k := by
      refine ⟨p, e, a.edge, ?_⟩
      intro i j ij jk r
      apply ih (j-i) (by omega) (a.shift i (j-i) (by omega)) (by omega) (by omega)
      rwa [Nat.add_zero, show i+(j-i) = j by omega]
    have : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact a.skip 0 (by decide) e
    · exact h4 cy
    · exact h6 cy
    · exact h8 cy

theorem girth (h4 : ¬ Cycle G 4) (h6 : ¬ Cycle G 6) (h8 : ¬ Cycle G 8) : GirthTen G := by
  intro p q i j a b s e cap
  induction i generalizing j with
  | zero =>
    by_cases h : j = 0
    · subst j
      exact ⟨rfl, fun t ht => by rw [show t = 0 by omega]; exact s⟩
    exact False.elim (openWalk h4 h6 h8 b (by omega) (by omega) (s.symm.trans e))
  | succ i ih =>
    cases j with
    | zero => exact False.elim (openWalk h4 h6 h8 a (by omega) (by omega) (s.trans e.symm))
    | succ j =>
      by_cases z : p i = q j
      · obtain ⟨rfl,h⟩ := ih (a.cut i (by omega)) (b.cut j (by omega)) z (by omega)
        refine ⟨rfl, fun t ht => ?_⟩
        by_cases f : t ≤ i
        · exact h t f
        rwa [show t=i+1 by omega]
      let k := i+1+(j+1)
      let f := fun t => if t ≤ i+1 then p t else q (k-t)
      have left (t) (h : t ≤ i+1) : f t = p t := ite_eq_left h
      have right (t) (h : i+1 ≤ t) : f t = q (k-t) := by
        by_cases u : t ≤ i+1
        · rw [left t u, show t = i+1 by omega, show k-(i+1)=j+1 by omega]
          exact e
        exact ite_eq_right u
      have w : Walk G f k := by
        constructor
        · intro t ht
          by_cases h : t < i+1
          · rw [left t (by omega), left (t+1) (by omega)]
            exact a.edge t h
          rw [right t (by omega), right (t+1) (by omega), show k-t = k-(t+1)+1 by omega]
          exact G.symm (b.edge _ (by omega))
        · intro t ht
          by_cases h : t < i
          · rw [left t (by omega), left (t+2) (by omega)]
            exact a.skip t (by omega)
          by_cases u : t = i
          · subst t
            rw [left i (by omega), right (i+2) (by omega), show k-(i+2)=j by omega]
            exact z
          rw [right t (by omega), right (t+2) (by omega), show k-t = k-(t+2)+2 by omega]
          exact Ne.symm (b.skip _ (by omega))
      exfalso
      apply openWalk h4 h6 h8 w (by omega) cap
      rw [left 0 (by omega), right k (by omega), Nat.sub_self]
      exact s

/-- Below 98 vertices, a cubic bipartite graph avoiding 4, 8 and 16
must contain a hexagon. No connectedness assumption. -/
theorem hexagon (G : Graph n) (hn : 0 < n) (small : 2*n < 98)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) : Cycle G 6 :=
  Classical.byContradiction fun h6 => Nat.not_le_of_lt small (order G hn (girth h4 h6 h8) h16)

end Eight
