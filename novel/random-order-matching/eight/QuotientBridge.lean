import PolicyBridge

/-! Semantic rules for quotienting the weighted observation trie without trusting
the generator's state identification or its assignment of branch masses. -/
namespace MatchingBridge
open Matching

abbrev Path := Nat × List Nat

def Covers (g : Game) (u : List Nat) (xs : List Path) : Prop :=
  ∀ (p : MatchingSpec.Policy) (seen : List Nat), Plays g (pathScore p seen u xs)

/-- An edge may change offline coordinates, but never the identity of a legal move.
The inverse index map is used to pull the original policy back to the child. -/
structure Relabel where
  row : Nat → Nat
  idx : Nat → Nat
  unidx : Nat → Nat
  idx_unidx : ∀ i, idx (unidx i) = i
  legal_iff : ∀ u x i, legal (u.map idx) (row x) (idx i) ↔ legal u x i

def Relabel.paths (r : Relabel) (xs : List Path) : List Path :=
  xs.map fun z => (z.1, z.2.map r.row)

def Relabel.policy (r : Relabel) (p : MatchingSpec.Policy) (s : List Nat) :
    MatchingSpec.Policy :=
  fun h => r.unidx (p (h.map r.row ++ s))

theorem Relabel.play_eq (r : Relabel) (p : MatchingSpec.Policy) (s h u xs : List Nat) :
    MatchingSpec.play (r.policy p s) h u xs =
      MatchingSpec.play p (h.map r.row ++ s) (u.map r.idx) (xs.map r.row) := by
  induction xs generalizing h u with
  | nil => rfl
  | cons x xs ih =>
    let i := r.policy p s (x :: h)
    have e : r.idx i = p (r.row x :: (h.map r.row ++ s)) := by
      change r.idx (r.unidx (p (r.row x :: (h.map r.row ++ s)))) = _
      exact r.idx_unidx _
    have ec : legal (u.map r.idx) (r.row x) (p (r.row x :: (h.map r.row ++ s))) ↔
        legal u x i := e ▸ r.legal_iff u x i
    change
      (if legal u x i then 1 + MatchingSpec.play (r.policy p s) (x :: h) (i :: u) xs else
        MatchingSpec.play (r.policy p s) (x :: h) u xs) =
      (if legal (u.map r.idx) (r.row x) (p (r.row x :: (h.map r.row ++ s))) then
        1 + MatchingSpec.play p (r.row x :: (h.map r.row ++ s))
          (p (r.row x :: (h.map r.row ++ s)) :: u.map r.idx) (xs.map r.row) else
        MatchingSpec.play p (r.row x :: (h.map r.row ++ s)) (u.map r.idx) (xs.map r.row))
    by_cases ok : legal u x i
    · rw [if_pos ok, if_pos (ec.mpr ok), ← e, ih (x :: h) (i :: u)]
      rfl
    · rw [if_neg ok, if_neg (fun a => ok (ec.mp a)), ih (x :: h) u]
      rfl

theorem Relabel.score_eq (r : Relabel) (p : MatchingSpec.Policy) (s u : List Nat)
    (xs : List Path) :
    pathScore (r.policy p s) [] u xs = pathScore p s (u.map r.idx) (r.paths xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e := r.play_eq p s [] u a.2
    simp only [pathScore, Relabel.paths, List.map_cons, List.sum_cons] at ih ⊢
    simp only [List.map_nil, List.nil_append] at e
    rw [e, ih]

/-- A correctly transported child is valid for any parent policy, including one
remembering name order. There is no assumption that the policy is equivariant. -/
theorem Covers.relabel {g u xs} (h : Covers g u xs) (r : Relabel) :
    Covers g (u.map r.idx) (r.paths xs) := by
  intro p s
  rw [← r.score_eq p s u xs]
  exact h (r.policy p s) []

private theorem score_append (p : MatchingSpec.Policy) (s u : List Nat)
    (xs ys : List Path) :
    pathScore p s u (xs ++ ys) = pathScore p s u xs + pathScore p s u ys := by
  induction xs with
  | nil => simp [pathScore]
  | cons a xs ih => simpa only [pathScore, List.cons_append, List.map_cons,
      List.sum_cons, Nat.add_assoc] using congrArg ((a.1 * MatchingSpec.play p s u a.2) + ·) ih

theorem Covers.split {g h u xs ys} (a : Covers g u xs) (b : Covers h u ys) :
    Covers (.see g h) u (xs ++ ys) := by
  intro p s
  rw [score_append]
  exact .see (a p s) (b p s)

/-- Identical expression nodes can share storage even when the original
substreams (and the moves of one policy across them) are different. -/
theorem Covers.copies {g u} (bs : List (List Path)) (h : ∀ xs ∈ bs, Covers g u xs) :
    Covers (.copies bs.length g) u bs.flatten := by
  intro p s
  induction bs with
  | nil => exact .empty
  | cons xs bs ih =>
    change Plays (.copies (bs.length + 1) g) (pathScore p s u (xs ++ bs.flatten))
    rw [score_append]
    exact .more (h xs (by simp) p s) (ih (fun ys hy => h ys (by simp [hy])))

/-- One observed mask partitions worlds before the policy chooses a move. Its
gain is the total weight of that partition, not its number of distinct traces. -/
theorem Covers.observe {g u x xs} (c : Nat → Game) (hs : Covers g u xs)
    (hc : ∀ i, legal u x i → Covers (c i) (i :: u) xs) :
    Covers (choices g ((List.range 8).map fun i =>
      if legal u x i then .gain (xs.map Prod.fst).sum (c i) else g))
      u (xs.map fun z => (z.1, x :: z.2)) := by
  intro p s
  rw [score_ask]
  let i := p (x :: s)
  change Plays _ (if legal u x i then _ else _)
  by_cases h : legal u x i
  · rw [if_pos h]
    apply plays_mem
    · apply List.mem_map.mpr
      exact ⟨i, List.mem_range.mpr h.1, if_pos h⟩
    · exact .gain _ (hc i h p (x :: s))
  · rw [if_neg h]
    exact plays_base (hs p (x :: s)) _

theorem policy_claim_of_covers {g : Game} {xs : List Path}
    (h : Covers g [] xs) (e : worlds.Perm xs) (bound : value g ≤ 39929274737248) :
    MatchingSpec.Claim := by
  intro p
  rw [← worlds_score, pathScore_perm p [] [] e]
  exact Nat.le_trans (sound (h p [])) bound

#print axioms Relabel.play_eq
#print axioms Covers.relabel
#print axioms Covers.split
#print axioms Covers.copies
#print axioms Covers.observe
#print axioms policy_claim_of_covers

/-- The generator supplies at most 256 row images and an eight-point index permutation.
This finite check implies the semantic relabeling rule for every policy state. -/
def TableOK (rows : Fin 256 → Nat) (f g : Fin 8 → Fin 8) : Prop :=
  (∀ i, f (g i) = i) ∧ (∀ i, g (f i) = i) ∧
  (∀ x i, (rows x).testBit (f i).val = x.val.testBit i.val)

instance (rows : Fin 256 → Nat) (f g : Fin 8 → Fin 8) : Decidable (TableOK rows f g) := by
  unfold TableOK
  infer_instance

def liftIndex (f : Fin 8 → Fin 8) (i : Nat) : Nat :=
  if h : i < 8 then (f ⟨i,h⟩).val else i

theorem liftIndex_small (f : Fin 8 → Fin 8) (i : Nat) :
    liftIndex f i < 8 ↔ i < 8 := by
  by_cases h : i < 8
  · simp [liftIndex, h]
  · simp [liftIndex, h]

theorem liftIndex_inverse {f g : Fin 8 → Fin 8} (h : ∀ i, f (g i) = i) (i : Nat) :
    liftIndex f (liftIndex g i) = i := by
  by_cases s : i < 8
  · simp only [liftIndex, dif_pos s, dif_pos (g ⟨i,s⟩).isLt]
    exact congrArg Fin.val (h ⟨i,s⟩)
  · simp [liftIndex, s]

def Relabel.ofTable {rows : Fin 256 → Nat} {f g : Fin 8 → Fin 8}
    (h : TableOK rows f g) : Relabel where
  row := fun x => rows ⟨x % 256, Nat.mod_lt _ (by decide)⟩
  idx := liftIndex f
  unidx := liftIndex g
  idx_unidx := liftIndex_inverse h.1
  legal_iff := by
    intro u x i
    have inj : ∀ {a b}, liftIndex f a = liftIndex f b → a = b := by
      intro a b e
      simpa only [liftIndex_inverse h.2.1] using congrArg (liftIndex g) e
    have hm : liftIndex f i ∈ u.map (liftIndex f) ↔ i ∈ u := by
      constructor
      · intro hit
        obtain ⟨j, hj, e⟩ := List.mem_map.mp hit
        exact inj e ▸ hj
      · intro hit
        exact List.mem_map.mpr ⟨i,hit,rfl⟩
    unfold legal
    rw [liftIndex_small, hm]
    by_cases si : i < 8
    · have hb := h.2.2 ⟨x % 256, Nat.mod_lt _ (by decide)⟩ ⟨i,si⟩
      have he : (x % 256).testBit i = x.testBit i := by
        change (x % 2^8).testBit i = x.testBit i
        exact (Nat.testBit_mod_two_pow x 8 i).trans (by simp [si])
      simp only [Fin.val_mk, he] at hb
      simp [si, liftIndex, hb]
    · simp [si]

def bitSwap01 (i : Fin 8) : Fin 8 :=
  if i.val = 0 then ⟨1,by decide⟩ else if i.val = 1 then ⟨0,by decide⟩ else i

def maskSwap01 (x : Fin 256) : Nat :=
  x.val / 4 * 4 + (x.val % 2) * 2 + (x.val / 2 % 2)

set_option maxRecDepth 4096 in
theorem checked_swap : TableOK maskSwap01 bitSwap01 bitSwap01 := by decide

/-- A negative control: changing the index names but not their masks must fail. -/
theorem rejected_wrong_mask : ¬ TableOK Fin.val bitSwap01 bitSwap01 := by
  intro h
  have bad := h.2.2 ⟨1,by decide⟩ ⟨0,by decide⟩
  exact (by decide : ¬ (1 : Nat).testBit 1 = (1 : Nat).testBit 0) bad

#print axioms checked_swap
#print axioms rejected_wrong_mask

/-- Computed mask transport. With these masks the certificate only needs the
two eight-entry inverse permutations, not a table of 2,048 bit equalities. -/
def renameFold (f : Fin 8 → Fin 8) (x : Nat) : List (Fin 8) → Nat
  | [] => 0
  | i :: is => if x.testBit i.val then (2 ^ (f i).val) ||| renameFold f x is else renameFold f x is

theorem renameFold_bit (f : Fin 8 → Fin 8) (x j : Nat) (is : List (Fin 8)) :
    (renameFold f x is).testBit j = true ↔
      ∃ i ∈ is, x.testBit i.val = true ∧ (f i).val = j := by
  induction is with
  | nil => simp [renameFold]
  | cons i is ih =>
    by_cases b : x.testBit i.val = true
    · simp only [renameFold, if_pos b, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_two_pow, decide_eq_true_eq, ih]
      constructor
      · intro hh
        rcases hh with hj | ⟨k,hk,a,e⟩
        · exact ⟨i, List.mem_cons_self, b, hj⟩
        · exact ⟨k, List.mem_cons_of_mem _ hk, a, e⟩
      · rintro ⟨k,hk,a,e⟩
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact Or.inl e
        · exact Or.inr ⟨k,hmem,a,e⟩
    · simp only [renameFold, if_neg b, ih]
      constructor
      · rintro ⟨k,hk,a,e⟩
        exact ⟨k,List.mem_cons_of_mem _ hk,a,e⟩
      · rintro ⟨k,hk,a,e⟩
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact False.elim (b a)
        · exact ⟨k,hmem,a,e⟩

theorem table_of_inverse {f g : Fin 8 → Fin 8} (hl : ∀ i, f (g i) = i)
    (hr : ∀ i, g (f i) = i) :
    TableOK (fun x => renameFold f x.val (List.finRange 8)) f g := by
  refine ⟨hl,hr,?_⟩
  intro x i
  apply Bool.eq_iff_iff.mpr
  rw [renameFold_bit]
  constructor
  · rintro ⟨k,_,hk,he⟩
    have ek : k = i := by
      have z := congrArg g (Fin.eq_of_val_eq he)
      simpa only [hr] using z
    exact ek ▸ hk
  · intro hi
    have mem : ∀ i : Fin 8, i ∈ List.finRange 8 := by decide
    exact ⟨i,mem i,hi,rfl⟩

def Relabel.ofPermutation {f g : Fin 8 → Fin 8} (hl : ∀ i, f (g i) = i)
    (hr : ∀ i, g (f i) = i) : Relabel :=
  .ofTable (table_of_inverse hl hr)

theorem swap_computed : (Relabel.ofPermutation
    (f := bitSwap01) (g := bitSwap01) (by decide) (by decide)).row 13 = 14 := by decide

#print axioms table_of_inverse
#print axioms swap_computed

end MatchingBridge

namespace MatchingBridge

/-- A local quotient edge certificate. The child list may use a different order;
the checker proves the renamed masks really are its rows as a multiset. -/
def EdgeOK (r : Relabel) (parent : List Nat) (x : Nat) (child : List Nat) : Prop :=
  x ∉ parent ∧ ((x :: parent).map r.row).Perm child

instance (r : Relabel) (parent : List Nat) (x : Nat) (child : List Nat) :
    Decidable (EdgeOK r parent x child) := by
  unfold EdgeOK
  infer_instance

theorem EdgeOK.row_perm {r parent x child} (h : EdgeOK r parent x child) :
    ((x :: parent).map r.row).Perm child :=
  h.2

private def swapRelabel : Relabel :=
  Relabel.ofPermutation (f := bitSwap01) (g := bitSwap01) (by decide) (by decide)

/-- A nonidentity transition emitted by the five-graph compiler at depth seven. -/
theorem checked_terminal_edge :
    EdgeOK swapRelabel [128,192,160,80,104,148,255] 253
      [128,192,160,80,104,148,254,255] := by decide

/-- The same transition with an altered reveal (253 to 252) is rejected. -/
theorem rejected_terminal_edge :
    ¬ EdgeOK swapRelabel [128,192,160,80,104,148,255] 252
      [128,192,160,80,104,148,254,255] := by decide

#print axioms EdgeOK.row_perm
#print axioms checked_terminal_edge
#print axioms rejected_terminal_edge
end MatchingBridge

namespace MatchingBridge

def readIndex (data : List Nat) (i : Fin 8) : Fin 8 :=
  ⟨(data[i.val]?.getD 0) % 8, Nat.mod_lt _ (by decide)⟩

def encodedPermutation (data : List Nat) : Bool :=
  (data.length == 8) && data.all (fun x => x < 8)

def checkEdge (p q parent : List Nat) (x : Nat) (child : List Nat) : Bool :=
  if !(encodedPermutation p && encodedPermutation q) then false else
  if hl : ∀ i, readIndex p (readIndex q i) = i then
    if hr : ∀ i, readIndex q (readIndex p i) = i then
      decide (EdgeOK (Relabel.ofPermutation hl hr) parent x child)
    else false
  else false

theorem checkEdge_sound {p q parent x child} (h : checkEdge p q parent x child = true) :
    ∃ (hl : ∀ i, readIndex p (readIndex q i) = i)
      (hr : ∀ i, readIndex q (readIndex p i) = i),
      EdgeOK (Relabel.ofPermutation hl hr) parent x child := by
  unfold checkEdge at h
  split at h
  next => contradiction
  next =>
    split at h
    next hl =>
      split at h
      next hr => exact ⟨hl,hr,of_decide_eq_true h⟩
      next => contradiction
    next => contradiction

#print axioms checkEdge_sound
end MatchingBridge

namespace MatchingBridge
open Matching

def weight (xs : List Path) : Nat := (xs.map Prod.fst).sum

theorem weight_append (a b : List Path) : weight (a ++ b) = weight a + weight b := by
  induction a with
  | nil => simp [weight]
  | cons x xs ih => simpa only [weight, List.cons_append, List.map_cons, List.sum_cons,
      Nat.add_assoc] using congrArg (x.1 + ·) ih

theorem weight_perm {a b : List Path} (h : a.Perm b) : weight a = weight b := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [weight, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  | swap a b as => simp [weight, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem score_zero_of_weight_zero (p : MatchingSpec.Policy) (s u : List Nat)
    (xs : List Path) (h : weight xs = 0) : pathScore p s u xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.1 + weight xs = 0 at h
    have h₁ : x.1 = 0 := by omega
    have h₂ : weight xs = 0 := by omega
    change x.1 * MatchingSpec.play p s u x.2 + pathScore p s u xs = 0
    rw [h₁, Nat.zero_mul, Nat.zero_add, ih h₂]

/-- Compiled branches need only be an embedded submultiset of actual worlds.
Once their total weight saturates the true prior, all remaining worlds contribute
zero. There is no need to certify separately that each omitted reveal is impossible. -/
theorem policy_claim_of_saturated_cover {g : Game} {xs rest : List Path}
    (h : Covers g [] xs) (e : worlds.Perm (xs ++ rest))
    (saturated : weight xs = weight worlds) (bound : value g ≤ 39929274737248) :
    MatchingSpec.Claim := by
  intro p
  have weights := weight_perm e
  rw [weight_append, saturated] at weights
  have zero : weight rest = 0 := by omega
  have scoreEq := pathScore_perm p [] [] e
  have appendEq := score_append p [] [] xs rest
  rw [← worlds_score, scoreEq, appendEq, score_zero_of_weight_zero p [] [] rest zero,
    Nat.add_zero]
  exact Nat.le_trans (sound (h p [])) bound

#print axioms policy_claim_of_saturated_cover
end MatchingBridge

namespace MatchingBridge

private def nFact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * nFact n

private theorem sum_const {α : Type} (xs : List α) (w : Nat) :
    (xs.map (fun _ => w)).sum = xs.length * w := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem inserts_length (x : Nat) (xs : List Nat) :
    (MatchingSpec.inserts x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [MatchingSpec.inserts, ih]

private theorem inserted_length {x : Nat} {xs ys : List Nat} (h : ys ∈ MatchingSpec.inserts x xs) :
    ys.length = xs.length + 1 := by
  induction xs generalizing ys with
  | nil => simp [MatchingSpec.inserts] at h; simp [h]
  | cons a xs ih =>
    simp only [MatchingSpec.inserts, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨z,hz,rfl⟩
    · rfl
    · simp [ih hz]

private theorem ordered_length {xs ys : List Nat} (h : ys ∈ MatchingSpec.orders xs) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [MatchingSpec.orders] at h; simp [h]
  | cons a xs ih =>
    rw [MatchingSpec.orders, List.mem_flatMap] at h
    obtain ⟨z,hz,hins⟩ := h
    simpa [ih hz] using inserted_length hins

private theorem orders_length (xs : List Nat) : (MatchingSpec.orders xs).length = nFact xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [MatchingSpec.orders, List.length_flatMap]
    have e : ((MatchingSpec.orders xs).map fun a => (MatchingSpec.inserts x a).length) =
        (MatchingSpec.orders xs).map (fun _ => xs.length + 1) :=
      List.map_congr_left (fun a ha => by rw [inserts_length, ordered_length ha])
    rw [e, sum_const, ih]
    simp [nFact, Nat.mul_comm]

private theorem weight_flatMap {α : Type} (xs : List α) (f : α → List Path) :
    weight (xs.flatMap f) = (xs.map (fun a => weight (f a))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, weight_append, ih]

private theorem fixed_graph_weight (g : Nat × List Nat) :
    weight ((MatchingSpec.orders [1,2,4,8,16,32,64,128]).flatMap fun ls =>
      (MatchingSpec.orders (g.2.map (MatchingSpec.rename ls))).map fun ys => (g.1, ys)) =
      nFact 8 * (nFact g.2.length * g.1) := by
  rw [weight_flatMap]
  have h (ls : List Nat) :
      weight ((MatchingSpec.orders (g.2.map (MatchingSpec.rename ls))).map fun ys => (g.1, ys)) =
        nFact g.2.length * g.1 := by
    simp [weight, List.map_map, Function.comp_def, sum_const, orders_length]
  simp [h, sum_const, orders_length]

/-- Counts the true prior without expanding its 6.14 trillion weighted worlds. -/
theorem worlds_weight : weight worlds = 6140277964800 := by
  rw [worlds, weight_flatMap]
  simp only [fixed_graph_weight]
  rfl

#print axioms worlds_weight
end MatchingBridge

namespace MatchingBridge
open Matching

private theorem mem_inserts_erase {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    xs ∈ MatchingSpec.inserts x (xs.erase x) := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : y = x
    · subst y
      rw [List.erase_cons_head]
      cases ys <;> simp [MatchingSpec.inserts]
    · have mem : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (by simpa using e)]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ys, ih mem, rfl⟩)

theorem mem_orders_of_perm {rows orig : List Nat} (h : rows.Perm orig) :
    rows ∈ MatchingSpec.orders orig := by
  induction orig generalizing rows with
  | nil => have e := h.symm.nil_eq; simp [e, MatchingSpec.orders]
  | cons x xs ih =>
    have mem : x ∈ rows := h.mem_iff.mpr (by simp)
    have tails : (rows.erase x).Perm xs := by simpa using h.erase x
    exact List.mem_flatMap.mpr ⟨rows.erase x, ih tails, mem_inserts_erase mem⟩

/-- A concrete completed trace lies in the original prior if its whole row list
is a permutation of the rows of an actual graph with admissible offline labels. -/
theorem world_mem_of_relabel {g : Nat × List Nat} {labels rows : List Nat}
    (mg : g ∈ MatchingSpec.instances) (ml : labels.Perm [1,2,4,8,16,32,64,128])
    (mr : rows.Perm (g.2.map (MatchingSpec.rename labels))) : (g.1, rows) ∈ worlds := by
  exact List.mem_flatMap.mpr ⟨g, mg, List.mem_flatMap.mpr ⟨labels, mem_orders_of_perm ml,
    List.mem_map.mpr ⟨rows, mem_orders_of_perm mr, rfl⟩⟩⟩

private theorem exists_complement_of_nodup_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hs : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    ∃ rest, ys.Perm (xs ++ rest) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, List.Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hs
    have hx := sub x (by simp)
    obtain ⟨rest, hr⟩ := ih hxs (ys := ys.erase x) (fun y hy =>
      (List.mem_erase_of_ne (fun e : y = x => hnot (e ▸ hy))).mpr
        (sub y (List.mem_cons_of_mem _ hy)))
    exact ⟨rest, (List.perm_cons_erase hx).trans (hr.cons x)⟩

/-- Only distinct complete paths and their individual valid-world witnesses are
needed for the saturation criterion. Multiplicities in the original world list
are permitted; the cover uses at most one occurrence of each reported path. -/
theorem policy_claim_of_distinct_saturated_paths {g : Game} {xs : List Path}
    (h : Covers g [] xs) (distinct : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ worlds)
    (saturated : weight xs = 6140277964800) (bound : value g ≤ 39929274737248) :
    MatchingSpec.Claim := by
  obtain ⟨rest, hr⟩ := exists_complement_of_nodup_subset distinct sub
  exact policy_claim_of_saturated_cover h hr (saturated.trans worlds_weight.symm) bound

#print axioms world_mem_of_relabel
#print axioms policy_claim_of_distinct_saturated_paths
end MatchingBridge
