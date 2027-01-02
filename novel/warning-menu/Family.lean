import Seven

/-! A family on 3k+1 sites. A ternary skeleton determines which positions
use the five interchangeable symbols 2 through 6. An optional marker
distinguishes one exceptional block. A second marker encodes the padding
without duplicates, using a single pivot bit. -/
namespace Warning.Third
open Warning.Seven
noncomputable section
variable {k : Nat}
abbrev Shape (k : Nat) := Fin k → Fin 3

inductive Tag (k : Nat) where
  | base
  | single (i : Fin k) (b : Bool)
  | pad (j i : Fin k) (b : Bool)

open Tag

def Valid (s : Shape k) : Tag k → Prop
  | base => True
  | single i _ => s i = 2
  | pad j i _ => s j = 2 ∧ s i = 2 ∧ i ≠ j

structure Plan (k : Nat) where
  s : Shape k
  t : Tag k
  ok : Valid s t

def pivot (s : Shape k) (j : Fin k) : Fin k := by
  classical
  exact if h : ∃ i, s i = 2 ∧ i ≠ j then Classical.choose h else j

theorem pivot_ok {s : Shape k} {j i : Fin k} (h : s i = 2) (n : i ≠ j) :
    s (pivot s j) = 2 ∧ pivot s j ≠ j := by
  have ex : ∃ u, s u = 2 ∧ u ≠ j := ⟨i,h,n⟩
  unfold pivot
  simp only [ex, dite_true]
  exact Classical.choose_spec ex

def mark (z i : Fin k) (b : Bool) (x : Fin k) : Fin 7 :=
  if x = z then (if decide (x = i) == b then 5 else 6)
  else if x = i then 6 else 5

def special (s : Shape k) (x : Fin k) : Tag k → Fin 7
  | base => 2
  | single i b => if x = i then (if b then 4 else 3) else 2
  | pad j i b => if x = j then 3 else mark (pivot s j) i b x

def code (s : Shape k) (t : Tag k) (x : Fin k) : Fin 7 :=
  if s x = 2 then special s x t else if s x = 0 then 0 else 1

def flag : Tag k → Mode
  | base => 0
  | _ => 1

private theorem recover (s : Shape k) (t : Tag k) (x : Fin k) :
    min (code s t x).val 2 = (s x).val := by
  unfold code
  split
  · rename_i h
    rw [h]
    cases t <;> simp only [special,mark] <;> (repeat' split) <;> decide
  · split <;> omega

private theorem pad_unique (s : Shape k) (j i u : Fin k) (b c : Bool)
    (hi : s i = 2) (ni : i ≠ j) (hu : s u = 2) (nu : u ≠ j)
    (h : ∀ x, code s (pad j i b) x = code s (pad j u c) x) :
    i = u ∧ b = c := by
  have eq : i = u := by
    by_cases e : i = pivot s j
    · apply Classical.byContradiction
      intro ne
      have nz : u ≠ pivot s j := fun a => ne (e.trans a.symm)
      have := h u
      simp [code,hu,special,nu,mark,nz,Ne.symm ne] at this
    · apply Classical.byContradiction
      intro ne
      have := h i
      simp [code,hi,special,ni,mark,e,ne] at this
  subst u
  have hz := pivot_ok hi ni
  have he := h (pivot s j)
  simp only [code,hz.1,ite_true,special,mark] at he
  cases b <;> cases c <;> by_cases e : pivot s j = i <;>
    simp [hz.2,e,ni] at he ⊢

private theorem tag_unique (s : Shape k) (a b : Tag k)
    (ha : Valid s a) (hb : Valid s b)
    (h : ∀ x, code s a x = code s b x) : a = b := by
  have cross (j i : Fin k) (v : Bool) (hi : s i = 2) (ni : i ≠ j) :
      5 ≤ (code s (pad j i v) i).val := by
    simp [code,hi,special,ni,mark]
    (repeat' split) <;> decide
  cases a <;> cases b <;> simp only [Valid] at ha hb
  · rfl
  · rename_i u c
    have := h u
    cases c <;> simp [code,hb,special] at this
  · rename_i j u c
    have := h j
    simp [code,hb.1,special] at this
  · rename_i i v
    have := h i
    cases v <;> simp [code,ha,special] at this
  · rename_i i v u c
    have := h i
    by_cases e : i = u
    · subst u
      cases v <;> cases c <;> simp [code,ha,special] at this ⊢
    · cases v <;> simp [code,ha,special,e] at this
  · rename_i i v j u c
    have hh := cross j u c hb.2.1 hb.2.2
    rw [← h u] at hh
    simp [code,hb.2.1,special] at hh
    (repeat' split at hh) <;> contradiction
  · rename_i j i v
    have := h j
    simp [code,ha.1,special] at this
  · rename_i j i v u c
    have hh := cross j i v ha.2.1 ha.2.2
    rw [h i] at hh
    simp [code,ha.2.1,special] at hh
    (repeat' split at hh) <;> contradiction
  · rename_i j i v l u c
    have hj : j = l := by
      apply Classical.byContradiction
      intro ne
      have hh := h j
      simp [code,ha.1,special,ne,mark] at hh
      (repeat' split at hh) <;> contradiction
    subst l
    obtain ⟨rfl,rfl⟩ := pad_unique s j i u v c ha.2.1 ha.2.2 hb.2.1 hb.2.2 h
    rfl

abbrev Event (k : Nat) := (Fin k → Triple) × Mode

def render (m : Block) (p : Plan k) : Event k :=
  (fun x => m (code p.s p.t x),flag p.t)

theorem distinct (m : Block) (hm : Function.Injective m) :
    Function.Injective (render (k := k) m) := by
  rintro ⟨s,t,ht⟩ ⟨z,u,hu⟩ e
  have h (x : Fin k) : code s t x = code z u x :=
    hm (congrArg (fun w : Event k => w.1 x) e)
  have he : s = z := by
    funext x
    apply Fin.ext
    rw [← recover s t x, ← recover z u x,h x]
  subst z
  have := tag_unique s t u ht hu h
  subst u
  rfl

/-- Swap labels of index 2 and index 3 at a given block. -/
def toggle (x : Fin k) : Tag k → Tag k
  | base => single x false
  | single i b => if x = i then (if b then single i true else base) else pad x i b
  | pad j i b => if x = j then single i b else pad j i b

private theorem valid_toggle (s : Shape k) (t : Tag k) (h : Valid s t)
    (x : Fin k) (hx : s x = 2) : Valid s (toggle x t) := by
  cases t <;> simp only [toggle,Valid] at * <;> grind [Valid]

private theorem twice (s : Shape k) (t : Tag k) (h : Valid s t)
    (x : Fin k) : toggle x (toggle x t) = t := by
  cases t <;> simp only [Valid] at h <;> grind [toggle]

private theorem partner (s : Shape k) (t : Tag k) (h : Valid s t) (x : Fin k) :
    bad (special s x t) = good (special s x (toggle x t)) := by
  cases t with
  | base => simp [toggle,special] <;> rfl
  | single i b =>
    by_cases e : x = i
    · subst i
      cases b <;> simp [toggle,special] <;> rfl
    · simp [toggle,special,e] <;> rfl
  | pad j i b =>
    by_cases e : x = j
    · subst j
      have ne : x ≠ i := Ne.symm h.2.2
      simp [toggle,special,ne] <;> rfl
    · simp only [toggle, special, e,ite_false,mark]
      split <;> split <;> rfl

def exchange (x : Fin k) (p : Plan k) : Plan k :=
  if h : p.s x = 2 then ⟨p.s,toggle x p.t,valid_toggle _ _ p.ok x h⟩ else p

theorem exchange_twice (x : Fin k) (p : Plan k) : exchange x (exchange x p) = p := by
  obtain ⟨s,t,h⟩ := p
  by_cases e : s x = 2
  · simp [exchange,e,twice s t h x]
  · simp [exchange,e]

theorem paired (x : Fin k) (p : Plan k) :
    (render bad p).1 x = (render good (exchange x p)).1 x := by
  obtain ⟨s,t,h⟩ := p
  by_cases e : s x = 2
  · simpa [render,code,exchange,e] using partner s t h x
  · simp [render,exchange,code,e]
    split <;> rfl

/-- Each site has a label bijection matching its symbols. This is
stronger than a numeric count equality and gives a pairing certificate. -/
abbrev Site (k : Nat) := Option (Fin k × Fin 3)
def read (w : Event k) : Site k → Mode
  | none => w.2
  | some (i,j) => if j = 0 then (w.1 i).1 else if j = 1 then (w.1 i).2.1 else (w.1 i).2.2

theorem frequencies (y : Site k) :
    ∃ f : Plan k → Plan k, (∀ p, f (f p) = p) ∧
      ∀ p, read (render bad p) y = read (render good (f p)) y := by
  rcases y with _ | ⟨i,j⟩
  · exact ⟨id,fun _ => rfl,fun _ => rfl⟩
  · refine ⟨exchange i, exchange_twice i,fun p => ?_⟩
    simp only [read,paired i p]

def cost (w x : Event k) : Nat :=
  ((List.finRange k).map fun i => three (w.1 i) (x.1 i)).sum + bit w.2 x.2

def loss (m : Block) (x : Event k) (p : Plan k) := cost (render m p) x
def distance (u v : Event k) := 3*k+1 - cost u v

private theorem iso : ∀ i j, three (bad i) (bad j) = three (good i) (good j) := by
  decide +kernel

theorem distances (p q : Plan k) :
    distance (render bad p) (render bad q) = distance (render good p) (render good q) := by
  simp only [distance,cost,render,iso]

theorem distinctBoth (k : Nat) :
    Function.Injective (render (k := k) bad) ∧ Function.Injective (render (k := k) good) := by
  constructor <;> apply distinct <;> intro i j <;> revert i j <;> decide +kernel

/-- The same finite tests give a response in a regular block and a
response in the block that controls the final flag. -/
def plain (a : Fin 3) : Fin 7 := ⟨a.val,by omega⟩
def gateOf (a : Fin 5) : Mode := if a.val < 3 then 0 else 1

def Answers (m : Block) (r : Nat) : Prop :=
  (∀ x : Triple, ∃ a, three (m (plain a)) x ≤ r) ∧
  (∀ (x : Triple) (z : Mode), ∃ a, three (m (up a)) x + bit (gateOf a) z ≤ r)

private theorem tests : Answers bad 2 ∧ Answers good 1 := by
  constructor <;> constructor
  all_goals
    rintro ⟨x,y,z⟩
    revert x y z
    decide +kernel

def headTag (a : Fin 5) : Tag (k+1) :=
  if a.val < 3 then base else single 0 (decide (a.val = 4))

def clamp (a : Fin 5) : Fin 3 := ⟨min a.val 2,by omega⟩

def response (a : Fin 5) (v : Fin k → Fin 3) : Plan (k+1) where
  s := Fin.cases (clamp a) v
  t := headTag a
  ok := by
    unfold headTag
    split
    · trivial
    · simp only [Valid,Fin.cases_zero]
      apply Fin.ext
      simp only [clamp]
      omega

private theorem plain_eq (a : Fin 3) :
    (if a = 2 then (2 : Fin 7) else if a = 0 then 0 else 1) = plain a := by
  revert a
  decide +kernel

private theorem head_eq (a : Fin 5) (v : Fin k → Fin 3) :
    code (response a v).s (response a v).t 0 = up a ∧
    flag (response a v).t = gateOf a := by
  have cases5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by revert a; decide +kernel
  rcases cases5 with rfl|rfl|rfl|rfl|rfl <;> constructor <;> rfl

private theorem tail_eq (a : Fin 5) (v : Fin k → Fin 3) (i : Fin k) :
    code (response a v).s (response a v).t i.succ = plain (v i) := by
  simp only [code,response,Fin.cases_succ,headTag]
  by_cases h : a.val < 3
  · simp only [h,ite_true,special]
    exact plain_eq _
  · simp only [h,ite_false,special,Fin.succ_ne_zero]
    exact plain_eq _

private theorem sum_le {α : Type} (l : List α) (f : α → Nat) (r : Nat)
    (h : ∀ i, f i ≤ r) : (l.map f).sum ≤ l.length*r := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h i
    omega

theorem respond {m : Block} {r : Nat} (h : Answers m r) (x : Event (k+1)) :
    ∃ p, loss m x p ≤ (k+1)*r := by
  obtain ⟨a,ha⟩ := h.2 (x.1 0) x.2
  let v : Fin k → Fin 3 := fun i => Classical.choose (h.1 (x.1 i.succ))
  have hv (i : Fin k) : three (m (plain (v i))) (x.1 i.succ) ≤ r :=
    Classical.choose_spec (h.1 (x.1 i.succ))
  have hs := sum_le (List.finRange k) (fun i => three (m (plain (v i))) (x.1 i.succ)) r hv
  rw [List.length_finRange] at hs
  refine ⟨response a v,?_⟩
  obtain ⟨e,g⟩ := head_eq a v
  simp only [loss,cost,render,List.finRange_succ,List.map_cons,List.sum_cons,
    List.map_map,Function.comp_def,tail_eq,e,g,Nat.succ_mul]
  omega

private theorem sum_ge {α : Type} (l : List α) (f : α → Nat) (r : Nat)
    (h : ∀ i, r ≤ f i) : l.length*r ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h i
    omega

private theorem one_short (l : List (Fin k)) (nd : l.Nodup) (f : Fin k → Nat)
    (j : Fin k) (lo : ∀ i, 1 ≤ f i) (high : ∀ i, i ≠ j → 2 ≤ f i) :
    l.length*2 ≤ (l.map f).sum + 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    by_cases e : i = j
    · subst i
      have hl : l.length*2 ≤ (l.map f).sum := by
        have aux : ∀ t : List (Fin k), j ∉ t → t.length*2 ≤ (t.map f).sum := by
          intro t
          induction t with
          | nil => simp
          | cons u t ht =>
            intro miss
            simp only [List.mem_cons,not_or] at miss
            rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
            have := high u (Ne.symm miss.1)
            have := ht miss.2
            omega
        exact aux l fresh
      have := lo j
      omega
    · have := high i e
      have := ih nodup
      omega

private theorem lowA : ∀ u, 1 ≤ three (bad u) (0,0,1) := by decide +kernel
private theorem highA : ∀ u, u ≠ 3 → u ≠ 4 → 2 ≤ three (bad u) (0,0,1) := by decide +kernel
private theorem lowB : ∀ u, 1 ≤ three (good u) (0,0,0) := by decide +kernel

theorem exactGood (k : Nat) : Sharp (loss (k := k+1) good) (k+1) := by
  constructor
  · intro x
    simpa using respond tests.2 x
  · refine ⟨(fun _ => (0,0,0),0),fun p => ?_⟩
    have h := sum_ge (List.finRange (k+1))
      (fun i => three (good (code p.s p.t i)) (0,0,0)) 1 (fun _ => lowB _)
    rw [List.length_finRange,Nat.mul_one] at h
    exact Nat.le_trans h (Nat.le_add_right _ _)

private theorem lowerA (p : Plan k) : k*2 ≤ loss bad (fun _ => (0,0,1),1) p := by
  let f := fun i => three (bad (code p.s p.t i)) (0,0,1)
  by_cases h : p.t = base
  · have big (i : Fin k) : 2 ≤ f i := by
      apply highA
      all_goals simp only [code,h,special]; (repeat' split) <;> decide
    have hl := sum_ge (List.finRange k) f 2 big
    rw [List.length_finRange] at hl
    exact Nat.le_trans hl (Nat.le_add_right _ _)
  have eg : bit (flag p.t) 1 = 1 := by
    cases e : p.t with
    | base => exact False.elim (h e)
    | single => rfl
    | pad => rfl
  have focus : ∃ j, ∀ i, i ≠ j → 2 ≤ f i := by
    cases e : p.t with
    | base => exact False.elim (h e)
    | single j b =>
      refine ⟨j,fun i ne => ?_⟩
      apply highA
      all_goals simp only [code,e,special,ne,ite_false]; (repeat' split) <;> decide
    | pad j u b =>
      refine ⟨j,fun i ne => ?_⟩
      apply highA
      all_goals
        simp only [code,e,special,ne,ite_false,mark]
        (repeat' split) <;> decide
  obtain ⟨j,hj⟩ := focus
  have hl := one_short (List.finRange k) (List.nodup_finRange k) f j (fun _ => lowA _) hj
  rw [List.length_finRange] at hl
  simp only [loss,cost,render,eg]
  exact hl

theorem exactBad (k : Nat) : Sharp (loss (k := k+1) bad) ((k+1)*2) :=
  ⟨respond tests.1, (fun _ => (0,0,1),1), lowerA⟩

/- A finite, duplicate-free roster. Enumerate the possible index words,
take the inverse on the image, and discard repetitions. -/
private theorem enum (k : Nat) : ∃ l : List (Fin k → Fin 7), ∀ f, f ∈ l := by
  induction k with
  | zero =>
    refine ⟨[fun _ => 0],fun f => List.mem_singleton.mpr ?_⟩
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨(List.finRange 7).flatMap fun a => l.map (fun f => fun i : Fin (k+1) =>
      Fin.cases (motive := fun _ => Fin 7) a f i),fun f => ?_⟩
    refine List.mem_flatMap.mpr ⟨f 0, List.mem_finRange _, List.mem_map.mpr
      ⟨fun i => f i.succ,hl _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem trim {α : Type} (l : List α) :
    ∃ r : List α, r.Nodup ∧ l ⊆ r := by
  classical
  induction l with
  | nil => exact ⟨[],by simp,fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨r,nd,h⟩ := ih
    by_cases ha : a ∈ r
    · refine ⟨r,nd,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|e
      · exact e.symm ▸ ha
      · exact h e
    · refine ⟨a::r,List.nodup_cons.mpr ⟨ha,nd⟩,?_⟩
      intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun m => h m))

theorem finitePlans (k : Nat) : ∃ l : List (Plan k), l.Nodup ∧ ∀ p, p ∈ l := by
  classical
  let index := fun p : Plan k => code p.s p.t
  have inj : Function.Injective index := by
    rintro ⟨s,t,ht⟩ ⟨z,u,hu⟩ e
    have h : ∀ x, code s t x = code z u x := congrFun e
    have he : s = z := by
      funext x
      apply Fin.ext
      rw [← recover s t x, ← recover z u x,h x]
    subst z
    have := tag_unique s t u ht hu h
    subst u
    rfl
  let inv := fun v : Fin k → Fin 7 =>
    if h : ∃ p, index p = v then Classical.choose h else (⟨fun _ => 0,base,True.intro⟩ : Plan k)
  obtain ⟨l,hl⟩ := enum k
  obtain ⟨r,hr,sub⟩ := trim (l.map inv)
  refine ⟨r,hr,fun p => sub (List.mem_map.mpr ⟨index p,hl _,?_⟩)⟩
  have ex : ∃ q, index q = index p := ⟨p,rfl⟩
  simp only [inv,ex,dite_true]
  exact inj (Classical.choose_spec ex)

def tally (l : List (Plan k)) (m : Block) (y : Site k) (a : Mode) :=
  (l.map (fun p => read (render m p) y)).countP (fun b => decide (b = a))

theorem equalCounts (l : List (Plan k)) (nd : l.Nodup) (cover : ∀ p, p ∈ l)
    (y : Site k) (a : Mode) : tally l bad y a = tally l good y a := by
  obtain ⟨f,inv,matchSite⟩ := frequencies y
  have uniq : (l.map f).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {p q} ne e => ne (by
      have he := congrArg f e
      rwa [inv,inv] at he)) nd
  have perm : (l.map f).Perm l := by
    apply (List.perm_ext_iff_of_nodup uniq nd).mpr
    exact fun p => ⟨fun _ => cover p,fun _ => List.mem_map.mpr ⟨f p,cover _,inv p⟩⟩
  have vals := perm.map (fun p => read (render good p) y)
  rw [List.map_map] at vals
  have h : (fun p => read (render bad p) y) =
      (fun p => read (render good p) y) ∘ f := funext matchSite
  unfold tally
  rw [h]
  exact vals.countP_eq _

/-- A finite matched pair at every positive block count. The two
adversarial costs differ by n+1 on 3(n+1)+1 sites. -/
theorem family (n : Nat) :
    ∃ l : List (Plan (n+1)), l.Nodup ∧ (∀ p, p ∈ l) ∧
      Function.Injective (render (k := n+1) bad) ∧
      Function.Injective (render (k := n+1) good) ∧
      (∀ y a, tally l bad y a = tally l good y a) ∧
      (∀ p q : Plan (n+1), distance (render bad p) (render bad q) =
        distance (render good p) (render good q)) ∧
      Sharp (loss (k := n+1) bad) ((n+1)*2) ∧ Sharp (loss (k := n+1) good) (n+1) := by
  obtain ⟨l,nd,c⟩ := finitePlans (n+1)
  exact ⟨l,nd,c,(distinctBoth _).1,(distinctBoth _).2,equalCounts l nd c,
    distances,exactBad n,exactGood n⟩

/-- Every rational threshold a/b strictly below 1/3 is beaten,
at arbitrarily large block counts. -/
theorem cofinal (a b N : Nat) (h : 3*a < b) :
    ∃ k ≥ N, 0 < k ∧ Sharp (loss (k := k) bad) (k*2) ∧
      Sharp (loss (k := k) good) k ∧ a*(3*k+1) < b*(k*2-k) := by
  let n := N+a
  refine ⟨n+1,by unfold n; omega,by omega,exactBad n,exactGood n,?_⟩
  have hh := Nat.mul_le_mul_right (n+1) (show 3*a+1 ≤ b from h)
  rw [show (n+1)*2-(n+1) = n+1 by omega, Nat.mul_add a,
    Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm a 3]
  change (3*a+1)*(n+1) ≤ _ at hh
  rw [Nat.add_mul,Nat.one_mul] at hh
  have : a < n+1 := by unfold n; omega
  omega

/- A universal upper bound, without any assumptions about frequencies. -/
section Upper
variable {P U V : Type} {n : Nat} [DecidableEq U] [DecidableEq V]

def agreements (x y : Fin n → U) :=
  (List.finRange n).countP fun i => decide (x i = y i)

def risk (m : P → Fin n → U) (x : Fin n → U) (p : P) := agreements x (m p)

private theorem overlap (x y z : Fin n → U) :
    agreements x y + agreements x z ≤ n + agreements y z := by
  have aux (l : List (Fin n)) :
      l.countP (fun i => decide (x i = y i)) + l.countP (fun i => decide (x i = z i)) ≤
      l.length + l.countP (fun i => decide (y i = z i)) := by
    induction l with
    | nil => simp
    | cons i t ih =>
      simp only [List.countP_cons,List.length_cons,decide_eq_true_eq]
      grind
  simpa only [List.length_finRange,agreements] using aux (List.finRange n)

/-- If menu A forces a agreements, menu B can always reach at most b,
and labelled distances agree, then twice a is at most n+b. -/
theorem ceiling (A : P → Fin n → U) (B : P → Fin n → V) {a b : Nat}
    (same : ∀ p q, agreements (A p) (A q) = agreements (B p) (B q))
    (ha : Sharp (risk A) a) (hb : Sharp (risk B) b) :
    2*a ≤ n+b := by
  obtain ⟨x,hx⟩ := ha.2
  obtain ⟨p,_⟩ := ha.1 x
  obtain ⟨q,hq⟩ := hb.1 (B p)
  have h := overlap x (A p) (A q)
  rw [same] at h
  have hp := hx p
  have hr := hx q
  unfold risk at hp hr hq
  omega

theorem halfGap (A : P → Fin n → U) (B : P → Fin n → V) {a b : Nat}
    (same : ∀ p q, agreements (A p) (A q) = agreements (B p) (B q))
    (ha : Sharp (risk A) a) (hb : Sharp (risk B) b) :
    2*(a-b) ≤ n ∧ 2*(b-a) ≤ n := by
  have h := ceiling A B same ha hb
  have h' := ceiling B A (fun p q => (same p q).symm) hb ha
  omega
end Upper

end
end Warning.Third
