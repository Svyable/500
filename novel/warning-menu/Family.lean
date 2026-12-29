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
    cases t <;> simp only [special,mark] <;> (repeat split) <;> decide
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
    (repeat split) <;> decide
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
    (repeat split at hh) <;> contradiction
  · rename_i j i v
    have := h j
    simp [code,ha.1,special] at this
  · rename_i j i v u c
    have hh := cross j i v ha.2.1 ha.2.2
    rw [h i] at hh
    simp [code,ha.2.1,special] at hh
    (repeat split at hh) <;> contradiction
  · rename_i j i v l u c
    have hj : j = l := by
      apply Classical.byContradiction
      intro ne
      have hh := h j
      simp [code,ha.1,special,ne,mark] at hh
      (repeat split at hh) <;> contradiction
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
