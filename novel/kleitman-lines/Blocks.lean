import Compression
namespace EK19

-- A path is four base-1024 digits. An illegal move simply leaves the mask unchanged.
def go : Nat → Nat → Nat → Nat
  | 0,m,_ => m
  | k+1,m,p =>
    let i := p%32
    let j := p/32%32
    if i < j ∧ j < 19 ∧ m.testBit j = true ∧ m.testBit i = false
    then go k (swap i j m) (p/1024)
    else m

theorem go_mem {f : List Nat} (hs : Shifted f) (k m p : Nat) (hm : m ∈ f) :
    go k m p ∈ f := by
  induction k generalizing m p with
  | zero => exact hm
  | succ k ih =>
    simp only [go]
    split
    · next h => exact ih _ _ (hs _ hm _ _ h.1 h.2.1 h.2.2.1 h.2.2.2)
    · exact hm

def src (a : Nat) := a % 524288
def dst (a : Nat) := go 4 (src a) (a/524288)
def sig (a : Nat) := 1 <<< (a%22689)
def mark : List Nat → Nat
  | [] => 0
  | x::xs => sig (src x) ||| mark xs

theorem marked {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    (mark xs).testBit (src x % 22689) = true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [mark,Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl|h'
    · simp [sig,Nat.shiftLeft_eq]
    · simp [ih h']

def apart : List Nat → Bool
  | [] => true
  | x::xs => xs.all (fun y => (x &&& y == 0) && x != y) && apart xs

theorem separated {g : List Nat} (h : apart g = true) : g.Pairwise Sep := by
  induction g with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [apart, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at h
    exact .cons h.1 (ih h.2)

def Block (n bits : Nat) : Prop :=
  ∀ f, Shifted f → No6 f →
    ∃ l : List Nat, l.Nodup ∧ l.length = n ∧
      ∀ x ∈ l, x < 524288 ∧ x ∉ f ∧ bits.testBit (x%22689) = true

theorem single (xs : List Nat) (hv : apart (xs.map dst) = true) (hlen : xs.length = 6) :
    Block 1 (mark xs) := by
  intro f hs hn
  have ex : ∃ x ∈ xs, src x ∉ f := by
    apply Classical.byContradiction
    intro h
    apply hn (xs.map dst) _ (separated hv) (by simpa)
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact go_mem hs _ _ _ (Classical.byContradiction (fun hn' => h ⟨x,hx,hn'⟩))
  obtain ⟨x,hx,hm⟩ := ex
  refine ⟨[src x], by simp, rfl, ?_⟩
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact ⟨Nat.mod_lt _ (by decide),hm,marked hx⟩

theorem combine {n m a b : Nat} (p : Block n a) (q : Block m b) (h : a &&& b = 0) :
    Block (n+m) (a ||| b) := by
  intro f hs hn
  obtain ⟨l,hl,ll,ml⟩ := p f hs hn
  obtain ⟨r,hr,lr,mr⟩ := q f hs hn
  refine ⟨l++r,List.nodup_append.mpr ⟨hl,hr,?_⟩, by simp [ll,lr],?_⟩
  · intro x hx y hy eq
    subst y
    exact not_both_of_disj h _ ⟨(ml x hx).2.2,(mr x hy).2.2⟩
  · intro x hx
    rw [Nat.testBit_or]
    rcases List.mem_append.mp hx with h|h
    · exact ⟨(ml x h).1,(ml x h).2.1,by simp [(ml x h).2.2]⟩
    · exact ⟨(mr x h).1,(mr x h).2.1,by simp [(mr x h).2.2]⟩

def bits : List (List Nat) → Nat
  | [] => 0
  | g::gs => mark g ||| bits gs

def check : List (List Nat) → Bool
  | [] => true
  | g::gs => (g.length == 6) && apart (g.map dst) && (mark g &&& bits gs == 0) && check gs

theorem chunk (gs : List (List Nat)) (h : check gs = true) :
    Block gs.length (bits gs) := by
  induction gs with
  | nil => exact fun _ _ _ => ⟨[],by simp⟩
  | cons g gs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons,Nat.add_comm,bits]
    exact combine (single g h.1.1.2 h.1.1.1) (ih h.2) h.1.2

theorem finish {a : Nat} (p : Block 616 a) (f : List Nat) (nd : f.Nodup)
    (lt : ∀ x ∈ f, x < 524288) (hn : No6 f) : f.length ≤ 523672 := by
  obtain ⟨g,ng,lg,mg,sg,len⟩ := compression_exists f nd lt hn
  obtain ⟨l,nl,ll,ml⟩ := p g sg mg
  have h : (g++l).Nodup := List.nodup_append.mpr ⟨ng,nl,by
    intro x hx y hy eq
    subst y
    exact (ml _ hy).2.1 hx⟩
  have sub : g++l ⊆ List.range 524288 := by
    intro x hx
    apply List.mem_range.mpr
    exact (List.mem_append.mp hx).elim (lg x) (fun h => (ml x h).1)
  have z := h.length_le_of_subset sub
  rw [List.length_append,List.length_range] at z
  omega
end EK19
