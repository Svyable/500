import Compression
namespace EK19.Big
variable {N S P : Nat}

-- A path is four base-4096 digits. An illegal move simply leaves the mask unchanged.
def walk (N : Nat) : Nat → Nat → Nat → Nat
  | 0,m,_ => m
  | k+1,m,p =>
    let i := p%64
    let j := p/64%64
    if i < j ∧ j < N ∧ m.testBit j = true ∧ m.testBit i = false
    then walk N k (swap i j m) (p/4096)
    else m

theorem go_mem {f : List Nat} (hs : Closed N f) (k m p : Nat) (hm : m ∈ f) :
    walk N k m p ∈ f := by
  induction k generalizing m p with
  | zero => exact hm
  | succ k ih =>
    simp only [walk]
    split
    · next h => exact ih _ _ (hs _ hm _ _ h.1 h.2.1 h.2.2.1 h.2.2.2)
    · exact hm

def src (a : Nat) := a % 18446744073709551616
def target (N : Nat) (a : Nat) := walk N 4 (src a) (a/18446744073709551616)
-- P encodes a table of 15-bit shifts. Collisions only make the check stricter.
def slot (P x : Nat) : Nat :=
  (x / 509 + (P >>> (15 * (x % 509))) % 32768) % 32749

def sig (P : Nat) (a : Nat) := 1 <<< (slot P a)
def mark (P : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => sig P (src x) ||| mark P xs

theorem marked {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    (mark P xs).testBit (slot P (src x)) = true := by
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

def Cert (N S P : Nat) (n bits : Nat) : Prop :=
  ∀ f, Closed N f → Free S f →
    ∃ l : List Nat, l.Nodup ∧ l.length = n ∧
      ∀ x ∈ l, x < 2^N ∧ x ∉ f ∧ bits.testBit (slot P x) = true

theorem single (xs : List Nat) (small : ∀ x ∈ xs, src x < 2^N) (hv : apart (xs.map (target N)) = true) (hlen : xs.length = S) :
    Cert N S P 1 (mark P xs) := by
  intro f hs hn
  have ex : ∃ x ∈ xs, src x ∉ f := by
    apply Classical.byContradiction
    intro h
    apply hn (xs.map (target N)) _ (separated hv) (by simpa)
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact go_mem hs _ _ _ (Classical.byContradiction (fun hn' => h ⟨x,hx,hn'⟩))
  obtain ⟨x,hx,hm⟩ := ex
  refine ⟨[src x], by simp, rfl, ?_⟩
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact ⟨small _ hx,hm,marked hx⟩

theorem combine {n m a b : Nat} (p : Cert N S P n a) (q : Cert N S P m b) (h : a &&& b = 0) :
    Cert N S P (n+m) (a ||| b) := by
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

def bits (P : Nat) : List (List Nat) → Nat
  | [] => 0
  | g::gs => mark P g ||| bits P gs

def check (N S P : Nat) : List (List Nat) → Bool
  | [] => true
  | g::gs => g.all (fun x => decide (src x < 2^N)) && (g.length == S) && apart (g.map (target N)) && (mark P g &&& bits P gs == 0) && check N S P gs

theorem chunk (N S P : Nat) (gs : List (List Nat)) (h : check N S P gs = true) :
    Cert N S P gs.length (bits P gs) := by
  induction gs with
  | nil => exact fun _ _ _ => ⟨[],by simp⟩
  | cons g gs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons,Nat.add_comm,bits]
    exact combine (single g (by simpa using h.1.1.1.1) h.1.1.2 h.1.1.1.2) (ih h.2) h.1.2

theorem finish {a k : Nat} (p : Cert N S P k a) (f : List Nat) (nd : f.Nodup)
    (lt : ∀ x ∈ f, x < 2^N) (hn : Free S f) : f.length ≤ 2^N-k := by
  obtain ⟨g,ng,lg,mg,sg,len⟩ := compression_exists f nd lt hn
  obtain ⟨l,nl,ll,ml⟩ := p g sg mg
  have h : (g++l).Nodup := List.nodup_append.mpr ⟨ng,nl,by
    intro x hx y hy eq
    subst y
    exact (ml _ hy).2.1 hx⟩
  have sub : g++l ⊆ List.range (2^N) := by
    intro x hx
    apply List.mem_range.mpr
    exact (List.mem_append.mp hx).elim (lg x) (fun h => (ml x h).1)
  have z := h.length_le_of_subset sub
  rw [List.length_append,List.length_range] at z
  omega

end EK19.Big
