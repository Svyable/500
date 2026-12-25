import TwentyThreeRosterOverlap
import TwentyThreeFiniteSound

namespace Erdos600
namespace TwentyThreeMaskTransport
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

theorem encodeBits_lt (bs : List Bool) : encodeBits bs<2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [encodeBits,Nat.pow_succ] at ih ⊢ <;> omega

theorem encodeBits_div (b : Bool) (bs : List Bool) :
    encodeBits (b::bs)/2=encodeBits bs := by
  cases b <;> simp [encodeBits] <;> omega

theorem encodeBits_mod (b : Bool) (bs : List Bool) :
    encodeBits (b::bs)%2=boolNum b := by
  cases b <;> simp [encodeBits,boolNum] <;> omega

theorem bit_shift (m j : Nat) : bit m (j+1)=bit (m/2) j := by
  unfold bit
  rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (2^j) 2]

theorem encodeBits_getD (bs : List Bool) (j : Nat) :
    bit (encodeBits bs) j=boolNum (bs[j]?.getD false) := by
  induction bs generalizing j with
  | nil => simp [encodeBits,bit,boolNum]
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [bit,Nat.pow_zero,Nat.div_one]
      exact encodeBits_mod b bs
    | succ j =>
      rw [bit_shift,encodeBits_div]
      exact ih j

theorem encodeBits_append (a b : List Bool) :
    encodeBits (a++b)=encodeBits a+2^a.length*encodeBits b := by
  induction a with
  | nil => simp [encodeBits]
  | cons x xs ih =>
    simp only [List.cons_append,encodeBits,ih,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 2 (2^xs.length),Nat.add_assoc]

theorem popN_encodeBits (bs : List Bool) :
    popN bs.length (encodeBits bs)=bs.countP id := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,popN,encodeBits_div,encodeBits_mod,ih,List.countP_cons]
    cases b <;> simp [boolNum]

/-- A bounded coordinatewise bit description determines the exact
population count in any list, including repeated Boolean values. -/
theorem popN_from_bits (bs : List Bool) (m : Nat)
    (h : ∀ j, j<bs.length → bit m j=boolNum (bs[j]?.getD false)) :
    popN bs.length m=bs.countP id := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    have hb := h 0 (by simp)
    have h0 : m%2=boolNum b := by simpa [bit] using hb
    have ht (j : Nat) (hj : j<bs.length) :
        bit (m/2) j=boolNum (bs[j]?.getD false) := by
      rw [←bit_shift]
      exact h (j+1) (by simp; omega)
    simp only [List.length_cons,popN,h0,ih _ ht,List.countP_cons]
    cases b <;> simp [boolNum]

theorem testBit_iff (m j : Nat) : m.testBit j=true ↔ bit m j=1 := by
  simp [Nat.testBit_to_div_mod,bit]

theorem bit_bool (m j : Nat) : bit m j=boolNum (m.testBit j) := by
  have b := testBit_iff m j
  have h : bit m j<2 := Nat.mod_lt _ (by decide)
  cases eq : m.testBit j with
  | false => simp [eq,boolNum] at b ⊢; omega
  | true => simp [eq,boolNum] at b ⊢; exact b

private theorem miss_count (G : V→V→Prop) (A : List V) (w : V) :
    (A.map (fun z=>decide (¬G w z))).countP id=(part A (fun z=>¬G w z)).length := by
  induction A with
  | nil => rfl
  | cons z A ih =>
    by_cases e : G w z <;>
      simp [part,List.filter_cons,List.countP_cons,e] at ih ⊢ <;> omega

/-- The actual 12-bit outside row is a bounded ordinary natural number. -/
def rowMask (f : Roster G L) (w : V) : Nat := missingMask G f.N w

theorem rowMask_bound (f : Roster G L) (w : V) : rowMask f w<4096 := by
  have h := encodeBits_lt (f.N.map (fun z=>decide (¬G w z)))
  simpa [rowMask,missingMask,f.n_len] using h

theorem rowMask_bit (f : Roster G L) (w : V) (j : Nat) (hj : j<12) :
    bit (rowMask f w) j=boolNum (decide (¬G w (f.N.get ⟨j,by rw [f.n_len];exact hj⟩))) := by
  unfold rowMask missingMask
  rw [encodeBits_getD]
  simp [List.getElem?_map,hj,f.n_len,List.getElem?_eq_getElem]

/-- Exact type of a real row: the two six-bit populations count missing
high and low neighbors, without using the outside graph itself. -/
theorem rowMask_type (f : Roster G L) (w : V) :
    rowType (rowMask f w)=
      10*(part f.X (fun z=>¬G w z)).length+(part f.S (fun z=>¬G w z)).length := by
  let a := f.X.map (fun z=>decide (¬G w z))
  let b := f.S.map (fun z=>decide (¬G w z))
  have na : a.length=6 := by simp [a,f.nx]
  have nb : b.length=6 := by simp [b,f.ns]
  have al := encodeBits_lt a
  rw [na] at al
  change encodeBits a<64 at al
  have h : rowMask f w=encodeBits a+64*encodeBits b := by
    unfold rowMask missingMask Roster.N
    rw [List.map_append,encodeBits_append]
    change encodeBits a+2^a.length*encodeBits b=_
    rw [na]
  unfold rowType
  rw [h,show (encodeBits a+64*encodeBits b)%64=encodeBits a by omega,
    show (encodeBits a+64*encodeBits b)/64=encodeBits b by omega,
    show popN 6 (encodeBits a)=a.countP id by rw [←na,popN_encodeBits],
    show popN 6 (encodeBits b)=b.countP id by rw [←nb,popN_encodeBits]]
  rw [show a.countP id=(part f.X (fun z=>¬G w z)).length from miss_count G f.X w,
    show b.countP id=(part f.S (fun z=>¬G w z)).length from miss_count G f.S w]

/-- Two row masks determine the exact count of shared actual neighborhood
vertices. This is the first admissible-edge test, not an independent graph. -/
theorem rowMask_common (f : Roster G L) (x y : V) :
    popN 12 (4095 ^^^ (rowMask f x ||| rowMask f y))=Lower.pg G f.N x y := by
  let bs := f.N.map (fun z=>decide (Page G x y z))
  have hlen : bs.length=12 := by simp [bs,f.n_len]
  have p := popN_from_bits bs (4095 ^^^ (rowMask f x ||| rowMask f y)) (by
    intro j hj
    have hj' : j<12 := by omega
    have h1 := rowMask_bit f x j hj'
    have h2 := rowMask_bit f y j hj'
    have c : Nat.testBit 4095 j=true := by
      change Nat.testBit (2^12-1) j=true
      simp [Nat.testBit_two_pow_sub_one,hj']
    rw [bit_bool,Nat.testBit_xor,Nat.testBit_or,c]
    have q1 := bit_bool (rowMask f x) j
    have q2 := bit_bool (rowMask f y) j
    have b1 : (rowMask f x).testBit j=decide (¬G x (f.N.get ⟨j,by rw [f.n_len]; exact hj'⟩)) := by
      rw [q1] at h1
      cases u : (rowMask f x).testBit j <;>
        cases v : decide (¬G x (f.N.get ⟨j,by rw [f.n_len];exact hj'⟩)) <;>
        simp [boolNum,u,v] at h1 ⊢
    have b2 : (rowMask f y).testBit j=decide (¬G y (f.N.get ⟨j,by rw [f.n_len]; exact hj'⟩)) := by
      rw [q2] at h2
      cases u : (rowMask f y).testBit j <;>
        cases v : decide (¬G y (f.N.get ⟨j,by rw [f.n_len];exact hj'⟩)) <;>
        simp [boolNum,u,v] at h2 ⊢
    rw [b1,b2]
    simp [bs,List.getElem?_map,List.getElem?_eq_getElem,f.n_len,hj',Page]
  )
  rw [hlen] at p
  rw [p]
  have count (A : List V) : (A.map (fun z=>decide (Page G x y z))).countP id=Lower.pg G A x y := by
    induction A with
    | nil => rfl
    | cons z zs ih =>
      by_cases e : Page G x y z <;>
        simp [Lower.pg,Lower.cnt,List.countP_cons,e] at ih ⊢ <;> omega
  exact count f.N

#print axioms encodeBits_lt
#print axioms encodeBits_getD
#print axioms popN_from_bits
#print axioms rowMask_bound
#print axioms rowMask_bit
#print axioms rowMask_type
#print axioms rowMask_common

end
end Erdos600.TwentyThreeMaskTransport
