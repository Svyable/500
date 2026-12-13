module

public import Zaremba

@[expose] public section

/-!
# Asymmetric folding with two linked continuant coordinates

The words A, B, C have denominators q, 2q, q. A and B are linked by
their right columns, B and C by their bottom rows. The link survives
a simultaneous replacement of all three words. The two sides of each
extraction can therefore grow without a common reversed prefix.
-/

namespace ProofAtlas500.Asymmetric
open ProofAtlas500.Zaremba

set_option maxHeartbeats 1500000

/-- Matrix of a word, in row order. -/
def Entries (w : List ℕ) (q r a s : ℕ) : Prop :=
  act w (1,0) = (q,a) ∧ act w (0,1) = (r,s)

/-- An open end allows a terminal one while we are still assembling the word. -/
def Piece (q r a s : ℕ) : Prop :=
  ∃ h : ℕ, ∃ w : List ℕ, 2 ≤ h ∧ Valid 5 (h :: w) ∧ Entries (h :: w) q r a s

/-- Both outer digits are at least two. The word has at least two letters. -/
def Block (q r a s : ℕ) : Prop :=
  ∃ h b : ℕ, ∃ w : List ℕ, 2 ≤ h ∧ 2 ≤ b ∧ Valid 5 ((h :: w) ++ [b]) ∧
    Entries ((h :: w) ++ [b]) q r a s

variable {q r a s Q R b t : ℕ} {w : List ℕ}

theorem Entries.apply (h : Entries w q r a s) (x y : ℕ) :
    act w (x,y) = (q*x+r*y,a*x+s*y) := by
  rw [linear]
  simp only [den,num,h.1,h.2]

theorem Entries.reverse (h : Entries w q r a s) : Entries w.reverse q a r s := by
  have e := flip w
  have f := flip w.reverse
  rw [List.reverse_reverse] at f
  have rev : den w.reverse = den w := by
    clear e f h
    induction w with
    | nil => rfl
    | cons d w ih =>
      have eq := (flip w).1
      unfold den
      rw [List.reverse_cons,act_append]
      simp only [act]
      rw [linear w.reverse,ih,eq]
      simp [den,num,Nat.mul_comm]
  unfold den at rev
  unfold num at e f
  simp only [h.1,h.2] at e f rev
  exact ⟨Prod.ext rev f.1.symm,Prod.ext e.1 e.2⟩

theorem Block.bound (h : Block q r a s) : Bound q 5 := by
  obtain ⟨x,y,u,_,hy,hv,e⟩ := h
  have le := (hv y (by simp)).2
  exact fromWord (w := x :: u) (fun d hd => hv d (List.mem_append_left _ hd)) hy le
    (congrArg Prod.fst e.1)

theorem Block.openEnd (h : Block q r a s) : Piece q r a s := by
  obtain ⟨x,y,u,hx,_,hv,e⟩ := h
  exact ⟨x,u ++ [y],hx,hv,e⟩

theorem Block.det (h : Block q r a s) : q*s = a*r+1 ∨ a*r = q*s+1 := by
  obtain ⟨x,y,u,_,_,_,e⟩ := h
  have d := unimodular ((x :: u) ++ [y])
  simp only [den,num,e.1,e.2] at d
  exact d

/-- Decrementing the last digit gives the difference of columns.
Appending one then exchanges the two possible terminal expansions. -/
private theorem Block.cut (h : Block q r a s) :
    ∃ v z, q = v+r ∧ a = z+s ∧ Piece v r z s ∧ Piece q v a z := by
  obtain ⟨x,y,u,hx,hy,hv,e⟩ := h
  obtain ⟨d,rfl⟩ : ∃ d, y = d+1 := ⟨y-1,by omega⟩
  let P := x :: u
  have e₁ := e.1
  have e₂ := e.2
  change act (P ++ [d+1]) (1,0) = (q,a) at e₁
  change act (P ++ [d+1]) (0,1) = (r,s) at e₂
  rw [act_append] at e₁ e₂
  simp only [act,Nat.mul_one,Nat.add_zero,Nat.mul_zero,Nat.zero_add] at e₁ e₂
  have eq := linear P d 1
  have ed := linear P (d+1) 1
  rw [e₁] at ed
  simp only [den,num,e₂,Nat.mul_one,Nat.mul_add] at eq ed
  have le := (hv (d+1) (by simp)).2
  have valid : Valid 5 (P ++ [d]) := by
    intro n hn
    rcases List.mem_append.mp hn with hn|hn
    · exact hv n (List.mem_append_left _ hn)
    · simp only [List.mem_singleton] at hn
      omega
  refine ⟨r*d + (act P (0,1)).1,s*d + (act P (0,1)).2,?_,?_,?_,?_⟩
  · have := (Prod.mk.inj ed).1
    omega
  · have := (Prod.mk.inj ed).2
    omega
  · refine ⟨x,u ++ [d],hx,valid,?_⟩
    change Entries (P ++ [d]) _ _ _ _
    simpa only [Entries,act_append,act,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      using And.intro eq e₂
  · refine ⟨x,u ++ [d,1],hx,?_,?_⟩
    · change Valid 5 (P ++ [d,1])
      intro n hn
      rcases List.mem_append.mp hn with hn|hn
      · exact hv n (List.mem_append_left _ hn)
      · simp at hn
        omega
    · change Entries (P ++ [d,1]) _ _ _ _
      simpa only [Entries,act_append,act,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
        Nat.one_mul] using And.intro e₁ eq

/-- Join distinct left and right words across a single legal digit. -/
theorem Piece.join (l : Piece q r a s) (g : Piece Q R b t)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 5) :
    Block ((q*m+r)*Q+q*R) ((q*m+r)*b+q*t)
      ((a*m+s)*Q+a*R) ((a*m+s)*b+a*t) := by
  obtain ⟨x,u,hx,hu,eu⟩ := l
  obtain ⟨y,v,hy,hv,ev⟩ := g
  have e : (x :: (u ++ [m] ++ v.reverse)) ++ [y] =
      (x :: u) ++ [m] ++ (y :: v).reverse := by simp [List.append_assoc]
  refine ⟨x,y,u ++ [m] ++ v.reverse,hx,hy,?_,?_⟩
  · rw [e]
    intro n hn
    rcases List.mem_append.mp hn with hn|hn
    · rcases List.mem_append.mp hn with hn|hn
      · exact hu n hn
      · rw [List.mem_singleton] at hn
        subst n
        exact ⟨hm,hm'⟩
    · exact hv n (List.mem_reverse.mp hn)
  · rw [e]
    have one (i j : ℕ) : act [m] (i,j) = (m*i+j,i) := rfl
    simp only [Entries,act_append,ev.reverse.1,ev.reverse.2,one,eu.apply,Prod.mk.injEq]
    constructor <;> constructor <;> ring


/-- The auxiliary word B links two pure words through opposite coordinates. -/
def Linked (q : ℕ) : Prop :=
  ∃ r a s R b t u c v : ℕ,
    Block q r a s ∧ Block (2*q) R b t ∧ Block q u c v ∧
      2*r + R = q ∧ b + 2*c = q

/-- Choose the terminal expansion of C to match the determinant of B.
The other expansion has the opposite determinant. -/
theorem orient {u c v : ℕ} (B : Block (2*q) R b t) (C : Block q u c v) :
    ∃ x y X Y, Piece q x c y ∧ Piece q X c Y ∧ x+X=q ∧ y+Y=c ∧
      q*y + b*R = c*x + 2*q*t := by
  obtain ⟨l,z,hl,hz,_,D⟩ := C.cut
  have ht := congrArg (fun i => c*i) hl
  have hv := congrArg (fun i => q*i) hz
  rcases B.det with h|h <;> rcases C.det with g|g
  · exact ⟨u,v,l,z,C.openEnd,D,by omega,by omega,by linarith⟩
  · exact ⟨l,z,u,v,D,C.openEnd,by omega,by omega,by linarith⟩
  · exact ⟨l,z,u,v,D,C.openEnd,by omega,by omega,by linarith⟩
  · exact ⟨u,v,l,z,C.openEnd,D,by omega,by omega,by linarith⟩

/-- A single link suffices for all the extractions with odd multipliers 3 through 13. -/
theorem Linked.extract (h : Linked q) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 6) :
    Bound ((2*m+1)*q^2) 5 := by
  obtain ⟨r,a,s,R,b,t,_,_,_,A,B,_,e,_⟩ := h
  by_cases top : m = 6
  · subst m
    obtain ⟨x,y,hx,_,_,D⟩ := A.cut
    obtain ⟨X,Y,hX,_,_,E⟩ := B.cut
    have eq : (q*5+x)*(2*q)+q*X = (2*6+1)*q^2 := by
      linarith [congrArg (fun n => q*n) hx,congrArg (fun n => q*n) hX,
        congrArg (fun n => q*n) e]
    rw [← eq]
    exact (D.join E (by decide : 1 ≤ 5) le_rfl).bound
  · have eq : (q*m+r)*(2*q)+q*R = (2*m+1)*q^2 := by
      linarith [congrArg (fun n => q*n) e]
    rw [← eq]
    exact (A.openEnd.join B.openEnd hm (by omega)).bound

/-- In the next triple the first word joins A to reversed B across 1.
The third word joins their shortened versions in the other order across 2.
The middle word folds C across 5 with opposite terminal expansions. -/
theorem Linked.advance (h : Linked q) : Linked (3*q^2) := by
  obtain ⟨r,a,s,R,b,t,u,c,v,A,B,C,e,f⟩ := h
  obtain ⟨l,j,hl,_,D,_⟩ := A.cut
  obtain ⟨L,J,hL,hJ,E,_⟩ := B.cut
  obtain ⟨x,y,X,Y,F,G,hx,hy,det⟩ := orient B C
  have hA := A.openEnd.join B.openEnd (le_refl 1) (by decide)
  have hB := F.join G (by decide : 1 ≤ 5) le_rfl
  have hC := E.join D (by decide : 1 ≤ 2) (by decide)
  have qe := congrArg (fun i => q*i) e
  have qf := congrArg (fun i => q*i) f
  have eqA : (q*1+r)*(2*q)+q*R = 3*q^2 := by linarith
  have eqB : (q*5+x)*q+q*X = 2*(3*q^2) := by
    linarith [congrArg (fun i => q*i) hx]
  have eqC : (L*2+R)*l+L*r = 3*q^2 := by
    linarith [congrArg (fun i => L*i) hl,congrArg (fun i => R*i) hl,
      congrArg (fun i => q*i) hL,congrArg (fun i => r*i) hL]
  rw [eqA] at hA
  rw [eqB] at hB
  rw [eqC] at hC
  refine ⟨_,_,_,_,_,_,_,_,_,hA,hB,hC,?_,?_⟩
  · linarith [congrArg (fun i => b*i) e,congrArg (fun i => q*i) hy]
  · linarith [congrArg (fun i => J*i) hl,congrArg (fun i => t*i) hl,
      congrArg (fun i => q*i) hJ,congrArg (fun i => r*i) hJ,
      congrArg (fun i => b*i) e,congrArg (fun i => c*i) hx]

theorem seed13 : Linked 13 := by
  refine ⟨4,3,1,5,5,1,3,4,1,?_,?_,?_,by decide,by decide⟩
  · exact ⟨4,3,[],by decide,by decide,by decide,by constructor <;> rfl⟩
  · exact ⟨5,5,[],by decide,by decide,by decide,by constructor <;> rfl⟩
  · exact ⟨3,4,[],by decide,by decide,by decide,by constructor <;> rfl⟩

end ProofAtlas500.Asymmetric
