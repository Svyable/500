module

public import Offsets
public import Seven
public import Moving

@[expose] public section

/-!
# Exact continuation window after the change of scale

The denominator is Q = 343 F_(6n+10)^4. For either reading direction
and every positive multiplier p, classify reduced numerators B at p Q²
within 37 of the rescaled numerator p Q A. This exhausts all continuations
that retain A/Q as a convergent for p ≤ 37. The radius is sharp.
-/
namespace ProofAtlas500.Barrier
open ProofAtlas500.Asymmetric ProofAtlas500.Zaremba

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem screen (rev : Bool) (n : ℕ) : Screen (frac rev n).1 (frac rev n).2 37 := by
  by_cases h : n < 9
  · exact initial rev n h
  obtain ⟨j,rfl⟩ : ∃ j, n = 9+j := ⟨n-9,by omega⟩
  intro s k hs hi ks cop nd
  cases m : moving rev s k
  · exact fixed rev j s k hs hi ks cop nd m
  · exact moving_sound rev j s k m

def word (rev : Bool) (n : ℕ) : List ℕ :=
  if rev then (secondOdd n).reverse else secondOdd n

def base (n : ℕ) : ℕ := 343*(Nat.fib (6*n+10))^4

def center (rev : Bool) (n : ℕ) : ℕ := num (word rev n)

private theorem shape (rev : Bool) (n : ℕ) :
    ∃ a e : ℕ, ∃ u : List ℕ, 2 ≤ a ∧ a ≤ 4 ∧ e ≤ 2 ∧
      Valid 5 u ∧ word rev n = (a :: u) ++ [e+2] := by
  obtain ⟨v,hv⟩ : ∃ v, primary n = 4 :: v := by
    cases n <;> simp [primary,repeatWord]
  let t := repeatWord [3,1,2,1] n
  let u := v ++ [3] ++ twice n ++ [1,1,1] ++ t ++ [3,1,2,1,2,4,4,1,2,1] ++ t ++ [4]
  have eq : secondOdd n = (4 :: u) ++ [2] := by
    simp [secondOdd,firstOdd,fourfold,hv,u,t,List.append_assoc]
  have valid := valid_second n
  rw [eq] at valid
  have H : Valid 5 u :=
    fun d hd => valid _ (List.mem_append_left _ (List.mem_cons_of_mem _ hd))
  cases rev
  · exact ⟨4,0,u,by decide,by decide,by decide,H,eq⟩
  · exact ⟨2,2,u.reverse,by decide,by decide,by decide,
      fun d hd => H d (List.mem_reverse.mp hd),by simp [word,eq]⟩

private theorem even (rev : Bool) (n : ℕ) : (word rev n).length % 2 = 0 := by
  have len (w : List ℕ) (j : ℕ) : (repeatWord w j).length = j*w.length := by
    induction j with
    | zero => simp [repeatWord]
    | succ j ih => rw [repeatWord,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
  cases rev <;> simp [word,secondOdd,firstOdd,primary,twice,fourfold,len] <;> omega

private theorem signed (w : List ℕ) :
    let t := act w (1,0)
    let v := act w (0,1)
    if w.length % 2 = 0 then t.1*v.2 = t.2*v.1+1 else t.2*v.1 = t.1*v.2+1 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    simp only [act,List.length_cons]
    dsimp only at ih
    split at ih <;> split
    all_goals first | omega | linarith

private theorem base_eq (n : ℕ) : den (secondOdd n) = base n := by
  obtain ⟨h,_,e⟩ := first_identity n
  rw [(second_identity n).2,e,h,base]
  ring

private theorem coords (rev : Bool) (n : ℕ) :
    den (word rev n) = base n ∧ (frac rev n).1 = base n ∧
    base n ∣ center rev n * (frac rev n).2 + 1 := by
  have e : Entries (secondOdd n) (base n) (act (secondOdd n) (0,1)).1
      (num (secondOdd n)) (act (secondOdd n) (0,1)).2 :=
    ⟨Prod.ext (base_eq n) rfl,rfl⟩
  have det := signed (secondOdd n)
  have ev : (secondOdd n).length % 2 = 0 := even false n
  dsimp only at det
  rw [ite_eq_left ev,e.1] at det
  dsimp only at det
  cases rev
  · change den (secondOdd n) = _ ∧ (act (secondOdd n).reverse (1,0)).1 = _ ∧
      base n ∣ num (secondOdd n) * (act (secondOdd n).reverse (1,0)).2 + 1
    rw [e.reverse.1]
    exact ⟨base_eq n,rfl,_,det.symm⟩
  · change (act (secondOdd n).reverse (1,0)).1 = _ ∧ (act (secondOdd n) (1,0)).1 = _ ∧
      base n ∣ (act (secondOdd n).reverse (1,0)).2 * (act (secondOdd n) (1,0)).2 + 1
    rw [e.reverse.1,e.1]
    exact ⟨rfl,rfl,_, by rw [Nat.mul_comm]; exact det.symm⟩

private theorem canonical {w : List ℕ} {d : ℕ}
    (hv : Valid 5 w) (hd : 2 ≤ d) (hi : d ≤ 5) :
    Legal (den (w ++ [d])) (num (w ++ [d])) := by
  obtain ⟨pos,lt,co,h⟩ := recover hv hd
  refine ⟨pos,lt,co,?_⟩
  rw [h]
  intro a ha
  rcases List.mem_append.mp ha with hm|hm
  · exact (hv a hm).2
  · simpa [List.mem_singleton.mp hm] using hi

private theorem fold_legal (a : ℕ) (u m : List ℕ)
    (ha : 2 ≤ a) (ha' : a ≤ 4) (h : Valid 5 u) (hm : Valid 5 m) :
    let v := (a :: u) ++ m ++ (a :: u).reverse
    Legal (den v) (num v) := by
  rw [List.reverse_cons,← List.append_assoc]
  apply canonical _ ha (by omega)
  intro d hd
  simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hd
  rcases hd with ((rfl|hd)|hd)|hd
  · omega
  · exact h _ hd
  · exact hm _ hd
  · exact h _ hd

private theorem take_right {u B T N : ℕ} (h : Legal u B) (d : u=N) (e : B+1=T) :
    ∃ t, t+1=T ∧ Legal N t := by
  subst u
  exact ⟨B,e,h⟩

private theorem two_sides {a e : ℕ} {u : List ℕ} (ha : 2 ≤ a) (ha' : a ≤ 4)
    (he : e ≤ 2) (h : Valid 5 u) (p : ℕ) (hp : 0 < p) (h6 : p ≤ 6)
    (ev : ((a :: u) ++ [e+2]).length % 2 = 0) :
    let q := den ((a :: u) ++ [e+2])
    let b := num ((a :: u) ++ [e+2])
    Legal (p*q^2) (p*q*b+1) ∧ ∃ t, t+1 = p*q*b ∧ Legal (p*q^2) t := by
  let w := a :: u
  let x := den w
  let y := (act w (0,1)).1
  let r := num w
  let s := (act w (0,1)).2
  have mat : Entries w x y r s := ⟨rfl,rfl⟩
  have eo : w.length % 2 ≠ 0 := by simp only [List.length_append,List.length_singleton] at ev; unfold w; omega
  have det := signed w
  dsimp only at det
  rw [ite_eq_right eo,mat.1,mat.2] at det
  change r*y = x*s+1 at det
  change Legal (p*den (w ++ [e+2])^2) (p*den (w ++ [e+2])*num (w ++ [e+2])+1) ∧
    ∃ t, t+1 = p*den (w ++ [e+2])*num (w ++ [e+2]) ∧ Legal (p*den (w ++ [e+2])^2) t
  have baseAct : act (w ++ [e+2]) (1,0) = (x*(e+2)+y,r*(e+2)+s) := by
    rw [act_append,show act [e+2] (1,0) = (e+2,1) by simp [act],mat.apply]
    simp
  unfold den num
  rw [baseAct]
  dsimp only
  have make (m : List ℕ) (hm : Valid 5 m) :
      Legal (act w (act m (x,y))).1 (act w (act m (x,y))).2 := by
    have g := fold_legal a u m ha ha' h hm
    change Legal (act (w ++ m ++ w.reverse) (1,0)).1 (act (w ++ m ++ w.reverse) (1,0)).2 at g
    rwa [act_append,mat.reverse.1,act_append] at g
  rcases p with _|(_|l)
  · omega
  · have left := make [e+3,e+1] (by intro d hd; simp at hd; omega)
    have right := make [e+1,e+3] (by intro d hd; simp at hd; omega)
    simp only [act] at left right
    rw [mat.apply] at left right
    dsimp only at left right
    constructor
    · convert left using 1 <;> linarith only [det]
    · apply take_right right <;> linarith only [det]
  · have left := make [e+2,l+1,1,e+1] (by intro d hd; simp at hd; omega)
    have right := make [e+1,1,l+1,e+2] (by intro d hd; simp at hd; omega)
    simp only [act] at left right
    rw [mat.apply] at left right
    dsimp only at left right
    constructor
    · convert left using 1 <;> linarith only [det]
    · apply take_right right <;> linarith only [det]


/-- Exact classification, including both signs. The multiplier has no upper
bound in the input. The radius is measured in integer numerator units. -/
theorem classification (rev : Bool) (n p s B : ℕ)
    (hp : 0 < p) (hs : s ≤ 37)
    (offset : B = p*base n*center rev n + s ∨ B+s = p*base n*center rev n) :
    Legal (p*(base n)^2) B ↔ s = 1 ∧ p ≤ 6 := by
  obtain ⟨hd,eq,inv⟩ := coords rev n
  constructor
  · intro v
    have h := screen rev n
    rw [eq] at h
    have h7 : 7 ∣ base n := dvd_mul_of_dvd_left (by decide : 7 ∣ 343) _
    exact h.rigidity h7 inv hp v hs offset
  · rintro ⟨rfl,hp'⟩
    obtain ⟨a,e,u,ha,hi,he,hv,w⟩ := shape rev n
    have ev := even rev n
    rw [w] at ev
    have g := two_sides ha hi he hv p hp hp' ev
    rw [← w,hd] at g
    obtain ⟨plus,t,de,minus⟩ := g
    rcases offset with o|o
    · rw [o]
      exact plus
    · change t+1 = p*base n*center rev n at de
      rw [show B=t by omega]
      exact minus

/-- Every positive multiplier through six actually has both continuations. -/
theorem attain (rev : Bool) (n p : ℕ) (hp : 0 < p) (hi : p ≤ 6) :
    let T := p*base n*center rev n
    Legal (p*(base n)^2) (T+1) ∧ ∃ B, B+1 = T ∧ Legal (p*(base n)^2) B := by
  obtain ⟨a,e,u,ha,hh,he,hv,w⟩ := shape rev n
  have ev := even rev n
  rw [w] at ev
  have g := two_sides ha hh he hv p hp hi ev
  rw [← w,(coords rev n).1] at g
  exact g

/-- At multiplier seven the nearest possible correction is at least 218.
This holds uniformly over both reading directions and all indices. -/
theorem seven_lower (rev : Bool) (n B s : ℕ)
    (v : Legal (7*(base n)^2) B)
    (off : B = 7*base n*center rev n + s ∨ B+s = 7*base n*center rev n) :
    218 ≤ s := by
  by_contra! low
  by_cases small : s ≤ 37
  · have := ((classification rev n 7 s B (by decide) small off).mp v).2
    omega
  obtain ⟨_,eq,inv⟩ := coords rev n
  have h := larger rev n
  rw [eq] at h
  have h7 : 7 ∣ base n := dvd_mul_of_dvd_left (by decide : 7 ∣ 343) _
  have aux (P : ℤ) (hp : P.natAbs = 7)
      (hn : (P*base n*center rev n + s).natAbs = B) :
      Blocked (base n) (frac rev n).2 s 7 ∧
        Blocked (base n) (frac rev n).2 s (s-7) := by
    have cop := offset_coprime v.2.2.1 P hp hn
    have sq : s.Coprime (base n) := cop.of_dvd_right (Nat.dvd_mul_left _ _)
    exact h s (by omega) (by omega) sq (by
      intro d
      have := (sq.of_dvd_left d).eq_one_of_dvd h7
      omega)
  rcases off with e|e
  · have hn : ((7:ℤ)*base n*center rev n + s).natAbs = B :=
      Int.natAbs_eq_iff.mpr (.inl (by exact_mod_cast e.symm))
    exact exclude inv (by omega : 2 ≤ s) (by decide : 0 < 7) 7 rfl hn
      (Int.ModEq.refl _) (aux 7 rfl hn).1 v
  · have hn : ((-7:ℤ)*base n*center rev n + s).natAbs = B := by
      have eq' : (B:ℤ)+s = 7*(base n:ℤ)*center rev n := by exact_mod_cast e
      exact Int.natAbs_eq_iff.mpr (.inr (by linarith))
    have hk : (-7:ℤ) ≡ ↑(s-7 : ℕ) [ZMOD s] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1,by omega⟩
    exact exclude inv (by omega : 2 ≤ s) (by decide : 0 < 7) (-7) rfl hn hk
      (aux (-7) rfl hn).2 v

/-- No arbitrary suffix, even after exchanging the two expansions of the
prefix, can retain this convergent. Only the continuant equations and the
unimodular determinant are needed. The tail is represented by (x,y). -/
theorem no_convergent (rev : Bool) (n p B r t x y : ℕ)
    (hp : 7 ≤ p) (hi : p ≤ 37) (hxy : y ≤ x)
    (det : base n*t = center rev n*r + 1 ∨ center rev n*r = base n*t + 1)
    (denom : base n*x + r*y = p*(base n)^2)
    (numer : center rev n*x + t*y = B) :
    ¬ Legal (p*(base n)^2) B := by
  intro valid
  let Q := base n
  let A := center rev n
  have qpos : 0 < Q := by
    have lt : B < p*Q^2 := valid.2.1
    by_contra! zero
    simp [show Q = 0 by omega] at lt
  have yhi : y ≤ p*Q := by
    apply Nat.le_of_mul_le_mul_left _ qpos
    change Q*x+r*y=p*Q^2 at denom
    linarith only [denom,Nat.mul_le_mul_left Q hxy,Nat.zero_le (r*y)]
  have d : Q*x+r*y = p*Q^2 := denom
  have e : A*x+t*y = B := numer
  obtain ⟨s,hs,h⟩ : ∃ s, s ≤ p ∧ (B = p*Q*A+s ∨ B+s = p*Q*A) := by
    change Q*t=A*r+1 ∨ A*r=Q*t+1 at det
    rcases det with f|f
    · have eq : Q*B = Q*(p*Q*A)+y := by
        linarith only [congrArg (fun v => A*v) d,congrArg (fun v => Q*v) e,
          congrArg (fun v => v*y) f]
      have h1 : p*Q*A ≤ B := Nat.le_of_mul_le_mul_left (by omega) qpos
      have h2 : B ≤ p*Q*A+p := by
        apply Nat.le_of_mul_le_mul_left _ qpos
        linarith only [eq,yhi]
      exact ⟨B-p*Q*A,by omega,.inl (by omega)⟩
    · have eq : Q*(p*Q*A) = Q*B+y := by
        linarith only [congrArg (fun v => A*v) d,congrArg (fun v => Q*v) e,
          congrArg (fun v => v*y) f]
      have h1 : B ≤ p*Q*A := Nat.le_of_mul_le_mul_left (by omega) qpos
      have h2 : p*Q*A ≤ B+p := by
        apply Nat.le_of_mul_le_mul_left _ qpos
        linarith only [eq,yhi]
      exact ⟨p*Q*A-B,by omega,.inr (by omega)⟩
  have := ((classification rev n p s B (by omega) (hs.trans hi) h).mp valid).2
  omega


/-- Exact numerator 22276886482911396913 at denominator 49256070294470703125. -/
theorem radius_witness :
    Legal (5*(base 0)^2) (5*base 0*center true 0 + 38) := by
  let w : List ℕ := [2,4,1,2,1,4,4,2,1,2,1,3,1,1,1,5,4,5,3,3,3,1,4,1,1,4,3,4,5,1,1,1,3,2,3,4,1,2,2,2,1,5,1,3,1,1,1,1,1,1,1]
  exact canonical (w := w) (d := 2) (by decide) (by decide) (by decide)


/-- Exact numerator 16292768155637194593 at denominator 68958498412258984375. -/
theorem third_seven :
    Legal (7*(base 0)^2) (7*base 0*center false 0 + 218) := by
  let w : List ℕ := [4,4,3,3,5,4,5,1,1,1,3,1,2,1,2,4,4,1,2,1,1,2,1,2,2,5,1,4,3,1,5,2,4,1,1,2,2,2,3,2,1,3,2,1,3,1,1,1,1,3]
  exact canonical (w := w) (d := 2) (by decide) (by decide) (by decide)


/-- Exact numerator 175090156235732020888657123406 at denominator 741691840805885184829875316503. -/
theorem next_seven :
    Legal (7*(base 1)^2) (7*base 1*center false 1 + 19655) := by
  let w : List ℕ := [4,4,4,4,3,3,5,4,4,4,5,1,1,1,3,1,2,1,3,1,2,1,2,4,4,1,2,1,2,1,1,3,2,2,3,1,1,4,2,1,3,1,3,1,1,3,1,1,1,4,3,4,2,4,5,1,4,4,1,1,1,1,5,2,3,1,5,1,3,1,1,2,2,1,1]
  exact canonical (w := w) (d := 2) (by decide) (by decide) (by decide)


/-- Exact numerator 1882209787223468144701471351516071350753 at denominator 7973168541051947974656764188559837080183. -/
theorem further_seven :
    Legal (7*(base 2)^2) (7*base 2*center false 2 + 13011802) := by
  let w : List ℕ := [4,4,4,4,4,4,3,3,5,4,4,4,4,4,5,1,1,1,3,1,2,1,3,1,2,1,3,1,2,1,2,4,4,1,2,1,1,1,5,1,1,5,1,4,3,1,1,1,4,5,1,1,3,3,2,1,1,2,1,1,5,1,1,1,4,2,1,5,2,4,1,1,1,1,5,2,1,3,2,1,1,1,2,3,2,1,2,2,1,2,2,2,4,1,5,1,2,2,1,1,4]
  exact canonical (w := w) (d := 5) (by decide) (by decide) (by decide)


open ProofAtlas500.Publication ZarembaConjecture

/-- Across the entire family, both signs and both orientations, the
least non-unit correction for any positive multiplier is 38. -/
theorem nonunit_minimum :
    IsLeast {s : ℕ | 2 ≤ s ∧ ∃ (rev : Bool) (n p B : ℕ), 0 < p ∧
      Legal (p*(base n)^2) B ∧
      (B = p*base n*center rev n + s ∨ B+s = p*base n*center rev n)} 38 := by
  constructor
  · exact ⟨by decide,true,0,5,_,by decide,radius_witness,.inl rfl⟩
  · rintro s ⟨hs,rev,n,p,B,hp,v,o⟩
    by_contra! low
    have := ((classification rev n p s B hp (by omega) o).mp v).1
    omega

/-- Exact third-step minimum using the Euclidean division function of
the pinned Formal Conjectures interface. The set ranges over every
Fibonacci input in the family. It requires no conjectural hypotheses. -/
theorem seven_minimum :
    IsLeast {s : ℕ | ∃ (rev : Bool) (n B : ℕ),
      let Q := 343*(Nat.fib (6*n+10))^4
      let A := num (if rev then (secondOdd n).reverse else secondOdd n)
      0 < B ∧ B < 7*Q^2 ∧ Nat.gcd B (7*Q^2) = 1 ∧
      (∀ d ∈ partialQuotients (7*Q^2) B, d ≤ 5) ∧
      (B = 7*Q*A + s ∨ B+s = 7*Q*A)} 218 := by
  simp only [same]
  constructor
  · obtain ⟨pos,lt,co,dig⟩ := third_seven
    exact ⟨false,0,_,pos,lt,co,dig,.inl rfl⟩
  · rintro s ⟨rev,n,B,pos,lt,co,dig,o⟩
    exact seven_lower rev n B s ⟨pos,lt,co,dig⟩ o

end ProofAtlas500.Barrier
