module

public import Windows

@[expose] public section

/-!
# Moving error certificates

The six exceptional classes need coefficients growing with the index.
Apply the same prefix to the continued fraction and to a short pair (d,c).
The determinant gives exactly the original error. A trace recurrence
maintains the required congruence every two indices.
-/
namespace ProofAtlas500.Barrier
open ProofAtlas500.Asymmetric ProofAtlas500.Zaremba

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private abbrev G : ℕ := 100000000
private def L (rev : Bool) := if rev then 23626918 else 73744744
private def H (rev : Bool) := if rev then 23626919 else 73744746

private theorem core (rev : Bool) (j : ℕ) :
    let t := act (rest rev (9+j)) (1,0)
    2000 ≤ t.1 ∧ L rev*t.1 ≤ G*t.2 ∧ G*t.2 ≤ H rev*t.1 := by
  cases rev
  · let w := [1,2,1,4,4,2,1,2,1,3] ++ repeatWord [1,2,1,3] 9
    let v := repeatWord [1,2,1,3] j ++ [1,1,1] ++ (firstOdd (9+j)).reverse
    have e : rest false (9+j) = w ++ v := by simp [rest,w,v,repeat_add]
    have m : Entries w 687901164949639 184124370619720 507290962488222 135782048277319 :=
      by constructor <;> rfl
    have valid := rest_valid false (9+j)
    rw [e] at valid
    have pos := positive v (fun d hd => valid d (List.mem_append_right _ hd))
    rw [e,act_append]
    generalize hh : act v (1,0) = u at pos ⊢
    obtain ⟨x,y⟩ := u
    rw [m.apply]
    simp only [G,L,H,Bool.false_eq_true,↓reduceIte] at *
    omega
  · let w := [4,4,3,3,5] ++ repeatWord [4,4] 9
    let v := repeatWord [4,4] j ++ [4,5] ++ [1] ++ fourfold (9+j)
    have e : rest true (9+j) = w ++ v := by simp [rest,w,v,twice,repeat_add]
    have m : Entries w 184172879383917 43477319146474 43514376544816 10272350863099 :=
      by constructor <;> rfl
    have valid := rest_valid true (9+j)
    rw [e] at valid
    have pos := positive v (fun d hd => valid d (List.mem_append_right _ hd))
    rw [e,act_append]
    generalize hh : act v (1,0) = u at pos ⊢
    obtain ⟨x,y⟩ := u
    rw [m.apply]
    simp only [G,L,H,↓reduceIte] at *
    omega

private def delta (p v : ℕ × ℕ) : ℕ :=
  (v.2*p.1 - p.2*v.1) + (p.2*v.1 - v.2*p.1)

private theorem invariant (w : List ℕ) (p v : ℕ × ℕ) :
    delta (act w p) (act w v) = delta p v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [← ih]
    simp only [act]
    generalize act w p = t
    generalize act w v = u
    simp only [delta]
    rw [show u.1*(a*t.1+t.2) = a*t.1*u.1 + t.2*u.1 by ring,
      show t.1*(a*u.1+u.2) = a*t.1*u.1 + u.2*t.1 by ring]
    omega

private theorem mono (w : List ℕ) (hw : Valid 5 w) (x y : ℕ) :
    x ≤ (act w (x,y)).1 := by
  induction w with
  | nil => exact le_rfl
  | cons a v ih =>
    have h := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    exact h.trans ((Nat.le_mul_of_pos_left _ (hw _ List.mem_cons_self).1).trans
      (Nat.le_add_right _ _))

private theorem lead_valid (rev : Bool) (n : ℕ) : Valid 5 (lead rev n) := by
  have h := valid_second n
  have h' : Valid 5 (if rev then secondOdd n else (secondOdd n).reverse) := by
    cases rev
    · exact fun d hd => h d (List.mem_reverse.mp hd)
    · exact h
  rw [split_word] at h'
  exact fun d hd => h' d (List.mem_append_left _ hd)

private theorem ratio (w : List ℕ) {d c D x y : ℕ} (dD : d ≤ D) (cy : c*x ≤ D*y) :
    (act w (d,c)).1*x ≤ D*(act w (x,y)).1 := by
  rw [linear,linear w x y]
  simp only
  linarith only [Nat.mul_le_mul_left (den w*x) dD,
    Nat.mul_le_mul_left (act w (0,1)).1 cy]

private theorem cost {s z e x F D Q : ℕ}
    (xq : x ≤ Q) (scaled : s*z*x ≤ D*Q) (bound : G*e ≤ F*x)
    (hs : 0 < s) (price : 7*F*(D*G+s*F) ≤ s^2*G^2) :
    7*e*(Q*z+e) ≤ s*Q^2 := by
  have first : G*e*(s*z) ≤ F*D*Q := by
    linarith only [Nat.mul_le_mul_right (s*z) bound, Nat.mul_le_mul_left F scaled]
  have second := bound.trans (Nat.mul_le_mul_left _ xq)
  have sq := Nat.mul_le_mul second second
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hs (show 0 < G^2 by decide))
  linarith only [Nat.mul_le_mul_right (G*Q) first, Nat.mul_le_mul_left s sq,
    Nat.mul_le_mul_right (Q^2) price]

private def Moves (s k : ℕ) (t : ℕ × ℕ) : Prop :=
  t.1 = s*(t.1/s) ∧ t.2 % s = k*(t.1/s) % s

private instance (s k : ℕ) (t : ℕ × ℕ) : Decidable (Moves s k t) := by
  unfold Moves
  infer_instance

private theorem travel (rev : Bool) (j s k d c D F : ℕ)
    (hs : 0 < s) (hd : 0 < d) (hdD : d ≤ D) (small : D ≤ 1999)
    (hc : G*c ≤ D*L rev) (hf : F < G)
    (a : G*c ≤ d*L rev + F) (b : d*H rev ≤ G*c+F)
    (price : 7*F*(D*G+s*F) ≤ s^2*G^2)
    (link : Moves s k (act (lead rev (9+j)) (d,c))) :
    Blocked (frac rev (9+j)).1 (frac rev (9+j)).2 s k := by
  have h := core rev j
  unfold frac
  rw [split_word,act_append]
  generalize hh : act (rest rev (9+j)) (1,0) = p at h ⊢
  obtain ⟨x,y⟩ := p
  dsimp only at h
  obtain ⟨hx,lo,hi⟩ := h
  let w := lead rev (9+j)
  have dv := invariant w (x,y) (d,c)
  have l := mono w (lead_valid _ _) d c
  have u := mono w (lead_valid _ _) x y
  have r := ratio w hdD (show c*x ≤ D*y from by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < G by decide)
    linarith only [Nat.mul_le_mul_right x hc,Nat.mul_le_mul_left D lo])
  change Moves s k (act w (d,c)) at link
  generalize eq : act w (d,c) = t at link l r dv
  obtain ⟨sz,g⟩ := t
  generalize eq' : act w (x,y) = v at u r dv
  obtain ⟨Q,R⟩ := v
  dsimp only [Moves] at link
  let z := sz/s
  obtain ⟨es,con⟩ := link
  change sz = s*z at es
  change d ≤ sz at l
  change x ≤ Q at u
  change sz*x ≤ D*Q at r
  rw [es] at l r dv
  have zpos : 0 < z := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at l; omega)
  have zQ : z < Q := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    calc
      z*x ≤ s*z*x := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hs)
      _ ≤ D*Q := r
      _ < x*Q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = Q*x := by ring
  have lower : G*(c*x) ≤ G*(y*d)+F*x := by
    linarith only [Nat.mul_le_mul_right x a,Nat.mul_le_mul_left d lo]
  have upper : G*(y*d) ≤ G*(c*x)+F*x := by
    linarith only [Nat.mul_le_mul_right x b,Nat.mul_le_mul_left d hi]
  have bd : G*err Q R s g z ≤ F*x := by
    change G*(g*Q - s*R*z + (s*R*z-g*Q)) ≤ F*x
    rw [show s*R*z=R*(s*z) by ring]
    change delta (Q,R) (s*z,g) = delta (x,y) (d,c) at dv
    simp only [delta] at dv
    rw [dv, Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  exact ⟨g,z,zpos,zQ,con,Nat.lt_of_mul_lt_mul_left
    (bd.trans_lt ((Nat.mul_lt_mul_of_pos_right hf (by omega : 0 < x)).trans_le
      (Nat.mul_le_mul_left _ u))),cost u r bd hs price⟩


private theorem propagate {s k : ℕ} {t u v : ℕ × ℕ}
    (hs : 0 < s) (a : Moves s k t) (b : Moves s k u)
    (f : t.1 + v.1 = 322*u.1) (g : t.2 + v.2 = 322*u.2) :
    Moves s k v := by
  have dt : s ∣ t.1 := ⟨_,a.1⟩
  have du : s ∣ u.1 := ⟨_,b.1⟩
  have dv : s ∣ v.1 := (Nat.dvd_add_iff_right dt).mpr (f.symm ▸ dvd_mul_of_dvd_right du 322)
  have ev := (Nat.mul_div_cancel' dv).symm
  have sum : t.1/s + v.1/s = 322*(u.1/s) := by
    apply Nat.eq_of_mul_eq_mul_left hs
    rw [mul_add,← a.1,← ev,mul_left_comm s,← b.1,f]
  refine ⟨ev,?_⟩
  apply Nat.ModEq.add_left_cancel (show t.2 ≡ k*(t.1/s) [MOD s] from a.2)
  rw [g,← mul_add,sum,mul_left_comm k]
  exact (show u.2 ≡ k*(u.1/s) [MOD s] from b.2).mul_left 322

private theorem trace (rev : Bool) (v : ℕ × ℕ) (i : ℕ) :
    let t := act (lead rev i) v
    let u := act (lead rev (i+2)) v
    let w := act (lead rev (i+4)) v
    t.1 + w.1 = 322*u.1 ∧ t.2 + w.2 = 322*u.2 := by
  rw [show i+2 = 2+i by omega, show i+4 = 4+i by omega]
  cases rev
  · have a : Entries (repeatWord [1,2,1,3] 2) 269 72 198 53 := by constructor <;> rfl
    have b : Entries (repeatWord [1,2,1,3] 4) 86617 23184 63756 17065 := by constructor <;> rfl
    simp only [lead,Bool.false_eq_true,↓reduceIte,repeat_add,act_append]
    generalize act (repeatWord [1,2,1,3] i) v = s
    obtain ⟨x,y⟩ := s
    simp only [a.apply,b.apply,act]
    constructor <;> ring
  · have a : Entries (repeatWord [4,4] 2) 305 72 72 17 := by constructor <;> rfl
    have b : Entries (repeatWord [4,4] 4) 98209 23184 23184 5473 := by constructor <;> rfl
    simp only [lead,↓reduceIte,repeat_add,act_append]
    generalize act (repeatWord [4,4] i) v = s
    obtain ⟨x,y⟩ := s
    simp only [a.apply,b.apply]
    constructor <;> ring

private theorem period (rev : Bool) (v : ℕ × ℕ) (s k i : ℕ)
    (hs : 0 < s) (a : Moves s k (act (lead rev i) v))
    (b : Moves s k (act (lead rev (i+2)) v)) (j : ℕ) :
    Moves s k (act (lead rev (i+2*j)) v) := by
  suffices h : Moves s k (act (lead rev (i+2*j)) v) ∧
      Moves s k (act (lead rev (i+2*j+2)) v) from h.1
  induction j with
  | zero => exact ⟨a,b⟩
  | succ j ih =>
    rw [show i+2*(j+1) = i+2*j+2 by omega, show i+2*j+2+2 = i+2*j+4 by omega]
    have h := trace rev v (i+2*j)
    exact ⟨ih.2,propagate hs ih.1 ih.2 h.1 h.2⟩

private theorem both (rev : Bool) (v : ℕ × ℕ) (s k : ℕ)
    (hs : 0 < s) (a : Moves s k (act (lead rev 0) v))
    (b : Moves s k (act (lead rev 2) v))
    (c : Moves s k (act (lead rev 1) v))
    (d : Moves s k (act (lead rev 3) v)) (j : ℕ) :
    Moves s k (act (lead rev j) v) := by
  rcases Nat.mod_two_eq_zero_or_one j with h|h
  · simpa only [← h, Nat.mod_add_div] using period rev v s k 0 hs a b (j/2)
  · have r := period rev v s k 1 hs c d (j/2)
    rwa [show 1+2*(j/2) = j by omega] at r

theorem moving_sound (rev : Bool) (j s k : ℕ) (hm : moving rev s k = true) :
    Blocked (frac rev (9+j)).1 (frac rev (9+j)).2 s k := by
  cases rev
  · simp [moving] at hm
    rcases hm with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · apply travel false j 4 3 118 87 119 1880028 <;> try decide
      apply both <;> decide
    · apply travel false j 8 5 84 62 85 5441504 <;> try decide
      apply both <;> decide
    · apply travel false j 8 7 598 441 599 643088 <;> try decide
      apply both <;> decide
    · rcases Nat.mod_two_eq_zero_or_one (9+j) with h|h
      · apply travel false j 12 7 236 174 237 3760056 <;> try decide
        rw [show 9+j = 0+2*((9+j)/2) by omega]
        apply period <;> decide
      · apply travel false j 12 7 168 124 169 10883008 <;> try decide
        rw [show 9+j = 1+2*((9+j)/2) by omega]
        apply period <;> decide
    · rcases Nat.mod_two_eq_zero_or_one (9+j) with h|h
      · apply travel false j 24 1 346 255 347 15682116 <;> try decide
        rw [show 9+j = 0+2*((9+j)/2) by omega]
        apply period <;> decide
      · apply travel false j 24 1 1710 1261 1711 3515660 <;> try decide
        rw [show 9+j = 1+2*((9+j)/2) by omega]
        apply period <;> decide
  · simp [moving] at hm
    obtain ⟨rfl,rfl⟩ := hm
    apply travel true j 2 1 182 43 183 99258 <;> try decide
    apply both <;> decide

end ProofAtlas500.Barrier
