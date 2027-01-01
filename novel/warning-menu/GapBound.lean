import Warning

/-! A finite bound on the number of labels needed to exceed a one-third
gap. A low-overlap pair gives two attack choices at each site. Fixing them
one at a time derandomizes the two-point exponential moment argument. -/
namespace Warning.Gap

/-- The unnormalized overlap used in the distance comparison. -/
def agreements {n : Nat} {V : Type} [DecidableEq V] (x y : Fin n → V) :=
  (List.finRange n).countP fun i => decide (x i = y i)

def risk {n : Nat} {P V : Type} [DecidableEq V] (m : P → Fin n → V)
    (x : Fin n → V) (p : P) := agreements x (m p)

variable {P I U V : Type}

private def total (l : List P) (f : P → Nat) := (l.map f).sum

private theorem totalAdd (l : List P) (f g : P → Nat) :
    total l (fun r => f r + g r) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem totalBound (l : List P) (f : P → Nat) (c d : Nat)
    (h : ∀ r, f r * c ≤ d) : total l f * c ≤ l.length * d := by
  induction l with
  | nil => simp [total]
  | cons r l ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _ ▸ Nat.add_le_add ih (h r)

private theorem single (l : List P) (f : P → Nat) (r : P) (hr : r ∈ l) :
    f r ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    change f r ≤ f p + total l f
    rcases List.mem_cons.mp hr with e|e
    · subst r; omega
    · have := ih e; omega

private def prod (s : List I) (f : I → Nat) := (s.map f).prod

private theorem step (s : List I) (i : I) (f : I → Nat) :
    prod (i::s) f = f i * prod s f := by simp [prod]

private theorem sameProd (s : List I) (f g : I → Nat) (h : ∀ i ∈ s, f i = g i) :
    prod s f = prod s g := by
  unfold prod
  rw [List.map_congr_left h]

/-- At each site there are two choices, with arbitrary nonnegative
integer weights for each label. Some common choice of all sites has total
product weight at most the average. -/
private theorem chooseSites [DecidableEq I] (l : List P) (s : List I) (hs : s.Nodup)
    (w : P → I → Bool → Nat) (f : P → Nat) :
    ∃ z : I → Bool, 2^s.length * total l (fun r => f r * prod s (fun i => w r i (z i))) ≤
      total l (fun r => f r * prod s (fun i => w r i false + w r i true)) := by
  induction s generalizing f with
  | nil => exact ⟨fun _ => false, by simp [prod]⟩
  | cons i s ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp hs
    obtain ⟨z,hz⟩ := ih nd (fun r => f r * (w r i false + w r i true))
    let a := fun (b : Bool) r => f r * w r i b * prod s (fun j => w r j (z j))
    have hx : 2^s.length * (total l (a false) + total l (a true)) ≤
        total l (fun r => f r * prod (i::s) (fun j => w r j false + w r j true)) := by
      rw [← totalAdd]
      simp only [step, a, ← Nat.add_mul, ← Nat.mul_add, Nat.mul_assoc] at hz ⊢
      exact hz
    obtain ⟨b,hb⟩ : ∃ b, 2 * total l (a b) ≤ total l (a false) + total l (a true) := by
      rcases Nat.le_total (total l (a false)) (total l (a true)) with h|h
      · exact ⟨false, by omega⟩
      · exact ⟨true, by omega⟩
    let y := fun j => if j = i then b else z j
    have eq : (fun r => f r * prod (i::s) (fun j => w r j (y j))) = a b := by
      funext r
      rw [step, sameProd s _ (fun j => w r j (z j)) (by
        intro j hj
        have hn : j ≠ i := fun e => ni (e ▸ hj)
        simp [y, hn])]
      simp [a, y, Nat.mul_assoc]
    refine ⟨y, ?_⟩
    rw [eq, List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) hx

variable [DecidableEq V]

private def hits (s : List I) (x y : I → V) :=
  s.countP (fun i => decide (x i = y i))

private def wt (u v : Nat) (x y : V) := if x = y then u else v

private theorem atom (u v : Nat) (h : u ≤ v) (x y z : V) :
    (wt u v x z + wt u v y z) * (2*v)^((if x = z then 1 else 0) +
      (if y = z then 1 else 0) : Nat) ≤
      (2*v) * (u+v)^((if x = z then 1 else 0) + (if y = z then 1 else 0) : Nat) := by
  by_cases hx : x = z <;> by_cases hy : y = z <;>
    simp [wt,hx,hy, Nat.pow_succ]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    apply Nat.le.intro (k := 2 * (u+d) * d * d)
    grind
  all_goals grind

private theorem productBound (u v : Nat) (h : u ≤ v) (s : List I) (x y z : I → V) :
    prod s (fun i => wt u v (x i) (z i) + wt u v (y i) (z i)) *
        (2*v)^(hits s x z + hits s y z) ≤
      (2*v)^s.length * (u+v)^(hits s x z + hits s y z) := by
  induction s with
  | nil => simp [prod,hits]
  | cons i s ih =>
    have e : hits (i::s) x z + hits (i::s) y z = (hits s x z + hits s y z) +
        ((if x i = z i then 1 else 0) + (if y i = z i then 1 else 0)) := by
      simp only [hits,List.countP_cons,decide_eq_true_eq]
      omega
    rw [step, e, List.length_cons, Nat.pow_succ, Nat.pow_add (2*v), Nat.pow_add (u+v)]
    have k := Nat.mul_le_mul ih (atom u v h (x i) (y i) (z i))
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using k

private theorem weaken {a b c d k m : Nat} (h : a * d^k ≤ b * c^k)
    (hc : 0 < c) (hcd : c ≤ d) (hm : m ≤ k) :
    a * d^m ≤ b * c^m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := t) hc)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcd _)) h

private theorem productLower (u v : Nat) (h : u ≤ v) (s : List I) (x z : I → V)
    (b : Nat) (hb : hits s x z ≤ b) :
    v^s.length * u^b ≤ prod s (fun i => wt u v (x i) (z i)) * v^b := by
  induction s generalizing b with
  | nil =>
    simp only [prod,List.length_nil,List.map_nil,List.prod_nil, Nat.pow_zero, Nat.one_mul]
    exact Nat.pow_le_pow_left h _
  | cons i s ih =>
    rw [step, List.length_cons, Nat.pow_succ]
    by_cases hx : x i = z i
    · simp only [hits, List.countP_cons, decide_eq_true_eq, hx, ite_true] at hb
      cases b with
      | zero => omega
      | succ b =>
        have ht := ih b (Nat.le_of_succ_le_succ hb)
        rw [Nat.pow_succ, Nat.pow_succ, show wt u v (x i) (z i) = u by simp [wt, hx]]
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_right (u*v) ht
    · have ht := ih b (by simpa [hits,hx] using hb)
      rw [show wt u v (x i) (z i) = v by simp [wt,hx]]
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_right v ht

variable {n : Nat} [DecidableEq U]

/-- At a site, three hits contribute three agreeing pairs and two hits
contribute one. Summing gives the key constraint on every third plan. -/
theorem triple (x p q r : Fin n → U) :
    agreements x p + agreements x q + agreements x r ≤
      n + agreements p q + agreements p r + agreements q r := by
  have aux (s : List (Fin n)) :
      hits s x p + hits s x q + hits s x r ≤
        s.length + hits s p q + hits s p r + hits s q r := by
    induction s with
    | nil => simp [hits]
    | cons i s ih =>
      simp only [hits,List.countP_cons,List.length_cons,decide_eq_true_eq] at ih ⊢
      grind
  simpa only [agreements,hits,List.length_finRange] using aux (List.finRange n)

/-- If every plan agrees at least m times in total with two reference
words (counting overlaps twice), a short roster cannot respond cheaply
to every mixture of those words. The words need not be plans. -/
theorem twoWordBound (B : P → Fin n → V) (x y : Fin n → V) {m b : Nat}
    (joint : ∀ r, m ≤ agreements x (B r) + agreements y (B r))
    (respond : ∀ z, ∃ r, risk B z r ≤ b)
    (l : List P) (cover : ∀ r, r ∈ l) (u v : Nat) (huv : u ≤ v) (hv : 0 < v) :
    (2*v)^m * u^b ≤ l.length * (u+v)^m * v^b := by
  let s := List.finRange n
  let pick := fun (i : Fin n) (d : Bool) => if d then y i else x i
  let w := fun r i d => wt u v (pick i d) (B r i)
  let g := fun r => prod s (fun i => w r i false + w r i true)
  obtain ⟨z,hz⟩ := chooseSites l s (List.nodup_finRange n) w (fun _ => 1)
  let f := fun r => prod s (fun i => w r i (z i))
  simp only [Nat.one_mul] at hz
  have av : 2^s.length * total l f ≤ total l g := hz
  have bound : total l g * (2*v)^m ≤ l.length * ((2*v)^s.length * (u+v)^m) := by
    apply totalBound
    intro r
    exact weaken (productBound u v huv s x y (B r)) (by omega) (by omega) (joint r)
  obtain ⟨r,hr⟩ := respond (fun i => pick i (z i))
  have lo : v^s.length * u^b ≤ total l f * v^b := by
    have h : v^s.length * u^b ≤ f r * v^b :=
      productLower u v huv s (fun i => pick i (z i)) (B r) b hr
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (single l f r (cover r)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2*v) (n := s.length) (by omega))
  calc
    (2*v)^s.length * ((2*v)^m * u^b)
        = (2^s.length * (v^s.length * u^b)) * (2*v)^m := by
            rw [Nat.mul_pow 2 v s.length]
            ac_rfl
    _ ≤ (2^s.length * (total l f * v^b)) * (2*v)^m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
    _ = (2^s.length * total l f * (2*v)^m) * v^b := by ac_rfl
    _ ≤ (l.length * ((2*v)^s.length * (u+v)^m)) * v^b :=
        Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ av) bound)
    _ = (2*v)^s.length * (l.length * (u+v)^m * v^b) := by ac_rfl

/-- Exponential moment bound on menu size for any two finite alphabets
with equal labelled distances. The ratio u/v is freely chosen in [0,1].
No symbol counts, distinctness, or enumeration without duplicates are
needed. -/
theorem rosterBound (A : P → Fin n → U) (B : P → Fin n → V) {a b : Nat}
    (same : ∀ p q, agreements (A p) (A q) = agreements (B p) (B q))
    (ha : Sharp (risk A) a) (hb : Sharp (risk B) b)
    (l : List P) (cover : ∀ r, r ∈ l) (u v : Nat) (huv : u ≤ v) (hv : 0 < v) :
    (2*v)^(3*a-(n+b)) * u^b ≤ l.length * (u+v)^(3*a-(n+b)) * v^b := by
  obtain ⟨x,hx⟩ := ha.2
  obtain ⟨p,_⟩ := ha.1 x
  obtain ⟨q,hq⟩ := hb.1 (B p)
  refine twoWordBound B (B p) (B q) ?_ hb.1 l cover u v huv hv
  intro r
  have h := triple x (A p) (A q) (A r)
  simp only [same] at h
  have hp := hx p
  have hq' := hx q
  have hr := hx r
  unfold risk at hp hq hq' hr
  omega

/-- When B can avoid every outage, one extra unit beyond the threshold
3a = n forces at least twice as many plans in the lower bound. -/
theorem zeroCost (A : P → Fin n → U) (B : P → Fin n → V) {a : Nat}
    (same : ∀ p q, agreements (A p) (A q) = agreements (B p) (B q))
    (ha : Sharp (risk A) a) (hb : Sharp (risk B) 0)
    (l : List P) (cover : ∀ r, r ∈ l) : 2^(3*a-n) ≤ l.length := by
  simpa using rosterBound A B same ha hb l cover 0 1 (by decide) (by decide)

/- Bernoulli's inequality in the form 1 - (1-1/D)^k ≤ k/D. -/
private theorem bernoulli (C D k : Nat) (e : D = C+1) :
    D * D^k ≤ D * C^k + k * D^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right C ih
    have g := Nat.mul_le_mul_left (k * D^k) (show C ≤ D by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      D * (D^k * D) = D * D^k * C + D * D^k := by rw [e]; grind
      _ ≤ (D * C^k + k * D^k) * C + D * D^k := Nat.add_le_add_right h _
      _ = D * (C^k * C) + (k * D^k) * C + D * D^k := by grind
      _ ≤ D * (C^k * C) + (k * D^k) * D + D * D^k :=
        Nat.add_le_add_right (Nat.add_le_add_left g _) _
      _ = D * (C^k * C) + (k+1) * (D^k * D) := by grind

/-- With s = 2k+1, the loss (1-1/s²)^k costs at most half of
the improvement from multiplying by (s+1)/s. -/
private theorem ratio (k s C D : Nat) (hs : s = 2*k+1)
    (hc : C = 4*k*(k+1)) (hd : D = s*s) :
    (2*s+1) * D^k ≤ (2*(s+1)) * C^k := by
  have e : D = C+1 := by rw [hd,hc,hs]; grind
  have h := Nat.mul_le_mul_left (2*(s+1)) (bernoulli C D k e)
  have unit : D = (2*(s+1))*k+1 := by rw [hd,hs]; grind
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
  apply Nat.le_of_add_le_add_right (b := (2*(s+1))*(k*D^k))
  calc
    D * ((2*s+1) * D^k) + (2*(s+1)) * (k*D^k)
        ≤ (2*(s+1)) * (D * D^k) := by
          have aux : D * (2*s+1) + (2*(s+1)) * k ≤ (2*(s+1))*D := by
            rw [unit]
            grind
          simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right (D^k) aux
    _ ≤ (2*(s+1)) * (D * C^k + k * D^k) := h
    _ = D * (2*(s+1) * C^k) + (2*(s+1)) * (k*D^k) := by rw [Nat.mul_add]; ac_rfl

private theorem raisePower {a b c d j m : Nat} (h : a * c^j ≤ b * d^j)
    (hcd : c ≤ d) (hm : j ≤ m) :
    a * c^m ≤ b * d^m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hcd _)

/- Choose u = k and v = k+1 in the moment bound. Write s = 2k+1,
C = s²-1 and D = s². After canceling (k+1)^b the inequality is
(s+1)^d C^b ≤ L s^d D^b. -/
private theorem cancelBudget (L b d k s C D : Nat) (hs : s = 2*k+1)
    (hc : C = 4*k*(k+1)) (hd : D = s*s)
    (h : k^b * (2*(k+1))^(2*b+d) ≤ (L*(k+1)^b) * (k+(k+1))^(2*b+d)) :
    (s+1)^d * C^b ≤ (L*s^d) * D^b := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := k+1) (n := b) (by omega))
  have aux : k*((2*(k+1))^2) = C*(k+1) := by rw [hc,Nat.pow_succ,Nat.pow_one]; grind
  rw [Nat.pow_add (2*(k+1)), Nat.pow_add (k+(k+1)), Nat.pow_mul, Nat.pow_mul,
    ← Nat.mul_assoc, ← Nat.mul_pow, aux, Nat.mul_pow C, show k+(k+1) = s by omega,
    show s^2 = D by rw [Nat.pow_succ,Nat.pow_one,hd], show 2*(k+1) = s+1 by omega] at h
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- Any positive linear excess above a one-third gap forces exponentially
many labels. More precisely, when the excess d in 3(a-b) ≥ n+d pays
for b at rate k, every roster has length at least (1+1/(4k+2))^d. -/
theorem exponential (A : P → Fin n → U) (B : P → Fin n → V) {a b : Nat}
    (same : ∀ p q, agreements (A p) (A q) = agreements (B p) (B q))
    (ha : Sharp (risk A) a) (hb : Sharp (risk B) b)
    (l : List P) (cover : ∀ r, r ∈ l) (d k : Nat)
    (excess : n+3*b+d ≤ 3*a) (budget : b ≤ k*d) :
    (4*k+3)^d ≤ l.length * (4*k+2)^d := by
  let s := 2*k+1
  let C := 4*k*(k+1)
  let D := s*s
  have h := rosterBound A B same ha hb l cover k (k+1) (by omega) (by omega)
  rw [Nat.mul_comm _ (k^b), Nat.mul_right_comm l.length] at h
  have h' := weaken h (by omega) (by omega) (m := 2*b+d) (by omega)
  have h'' := cancelBudget _ b d k s C D rfl rfl rfl h'
  have e : D = C+1 := by unfold D C s; grind
  have up := raisePower h'' (by omega) budget
  have lo := Nat.pow_le_pow_left (ratio k s C D rfl rfl rfl) d
  rw [Nat.mul_pow (2*s+1), Nat.mul_pow (2*(s+1)), ← Nat.pow_mul D,
    ← Nat.pow_mul C, Nat.mul_pow 2 (s+1)] at lo
  rw [show 4*k+3 = 2*s+1 by unfold s; omega, show 4*k+2 = 2*s by unfold s; omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := D) (n := k*d) (by omega))
  calc
    _ ≤ (2^d * (s+1)^d) * C^(k*d) := lo
    _ = 2^d * ((s+1)^d * C^(k*d)) := Nat.mul_assoc _ _ _
    _ ≤ 2^d * (l.length * s^d * D^(k*d)) := Nat.mul_le_mul_left _ up
    _ = l.length * (2*s)^d * D^(k*d) := by rw [Nat.mul_pow 2 s]; ac_rfl

set_option exponentiation.threshold 9000 in
/-- A lower bound on the roster of *any* pair attaining the stated loss
contrast at this size, regardless of the particular construction. -/
theorem rosterFloor (A : P → Fin n → U) (B : P → Fin n → V) {a : Nat}
    (same : ∀ p q, agreements (A p) (A q) = agreements (B p) (B q))
    (ha : Sharp (risk A) a) (hb : Sharp (risk B) 0)
    (l : List P) (cover : ∀ r, r ∈ l) (sites : n = 20009) (forced : 9486 ≤ a) :
    2^8449 ≤ l.length := by
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 8449 ≤ 3*a-n)) (zeroCost A B same ha hb l cover)

end Warning.Gap
