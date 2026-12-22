import Init
namespace Patterson.Mirror
set_option maxHeartbeats 8000000

/-- In one block the center, elbow and opposite copy's tip occupy
a,u,t. The root occupies m. All remaining slots are opposite leaves. -/
def Slots (m a u t : Nat) :=
  a<m ∧ u<m ∧ t<m ∧ a≠u ∧ a≠t ∧ u≠t

/-- A positive offset d from the first block to the second.
The two stars include their respective root edges. -/
def Has (m a u t b w v d : Nat) :=
  (a+d≤m ∧ a+d≠b ∧ a+d≠w ∧ a+d≠v) ∨
  (d≤b ∧ a+d≠b ∧ u+d≠b ∧ t+d≠b) ∨
  u+d=m ∨ u+d=v ∨ m+d=w ∨ t+d=w

def Side (m a u t b w v : Nat) :=
  Slots m a u t ∧ ¬ Has m a u t b w v 0 ∧
  ∀ d, 0<d → d≤m → Has m a u t b w v d

def Pair (m a u t b w v : Nat) :=
  Side m a u t b w v ∧ Side m b w v a u t

def Possible (m : Nat) := ∃ a u t b w v, Pair m a u t b w v

-- Target: theorem spectrum (m : Nat) (hm : 5≤m) :
--   Possible m ↔ m=5 ∨ 2∣m ∨ 3∣m

private theorem center {m a u t b w v : Nat} (hm : 6≤m)
    (p : Pair m a u t b w v) : a=0 := by
  obtain ⟨⟨s,z,h⟩,⟨r,y,g⟩⟩ := p
  unfold Slots at s r
  unfold Has at z y h g
  have lo : a=0 ∨ u=0 := by have := h m (by omega) (by omega); omega
  have hi : b=0 ∨ w=0 := by have := g m (by omega) (by omega); omega
  by_cases ha : a=0
  · exact ha
  have hu : u=0 := by omega
  subst u
  rcases hi with hb|hw
  · subst b
    have small : a≤2 := by
      have h1 := h (m-1) (by omega) (by omega)
      have h2 := h (m-2) (by omega) (by omega)
      omega
    have lim : a=1 ∨ v=m-1 := by have := h (m-1) (by omega) (by omega); omega
    have av : a=v ∨ a=w := by omega
    clear z y
    have ga : a=m-w ∨ a+w=t := by
      have := g a (by omega) (by omega)
      omega
    have gt : t=m-w ∨ t<a := by
      have := g t (by omega) (by omega)
      omega
    rcases av with e|e
    · by_cases l : a<w
      · have := h (w-a) (by omega) (by omega)
        omega
      · omega
    · by_cases l : a<v
      · have := h (v-a) (by omega) (by omega)
        omega
      · omega
  · subst w
    have h1 : a=1 ∨ v=m-1 := by
      have := h (m-1) (by omega) (by omega)
      omega
    have g1 : b=1 ∨ t=m-1 := by
      have := g (m-1) (by omega) (by omega)
      omega
    by_cases e : a=b
    · subst b
      have big : 1<a := by
        by_cases l : a<v
        · have := h (v-a) (by omega) (by omega)
          omega
        · omega
      have h2 := h (m-2) (by omega) (by omega)
      have f := h (v-a) (by omega) (by omega)
      omega
    · have av : a=v ∧ b=t := by omega
      rcases Nat.lt_or_gt_of_ne e with l|l
      · have := h (b-a) (by omega) (by omega)
        omega
      · have := g (a-b) (by omega) (by omega)
        omega

/-- Every surviving row, including the free split of a half. -/
def Rows (m u t w v : Nat) :=
  (u=w ∧ m=2*u ∧ t+v=u) ∨ (u=w ∧ m=3*u ∧ t=2*u ∧ v=2*u)

theorem rigidity {m a u t b w v : Nat} (hm : 6≤m)
    (p : Pair m a u t b w v) : a=0 ∧ b=0 ∧ Rows m u t w v := by
  have ha := center hm p
  have hb := center (a:=b) (u:=w) (t:=v) (b:=a) (w:=u) (v:=t) hm ⟨p.2,p.1⟩
  subst a b
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨⟨s,_,h⟩,⟨r,_,g⟩⟩ := p
  unfold Slots at s r
  unfold Has at h g
  have i : u+w=m ∨ u+w=v := by have := h w (by omega) (by omega); omega
  have j : u+w=m ∨ u+w=t := by have := g u (by omega) (by omega); omega
  have k : u+v=m ∨ t+v=w := by have := h v (by omega) (by omega); omega
  have l : w+t=m ∨ t+v=u := by have := g t (by omega) (by omega); omega
  unfold Rows
  omega

private theorem realize {m u t w v : Nat}
    (s : Slots m 0 u t) (r : Slots m 0 w v) (e : Rows m u t w v) :
    Side m 0 u t 0 w v := by
  refine ⟨s,?_,?_⟩
  · unfold Rows at e
    unfold Slots at s r
    unfold Has
    omega
  · intro d hd bd
    unfold Rows at e
    unfold Slots at s r
    unfold Has
    omega

theorem spectrum (m : Nat) (hm : 5≤m) :
    Possible m ↔ m=5 ∨ 2∣m ∨ 3∣m := by
  by_cases eq : m=5
  · subst m
    refine iff_of_true ⟨0,2,1,1,0,3,?_⟩ (Or.inl rfl)
    unfold Pair Side Slots Has
    refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩ <;> intros <;> omega
  constructor
  · rintro ⟨a,u,t,b,w,v,p⟩
    have r := (rigidity (by omega) p).2.2
    unfold Rows at r
    omega
  · rintro (e|⟨k,rfl⟩|⟨k,rfl⟩)
    · contradiction
    · refine ⟨0,k,1,0,k,k-1,?_,?_⟩ <;>
        apply realize <;> first | (unfold Slots; omega) | (unfold Rows; omega)
    · refine ⟨0,k,2*k,0,k,2*k,?_,?_⟩ <;>
        apply realize <;> first | (unfold Slots; omega) | (unfold Rows; omega)

#print axioms rigidity
#print axioms spectrum
end Patterson.Mirror
