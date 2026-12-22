module
public import Aggregate709
@[expose] public section
namespace Erdos709.Pruned
open Finset
private abbrev Mark := (ℕ × ℕ) × ℕ
private def point (s : ℕ) (m : Mark) :=
  s + (m.1.1 - s % m.1.1) + m.2 * m.1.1

private theorem hit {s k M d i : ℕ} (hd : 0 < d) (le : d ≤ M) (hi : i < k) (t : ℕ) :
    s < point s ((d,t),i) ∧ point s ((d,t),i) ≤ s+k*M ∧ d ∣ point s ((d,t),i) := by
  have rem := Nat.mod_lt s hd
  have b := Nat.mul_le_mul hi le
  rw [Nat.succ_mul] at b
  simp only [point]
  refine ⟨by omega,by omega,⟨s/d+1+i,?_⟩⟩
  · have := Nat.mod_add_div s d
    rw [mul_add,mul_add,mul_one,mul_comm d i]
    omega

private def encode (s : ℕ) (p : Mark × Mark) : ℕ × ℕ × ℕ :=
  let u := point s p.1
  let z := stepSize p.2.1
  (p.1.1.1, u+z, u+2*z)


private def endpt (s r : ℕ) (m : Mark) := point s m + r * stepSize m.1
private def good (P : Finset Row) (k s : ℕ) (U : Finset ℕ) :=
  (P ×ˢ range k).filter fun m => endpt s 1 m ∈ U ∧ endpt s 2 m ∈ U
private def paths (P : Finset Row) (k s : ℕ) (U : Finset ℕ) :=
  let G := good P k s U
  (G ×ˢ G).filter fun p => point s p.1 = point s p.2

variable {D U : Finset ℕ} {P : Finset Row} {M k s B : ℕ}
private theorem path_bound (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (sub : P ⊆ D ×ˢ Icc 1 k) (cap : ∀ z, loadAt P z ≤ B) :
    (paths P k s U).card ≤ (k*B) * (triples D U).card := by
  have info (p : Mark × Mark) (hp : p ∈ paths P k s U) :
      ((p.1.1 ∈ P ∧ p.1.2 < k) ∧ (p.2.1 ∈ P ∧ p.2.2 < k)) ∧
      point s p.1 = point s p.2 := by
    simp only [paths,good,mem_filter,mem_product,mem_range] at hp
    exact ⟨⟨hp.1.1.1,hp.1.2.1⟩,hp.2⟩
  have bounds (m : Mark) (hm : m.1 ∈ P ∧ m.2 < k) :
      m.1.1 ∈ D ∧ s < point s m ∧ point s m ≤ s+k*M ∧ m.1.1 ∣ point s m := by
    have a := (mem_product.mp (sub hm.1)).1
    exact ⟨a, hit (hd _ a).1 (hd _ a).2 hm.2 m.1.2⟩
  have maps : ∀ p ∈ paths P k s U, encode s p ∈ triples D U := by
    intro p hp
    obtain ⟨⟨ha,_⟩,eq⟩ := info p hp
    obtain ⟨da,_,_,div⟩ := bounds p.1 ha
    have ends := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨da,mem_product.mpr
      ⟨by simpa only [encode,endpt,one_mul,eq] using ends.1,
       by simpa only [encode,endpt,eq] using ends.2⟩⟩,?_⟩
    simp only [encode]
    rw [show 2*(point s p.1 + stepSize p.2.1) =
      point s p.1 + (point s p.1 + 2*stepSize p.2.1) by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr div).add_right _ |>.trans (by rw [zero_add])
  apply card_le_mul_card_image_of_maps_to maps
  rintro ⟨d,x,w⟩ _
  let F := (paths P k s U).filter fun p => encode s p = (d,x,w)
  have facts (p : Mark × Mark) (hp : p ∈ F) :
      p.1.1.1 = d ∧ p.1.1.2 ∈ Icc 1 k ∧ p.2.1 ∈ P ∧ stepSize p.2.1 = w-x ∧
      point s p.1 = 2*x-w ∧ point s p.2 = 2*x-w := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨⟨ha,hb⟩,eq⟩ := info p h
    simp only [encode,Prod.mk.injEq] at e
    exact ⟨e.1,(mem_product.mp (sub ha.1)).2,hb.1,by omega,by omega,by omega⟩
  have unique (m n : Mark) (hm : m.1 ∈ P) (e : m.1 = n.1)
      (u : point s m = point s n) : m = n := by
    have pos := (hd _ (mem_product.mp (sub hm)).1).1
    unfold point at u
    rw [← e] at u
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel u))
  let Q := P.filter fun p => stepSize p = w-x
  refine (card_le_card_of_injOn (s := F) (t := Icc 1 k ×ˢ Q)
    (fun p => (p.1.1.2,p.2.1)) ?_ ?_).trans ?_
  · intro p hp
    obtain ⟨_,t,h,z,_⟩ := facts p hp
    exact mem_product.mpr ⟨t,mem_filter.mpr ⟨h,z⟩⟩
  · intro p hp q hq eq
    obtain ⟨a,_,b,_,u,v⟩ := facts p hp
    obtain ⟨a',_,_,_,u',v'⟩ := facts q hq
    exact Prod.ext (unique p.1 q.1 (info p (mem_filter.mp hp).1).1.1.1
      (Prod.ext (a.trans a'.symm) (congrArg Prod.fst eq)) (u.trans u'.symm))
      (unique p.2 q.2 b (congrArg Prod.snd eq) (v.trans v'.symm))
  · rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (cap _)


private theorem good_sq (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (sub : P ⊆ D ×ˢ Icc 1 k) (cap : ∀ z, loadAt P z ≤ 1) :
    (good P k s U).card^2 ≤ (neighborhood D s (3*k*M)).card * (k*energy D U) := by
  let G := good P k s U
  have h := Vertical.card_sq_le_image_mul_fiberPairs G (point s)
  have hu : (G.image (point s)).card ≤ (neighborhood D s (3*k*M)).card := by
    apply card_le_card
    intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨a,i⟩ := mem_product.mp (mem_filter.mp hm).1
    have d := (mem_product.mp (sub a)).1
    obtain ⟨lo,hi,dv⟩ := hit (s := s) (hd _ d).1 (hd _ d).2 (mem_range.mp i) m.1.2
    have le : k*M ≤ 3*k*M := Nat.mul_le_mul_right _ (by omega)
    change s < point s m at lo
    change point s m ≤ s+k*M at hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans (Nat.add_le_add_left le s)⟩,_,d,dv⟩
  have b := path_bound (U := U) (s := s) hd sub cap
  rw [mul_one] at b
  exact h.trans (Nat.mul_le_mul hu (b.trans (Nat.mul_le_mul_left _ (triples_le _ _))))

def rich (D : Finset ℕ) (k s M H : ℕ) :=
  (neighborhood D s (3*k*M)).filter fun x => H < deg D k s x

private theorem lost {H r : ℕ} (hr : r ≤ 2)
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M) (sub : P ⊆ D ×ˢ Icc 1 k) :
    ((P ×ˢ range k).filter fun m => endpt s r m ∉ rich D k s M H).card ≤
      (neighborhood D s (3*k*M)).card * (k*H) := by
  let A := (P ×ˢ range k).filter fun m => endpt s r m ∉ rich D k s M H
  let row (m : Mark) := (m.1.1,m.2 + r*m.1.2)
  have info (m : Mark) (h : m ∈ A) : row m ∈ rows D k ∧ mark s (row m) = endpt s r m ∧
      endpt s r m ∈ neighborhood D s (3*k*M) ∧ m.1.2 ∈ Icc 1 k := by
    obtain ⟨a,i⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨d,t⟩ := mem_product.mp (sub a)
    have b := Nat.mul_le_mul hr (mem_Icc.mp t).2
    have hi : (row m).2 < 3*k := by have := mem_range.mp i; unfold row; dsimp; omega
    have e : mark s (row m) = endpt s r m := by
      simp only [mark,row,endpt,point,stepSize]
      ring
    obtain ⟨lo,up,dv⟩ := hit (s := s) (hd _ d).1 (hd _ d).2 hi 1
    rw [← e]
    exact ⟨mem_product.mpr ⟨d,mem_range.mpr hi⟩,rfl,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨lo,up⟩,_,d,dv⟩,t⟩
  let V := (neighborhood D s (3*k*M)).filter fun x => deg D k s x ≤ H
  have maps (m) (h : m ∈ A) : endpt s r m ∈ V := by
    have u := (info m h).2.2.1
    exact mem_filter.mpr ⟨u,le_of_not_gt fun g => (mem_filter.mp h).2 (mem_filter.mpr ⟨u,g⟩)⟩
  refine (card_le_mul_card_image_of_maps_to maps (k*H) ?_).trans ?_
  · intro x hx
    refine (card_le_card_of_injOn (t := Icc 1 k ×ˢ ((rows D k).filter fun p => mark s p = x))
      (fun m => (m.1.2,row m)) ?_ ?_).trans ?_
    · intro m hm
      obtain ⟨a,b⟩ := mem_filter.mp hm
      obtain ⟨u,e,_,t⟩ := info m a
      exact mem_product.mpr ⟨t,mem_filter.mpr ⟨u,e.trans b⟩⟩
    · rintro ⟨⟨a,t⟩,i⟩ _ ⟨⟨b,u⟩,j⟩ _ e
      simp only [row,Prod.mk.injEq] at e ⊢
      grind
    · rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (mem_filter.mp hx).2
  · rw [mul_comm]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)

private theorem reps (D : Finset ℕ) (k : ℕ) :
    ∃ P ⊆ D ×ˢ Icc 1 k, P.card = (products D k).card ∧ ∀ z, loadAt P z ≤ 1 := by
  classical
  have h (z : ℕ) : ∃ p : ℕ × ℕ, z ∈ products D k →
      p ∈ D ×ˢ Icc 1 k ∧ stepSize p = z := by
    by_cases hz : z ∈ products D k
    · obtain ⟨p,hp,e⟩ := mem_image.mp hz
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    · exact ⟨(0,0),fun h => False.elim (hz h)⟩
  choose g hg using h
  refine ⟨(products D k).image g,?_,card_image_of_injOn ?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (hg z hz).1
  · intro x hx y hy e
    exact (hg x hx).2.symm.trans ((congrArg stepSize e).trans (hg y hy).2)
  · intro z
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,rfl⟩ := mem_image.mp c
    exact congrArg g ((hg x hx).2.symm.trans ((b.trans d.symm).trans (hg y hy).2))

theorem survival {C : ℕ} (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (cost : collisions D (12*k) ≤ C*D.card*k)
    (small : (neighborhood D s (3*k*M)).card < D.card) (hk : 0 < k) :
    let U := rich D k s M (k/(4*C))
    (D.card*k^2)^2 ≤ (2*C)^2 * ((neighborhood D s (3*k*M)).card * (k*energy D U)) := by
  intro U
  obtain ⟨P,sub,he,cap⟩ := reps D k
  let n := D.card
  let H := k/(4*C)
  let V := neighborhood D s (3*k*M)
  let G := good P k s U
  have low : n*k ≤ P.card*C := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n*k from Nat.mul_pos (by unfold n; omega) hk)
    calc
      _ = (D.card*k)^2 := by rw [sq]
      _ ≤ _ := short_products D k
      _ ≤ _ := Nat.mul_le_mul_left _ cost
      _ = _ := by rw [he]; unfold n; ring
  let L (r : ℕ) := (P ×ˢ range k).filter fun m => endpt s r m ∉ U
  have missing : P.card*k ≤ G.card + (V.card*(k*H) + V.card*(k*H)) := by
    have sub' : P ×ˢ range k ⊆ G ∪ (L 1 ∪ L 2) := by
      intro m hm
      simp only [G,good,L,mem_union,mem_filter,hm,true_and]
      tauto
    rw [← card_range k,← card_product]
    refine (card_le_card sub').trans ((card_union_le _ _).trans ?_)
    rw [card_range]
    exact Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (lost (by decide) hd sub) (lost (by decide) hd sub))) _
  have keep : n*k^2 ≤ 2*C*G.card := by
    have a : n*k^2 ≤ (G.card + (V.card*(k*H) + V.card*(k*H)))*C := by
      calc
        _ = n*k*k := by ring
        _ ≤ P.card*C*k := Nat.mul_le_mul_right _ low
        _ = P.card*k*C := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ missing
    have b : 4*C*H ≤ k := Nat.mul_div_le _ _
    have e : V.card*k*(4*C*H) ≤ n*k*k := Nat.mul_le_mul (Nat.mul_le_mul_right _ small.le) b
    nlinarith only [a,e]
  refine (Nat.pow_le_pow_left keep 2).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (good_sq hd sub cap)
#print axioms survival
end Erdos709.Pruned
