import Mixed13TableReplay

namespace Tyler650.Mixed13
open Finset

/-- A synthetic thirteenth single cell costs at most one of three candidate
double labels. The two others fall to the certified saturated theorem.
No claim that the synthetic triple is a selected natural-window row is made. -/
theorem extendible_twelve_no_three_double {L M R : Finset ℝ} {E : Finset Cell}
    {e p q r : Cell}
    (hL : L.card=4) (hM : M.card=7) (hR : R.card=4)
    (hE : E⊆L.product R) (h12 : E.card=12)
    (hsums : ∀ z∈E, csum z/2∈M)
    (hdiff : ∀ z∈E, ∀ z'∈E, cdiff z=cdiff z' → z=z')
    (hleft : ∀ a∈L, ∀ b∈M, a<b) (hright : ∀ b∈M, ∀ c∈R, b<c)
    (he : e∈L.product R) (hesum : csum e/2∈M)
    (henew : ∀ z∈E, cdiff e≠cdiff z)
    (hp : p∈L.product R) (hq : q∈L.product R) (hr : r∈L.product R)
    (hp1 : (2*p.1+p.2)/3∈M) (hp2 : (p.1+2*p.2)/3∈M)
    (hq1 : (2*q.1+q.2)/3∈M) (hq2 : (q.1+2*q.2)/3∈M)
    (hr1 : (2*r.1+r.2)/3∈M) (hr2 : (r.1+2*r.2)/3∈M)
    (hpq : cdiff p≠cdiff q) (hpr : cdiff p≠cdiff r) (hqr : cdiff q≠cdiff r)
    (hsteps : ∀ z∈E, 2*cdiff p≠3*cdiff z ∧ 2*cdiff q≠3*cdiff z ∧ 2*cdiff r≠3*cdiff z) : False := by
  classical
  have he' : e∉E := fun h => henew e h rfl
  let F := insert e E
  have hF : F⊆L.product R := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact he
    · exact hE hz
  have h13 : F.card=13 := by simp [F,he',h12]
  have hsumF : ∀ z∈F, csum z/2∈M := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hesum
    · exact hsums z hz
  have hdiffF : ∀ z∈F, ∀ z'∈F, cdiff z=cdiff z' → z=z' := by
    intro z hz z' hz' hh
    rcases mem_insert.mp hz with heq|hzE
    · subst z
      rcases mem_insert.mp hz' with heq'|hzE'
      · exact heq'.symm
      · exact False.elim (henew _ hzE' hh)
    · rcases mem_insert.mp hz' with heq'|hzE'
      · subst z'
        exact False.elim (henew _ hzE hh.symm)
      · exact hdiff z hzE z' hzE' hh
  have run (a b : Cell) (ha : a∈L.product R) (hb : b∈L.product R)
      (ha1 : (2*a.1+a.2)/3∈M) (ha2 : (a.1+2*a.2)/3∈M)
      (hb1 : (2*b.1+b.2)/3∈M) (hb2 : (b.1+2*b.2)/3∈M)
      (hd : cdiff a≠cdiff b) (hae : 2*cdiff a≠3*cdiff e) (hbe : 2*cdiff b≠3*cdiff e)
      (hs : ∀ z∈E, 2*cdiff a≠3*cdiff z ∧ 2*cdiff b≠3*cdiff z) : False := by
    apply saturated_profile_no_two_double pair_table_closed hL hM hR hF h13 hsumF hdiffF
      hleft hright ha hb ha1 ha2 hb1 hb2 hd
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨hae,hbe⟩
    · exact hs z hz
  by_cases hpe : 2*cdiff p=3*cdiff e
  · have hqe : 2*cdiff q≠3*cdiff e := by
      intro hh; apply hpq; linarith
    have hre : 2*cdiff r≠3*cdiff e := by
      intro hh; apply hpr; linarith
    exact run q r hq hr hq1 hq2 hr1 hr2 hqr hqe hre
      (fun z hz => (hsteps z hz).2)
  · by_cases hqe : 2*cdiff q=3*cdiff e
    · have hre : 2*cdiff r≠3*cdiff e := by
        intro hh; apply hqr; linarith
      exact run p r hp hr hp1 hp2 hr1 hr2 hpr hpe hre
        (fun z hz => ⟨(hsteps z hz).1,(hsteps z hz).2.2⟩)
    · exact run p q hp hq hp1 hp2 hq1 hq2 hpq hpe hqe
        (fun z hz => ⟨(hsteps z hz).1,(hsteps z hz).2.1⟩)

/-- A single omitted off-diagonal cell in translated outer sets is extendible.
Its opposite cell supplies its center. If its gap had already occurred, the
two opposite cells would yield duplicate occupied gaps. -/
theorem translate_missing_offdiag_extension {L M R : Finset ℝ} {E : Finset Cell}
    {C a b : ℝ} (hR : R=L.image (fun x => x+C))
    (hE : E⊆L.product R) (ha : a∈L) (hb : b∈L) (hab : a≠b)
    (he : (a,b+C)∉E)
    (hsums : ∀ z∈E, csum z/2∈M)
    (hdiff : ∀ z∈E, ∀ z'∈E, cdiff z=cdiff z' → z=z')
    (hfull : ∀ x∈L, ∀ y∈L, x≠y → (x,y+C)≠(a,b+C) → (x,y+C)∈E) :
    (a,b+C)∈L.product R ∧ csum (a,b+C)/2∈M ∧ ∀ z∈E, cdiff (a,b+C)≠cdiff z := by
  have hop : (b,a+C)∈E := hfull b hb a ha hab.symm (by
    intro h; exact hab (congrArg Prod.fst h).symm)
  refine ⟨mem_product.mpr ⟨ha,?_⟩,?_,?_⟩
  · rw [hR]
    exact mem_image.mpr ⟨b,hb,rfl⟩
  · have h := hsums (b,a+C) hop
    convert h using 1
    unfold csum
    dsimp
    ring
  · intro z hz hd
    have hzL := (mem_product.mp (hE hz)).1
    have hzR := (mem_product.mp (hE hz)).2
    rw [hR] at hzR
    obtain ⟨y,hy,hyz⟩ := mem_image.mp hzR
    have hxne : z.1≠y := by
      intro h
      apply hab
      unfold cdiff at hd
      dsimp at hd
      linarith
    have hzop : (y,z.1+C)≠(a,b+C) := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp at h1 h2
      unfold cdiff at hd
      dsimp at hd
      apply hab
      linarith
    have hzopE := hfull y hy z.1 hzL hxne.symm hzop
    have hsame : cdiff (b,a+C)=cdiff (y,z.1+C) := by
      unfold cdiff at hd ⊢
      dsimp at hd ⊢
      linarith
    have hopEq := hdiff _ hop _ hzopE hsame
    have h1 := congrArg Prod.fst hopEq
    have h2 := congrArg Prod.snd hopEq
    dsimp at h1 h2
    apply he
    have hze : (a,b+C)=z := Prod.ext (by linarith) (by linarith)
    rwa [hze]

#print axioms extendible_twelve_no_three_double
#print axioms translate_missing_offdiag_extension

def NatSingleAt (x : ℝ) (N : ℕ) (Pool : Finset ℕ) (d : ℕ) : Prop :=
  ∃ b∈Pool, d≤b ∧ x+N<(b:ℝ) ∧ (b:ℝ)≤x+2*N ∧
    b-d∈Pool ∧ ((b-d:ℕ):ℝ)≤x+N ∧ b+d∈Pool ∧ x+2*N<((b+d:ℕ):ℝ)
def NatDoubleAt (x : ℝ) (N : ℕ) (Pool : Finset ℕ) (d : ℕ) : Prop :=
  ∃ a∈Pool, ∃ b∈Pool, d∣a ∧ d∣b ∧ a+d=b ∧
    x+N<(a:ℝ) ∧ (b:ℝ)≤x+2*N ∧ (Pool.filter fun m => d∣m).card≤6

/-- Actual natural divisibility WindowAnchor consumer. The inserted triple
only needs to exist in the mark pool; it is not asserted to be selected. -/
theorem nat_window_extendible_twelve_no_three
    {x : ℝ} {N e d1 d2 d3 : ℕ} {S Pool T : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈Pool ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (hL : (Pool.filter fun a : ℕ => (a:ℝ)≤x+N).card=4)
    (hM : (Pool.filter fun b : ℕ => x+N<(b:ℝ) ∧ (b:ℝ)≤x+2*N).card=7)
    (hR : (Pool.filter fun c : ℕ => x+2*N<(c:ℝ)).card=4)
    (h12 : T.card=12) (hsingle : ∀ d∈T, NatSingleAt x N Pool d)
    (he : e∉T) (heSingle : NatSingleAt x N Pool e)
    (hdS1 : d1∈S) (hdS2 : d2∈S) (hdS3 : d3∈S)
    (hD1 : NatDoubleAt x N Pool d1) (hD2 : NatDoubleAt x N Pool d2)
    (hD3 : NatDoubleAt x N Pool d3)
    (h12d : d1≠d2) (h13d : d1≠d3) (h23d : d2≠d3)
    (hd1 : d1∉T) (hd2 : d2∉T) (hd3 : d3∉T) : False := by
  classical
  let T' := insert e T
  have hT' : T'.card=13 := by simp [T',he,h12]
  have hSingle' : ∀ d∈T', NatSingleAt x N Pool d := by
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact heSingle
    · exact hsingle d hd
  have run (a b : ℕ) (ha : a∈S) (hb : b∈S) (hA : NatDoubleAt x N Pool a)
      (hB : NatDoubleAt x N Pool b) (hab : a≠b) (haT : a∉T) (hbT : b∉T)
      (hae : a≠e) (hbe : b≠e) : False := by
    apply nat_window_13_single_two_double_no_profile_closed hx steps marks hL hM hR hT'
      hSingle' ha hb hA hB hab
    · simp [T',hae,haT]
    · simp [T',hbe,hbT]
  by_cases h1 : d1=e
  · exact run d2 d3 hdS2 hdS3 hD2 hD3 h23d hd2 hd3
      (fun h => h12d (h1.trans h.symm)) (fun h => h13d (h1.trans h.symm))
  · by_cases h2 : d2=e
    · exact run d1 d3 hdS1 hdS3 hD1 hD3 h13d hd1 hd3 h1
        (fun h => h23d (h2.trans h.symm))
    · exact run d1 d2 hdS1 hdS2 hD1 hD2 h12d hd1 hd2 h1 h2

#print axioms nat_window_extendible_twelve_no_three
end Tyler650.Mixed13
