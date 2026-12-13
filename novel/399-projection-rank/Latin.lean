import Branching
namespace ProofAtlas500.Trifference.Network.Model
open Finset
open scoped Classical

abbrev Bucket (t : ℕ) := ZMod (2^(t/4))
abbrev Ticket (t : ℕ) := Bucket t × Fin (R t)
abbrev Node (t : ℕ) := Idx t (Ticket t)
variable {t : ℕ}

set_option exponentiation.threshold 2000 in
theorem latin_body (ht : 8 ≤ t) : Nonempty (Body t (Ticket t)) := by
  obtain ⟨A,hc,hd,hs⟩ := scaled_supply (m := 1000) (d := 430) (k := 125)
    (show 0 < t by omega) (by decide) (by decide)
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.pow_pos (by decide : 0 < 2)).trans_le hs)
  have hk : Fintype.card (Key t (Ticket t)) < 2^(125*t) := by
    simp only [Key,Tag,Ticket,Bucket,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,ZMod.card,R]
    have e : 2^(N t/25)+1 ≤ 2^(N t/25+1) := by
      rw [pow_succ]
      have := Nat.pow_pos (by decide : 0 < 2) (n := N t/25)
      omega
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold N; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Key t (Ticket t)) (β := ↥(A.erase p))
    (by rw [Fintype.card_coe,card_erase_of_mem hp]; omega)
  exact ⟨p,fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),
    fun i => (mem_erase.mp (e i).property).1,A,hp,
    fun i => (mem_erase.mp (e i).property).2,hc,hd⟩

variable (B : Body t (Ticket t)) {i j k : Node t}

def idB (i : Node t) := i.2.2.1
def line (i j k : Node t) := idB i + idB j + idB k = 0

theorem cycle {i j k : Node t} (e : line i j k) : line j k i := by
  unfold line at *
  rw [add_comm _ (idB i),← add_assoc,e]

noncomputable def charge (x : Word (N t)) : Bucket t :=
  if h : ∃ i, word B i = x then idB h.choose else 0

@[simp] theorem charge_word (i : Node t) : charge B (word B i) = idB i := by
  unfold charge
  split
  next h => rw [inj B h.choose_spec]
  next h => exact False.elim (h ⟨i,rfl⟩)

noncomputable def latin : Family (N t) :=
  (teams B).filter fun D => ∑ x ∈ D, charge B x = 0

theorem sublatin : latin B ⊆ teams B := filter_subset ..

theorem latin_iff :
    Realizes (latin B) (word B i) (word B j) (word B k) ↔
      cross i.1 j.1 k.1 ∧ line i j k := by
  constructor
  · rintro ⟨a,b,c,D,hd,hx,hy,hz⟩
    obtain ⟨hD,sum⟩ := mem_filter.mp hd
    obtain ⟨u,v,w,ha,hb,hc,g⟩ := decode B ⟨a,b,c,D,hD,hx,hy,hz⟩
    have := inj B ha
    have := inj B hb
    have := inj B hc
    subst u v w
    have he : ({word B i,word B j,word B k} : Finset _) = D := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
      rw [(mem_filter.mp hD).2.1]
      simp [a,b,c]
    rw [← he] at sum
    exact ⟨g,by simpa [line,a,b,c,add_assoc] using sum⟩
  rintro ⟨g,l⟩
  obtain ⟨a,b,c,D,hD,hx,hy,hz⟩ := realize B g
  have he : ({word B i,word B j,word B k} : Finset _) = D := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    rw [(mem_filter.mp hD).2.1]
    simp [a,b,c]
  refine ⟨a,b,c,D,mem_filter.mpr ⟨hD,?_⟩,hx,hy,hz⟩
  rw [← he]
  simpa [line,a,b,c,add_assoc] using l

theorem from_latin {x y z} (h : Realizes (latin B) x y z) :
    ∃ i j k : Node t, x = word B i ∧ y = word B j ∧ z = word B k ∧
      cross i.1 j.1 k.1 ∧ line i j k := by
  obtain ⟨a,b,c,D,hd,hx,hy,hz⟩ := h
  obtain ⟨i,j,k,rfl,rfl,rfl,_⟩ := decode B ⟨a,b,c,D,sublatin B hd,hx,hy,hz⟩
  exact ⟨i,j,k,rfl,rfl,rfl,(latin_iff B).mp ⟨a,b,c,D,hd,hx,hy,hz⟩⟩

noncomputable def cell (i : Node t) := univ.image fun r : Fin (R t) =>
  word B (i.1,i.2.1,idB i,r)

theorem cell_size (i : Node t) : (cell B i).card = R t := by
  unfold cell
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  exact fun _ _ e => congrArg (fun u : Node t => u.2.2.2) (inj B e)

theorem cell_eq (h : cross i.1 j.1 k.1) (l : line i j k) :
    choices (code B) (latin B) (word B i) (word B j) (word B k) = cell B k := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hr,e⟩ := mem_filter.mp hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    obtain ⟨g,m⟩ := (latin_iff B).mp hr
    have key := (same_tag B g h).mp e
    have d : idB k = idB w := add_left_cancel (l.trans m.symm)
    have aux : ∀ a b c d : Fin 3, cross a b c → cross a b d → c = d := by
      unfold cross; decide
    exact mem_image.mpr ⟨w.2.2.2,mem_univ _,congrArg (word B)
      (Prod.ext (aux _ _ _ _ h g) (Prod.ext key.symm (Prod.ext d rfl)))⟩
  intro hz
  obtain ⟨r,_,rfl⟩ := mem_image.mp hz
  let w : Node t := (k.1,k.2.1,idB k,r)
  have g : cross i.1 j.1 w.1 := h
  exact mem_filter.mpr ⟨mem_code ..,(latin_iff B).mpr ⟨g,l⟩,(same_tag B g h).mpr rfl⟩

theorem pool_eq (h : cross i.1 j.1 k.1) (l : line i j k) :
    pool (code B) (latin B) (word B i) (word B j) (word B k) =
      cell B k ∪ cell B i ∪ cell B j := by
  rw [pool,cell_eq B h l,cell_eq B ⟨h.2.2,h.1.symm,h.2.1.symm⟩ (cycle l),
    cell_eq B ⟨h.2.1.symm,h.2.2.symm,h.1⟩ (cycle (cycle l))]

theorem stable {a b c} (hr : Realizes (latin B) a b c) :
    (choices (code B) (latin B) a b c).card = R t ∧
    ∀ w ∈ choices (code B) (latin B) a b c,
      pool (code B) (latin B) a b w = pool (code B) (latin B) a b c := by
  obtain ⟨i,j,k,rfl,rfl,rfl,h,l⟩ := from_latin B hr
  rw [cell_eq B h l,cell_size,pool_eq B h l]
  refine ⟨rfl,?_⟩
  intro w hw
  obtain ⟨r,_,rfl⟩ := mem_image.mp hw
  exact pool_eq B (k := (k.1,k.2.1,idB k,r)) h l

end ProofAtlas500.Trifference.Network.Model
