import Bound
import Reverse
set_option maxHeartbeats 0
namespace K21
theorem uniqueAux :
    ∀ W : Nat, ∀ F : List Nat, totalCWt F = W →
      F.Nodup → (∀ m ∈ F, m < 2097152) → No5 F → 0 ∉ F →
      F.length = 2092585 → Copy F := by
  intro W
  induction W using Nat.strongRecOn with
  | _ W ih =>
    intro F hW hnd hlt hno5 h0 len
    by_cases hshift : Shifted F
    · refine ⟨7,by decide,by decide,?_⟩
      intro z vz
      rw [(shifted_bound hnd hlt hshift hno5 h0).2 len]
      simp only [P,List.mem_filter,List.mem_range,wt,K21.W]
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨vz,decide_eq_true h⟩⟩
    · -- extract a violating triple
      have hex : ∃ m, m ∈ F ∧ ∃ i j, i < j ∧ j < 21 ∧
          Nat.testBit m j = true ∧ Nat.testBit m i = false ∧
          swap i j m ∉ F := by
        apply Classical.byContradiction; intro hcon
        apply hshift
        intro m hm i j hij hj16 hbitj hbiti
        apply Classical.byContradiction; intro hnot
        exact hcon ⟨m, hm, i, j, hij, hj16, hbitj, hbiti, hnot⟩
      obtain ⟨m, hmF, i, j, hij, hj16, hbitj, hbiti, hnot⟩ := hex
      have hmov_m : mov i j F m = true :=
        mov_spec.mpr ⟨hbitj, hbiti, hnot⟩
      have hGnd : (F.map (comp i j F)).Nodup :=
        nodup_map_on hnd (fun a ha b hb hab => comp_injOn a b ha hb hab)
      have hGlt : ∀ x ∈ F.map (comp i j F), x < 2097152 := by
        intro x hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        rw [← hy]
        exact comp_lt (by omega) hj16 hlt hyF
      have hGno5 : No5 (F.map (comp i j F)) := no5_comp hij hno5
      have hG0 : 0 ∉ F.map (comp i j F) := by
        intro hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyF)
        exact comp_ne_zero hij hy0 hy
      have hGlen : (F.map (comp i j F)).length = F.length :=
        List.length_map _
      have hwt_lt : totalCWt (F.map (comp i j F)) < totalCWt F := by
        unfold totalCWt
        rw [List.map_map]
        apply sum_lt_sum (m := m)
        · intro x _
          exact cwt_comp_le hij hj16 x
        · exact hmF
        · exact cwt_comp_lt_of_mov hij hj16 hmov_m
      exact unshift hij hj16 hno5 (hlt m hmF) hmF hmov_m
        (ih _ (by omega) _ rfl hGnd hGlt hGno5 hG0 (hGlen.trans len))

theorem e21_5_unique (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 2097152) (hno5 : No5 F) (len : F.length = 2092585) :
    ∃ h, h < 2097152 ∧ pc h = 3 ∧ ∀ x, x < 2097152 →
      (x ∈ F ↔ 5 ≤ pc x + pc (x &&& h)) := by
  by_cases h0 : 0 ∈ F
  · by_cases hex : ∃ k, k < 21 ∧ 2^k ∉ F
    · obtain ⟨k,hk,hBF⟩ := hex
      let B := 2^k
      have hBlt : B < 2097152 := vbit hk
      have hB0 : B ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      have tmp : ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2097152) ∧ No5 G ∧
          0 ∉ G ∧ G.length = F.length ∧ B ∈ G := by
        refine ⟨B :: F.erase 0, ?_, ?_, no5_cons_erase_zero hnd hno5 h0, ?_, ?_, by simp⟩
        · rw [List.nodup_cons]
          exact ⟨fun h => hBF (List.mem_of_mem_erase h),
            List.Nodup.erase 0 hnd⟩
        · intro x hx
          cases List.mem_cons.mp hx with
          | inl h => rw [h]; exact hBlt
          | inr h => exact hlt x (List.mem_of_mem_erase h)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl h => exact hB0 h.symm
          | inr h => exact (hnd.mem_erase_iff.mp h).1 rfl
        · have hlen : (F.erase 0).length = F.length - 1 :=
            List.length_erase_of_mem h0
          have hpos : 0 < F.length := by
            cases F with
            | nil => simp at h0
            | cons a F => simp
          simp only [List.length_cons]
          omega
      obtain ⟨G,gn,gl,go,gz,ge,gb⟩ := tmp
      obtain ⟨h,_,_,shape⟩ := uniqueAux (totalCWt G) G rfl gn gl go gz (ge.trans len)
      have bad := (shape B hBlt).mp gb
      rw [show B = 2^k from rfl,Wbit h hk] at bad
      split at bad <;> omega
    · exfalso
      have hmem : ∀ k, k < 21 → 2^k ∈ F :=
        fun k hk => Classical.byContradiction fun hn => hex ⟨k,hk,hn⟩
      exact hno5 1 2 4 8 16 (hmem 0 (by decide)) (hmem 1 (by decide))
        (hmem 2 (by decide)) (hmem 3 (by decide)) (hmem 4 (by decide))
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact uniqueAux _ F rfl hnd hlt hno5 h0 len

#print axioms e21_5_unique
end K21
