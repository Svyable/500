/- Copyright (c) 2026 Svyable. Released under Apache-2.0. -/
import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KleitmanLocalStability

def pc (m : Nat) : Nat :=
  ((List.range 16).filter (fun k => Nat.testBit m k)).length

def wt (m : Nat) : Nat := pc m + pc (m &&& 7)

def P : List Nat := (List.range 65536).filter (fun m => decide (4 ≤ wt m))

def Disj (a b : Nat) : Prop := a &&& b = 0

def No5 (F : List Nat) : Prop :=
  ∀ a b c d e, a ∈ F → b ∈ F → c ∈ F → d ∈ F → e ∈ F →
    Disj a b → Disj a c → Disj a d → Disj a e →
    Disj b c → Disj b d → Disj b e →
    Disj c d → Disj c e → Disj d e →
    a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e → False

def rowGood (b : Nat) (row : List Nat) : Bool :=
  match row with
  | [u,v,w,z] =>
    decide (b &&& u = 0 ∧ b &&& v = 0 ∧ b &&& w = 0 ∧ b &&& z = 0 ∧
      u &&& v = 0 ∧ u &&& w = 0 ∧ u &&& z = 0 ∧ v &&& w = 0 ∧
      v &&& z = 0 ∧ w &&& z = 0 ∧
      b ≠ u ∧ b ≠ v ∧ b ≠ w ∧ b ≠ z ∧
      u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z)
  | _ => false

def rowsA : List (List Nat) := [[16449,6,13568,35456],[4354,5,19072,42048],[2116,3,9856,53504],[193,16898,2308,46080],[8257,49154,2564,5504],[2177,5122,49156,9024],[2561,33026,9220,20672],[577,1282,10244,53376],[34817,8450,4164,18048],[769,16450,6148,42112],[4353,3074,644,57408],[10241,1090,16644,37504],[8705,386,5124,51264],[9217,2306,4612,49344],[16513,578,4356,44032],[1281,16514,12292,35392],[20481,8706,34820,1472],[36865,2114,24580,1920],[8449,6146,17412,33472],[641,24578,1092,39168],[4225,32834,8452,19968],[3073,40962,4228,17216],[4609,18434,1284,41152],[24577,32898,580,7424],[33025,8322,18436,5696],[8321,16642,3076,37440],[40961,4226,16900,3392],[33793,2178,16452,13056],[33281,322,1156,30720],[2305,1154,36868,25152],[1089,36866,8324,19200],[16641,10242,1540,37056],[385,4162,33284,27648],[2113,33794,388,29184],[17409,194,33028,14848],[1153,4610,32836,26880],[18433,770,8260,38016],[32897,1538,20484,10560],[49153,8258,2180,5888],[1537,34818,16516,12608],[6145,33282,196,25856],[321,20482,8708,35968],[12289,642,324,52224],[16897,12290,33796,2496],[4161,17410,32900,11008],[32833,9218,772,22656],[5121,2562,40964,16832]]
def rowsB : List (List Nat) := [[6,1136,2944,61440],[2066,40964,5888,16608],[17410,8452,6784,32880],[36866,8708,3456,16496],[162,24580,7680,33104],[16898,5124,10560,32944],[2114,49156,5760,8496],[386,580,30720,33840],[32786,100,15360,17280],[8226,33284,7424,16592],[33794,16644,6720,8368],[2306,52,29696,33472],[32802,148,14848,17728],[530,36868,11392,16736],[578,2084,28928,33936],[32834,20484,3616,8592],[8450,4132,19968,32976],[33282,4116,11328,16800],[18434,8228,5696,33168],[546,17412,14352,33216],[770,12292,19472,32992],[194,1060,29184,35088],[5122,276,26752,33376],[12290,32804,3712,16720],[274,644,28736,35872],[33026,196,14368,17936],[16402,33028,7296,8800],[16514,1044,14400,33568],[1154,16420,14592,33360],[2082,9220,20800,33424],[82,16516,13824,35104],[4226,2068,26112,33120],[1282,2116,28800,33328],[1538,84,28704,35200],[2178,8260,22016,33072],[1090,6148,25104,33184],[34818,324,13440,16944],[322,32788,14464,17952],[1042,164,27136,37184],[1058,18436,12480,33552],[24578,4228,3120,33600],[6146,292,25216,33872],[16642,3076,12368,33440],[16450,32900,7200,8976],[16418,772,13376,34960],[4162,1284,24736,35344],[4610,10244,16784,33888],[8706,1156,20768,34896],[40962,1540,6464,16560],[642,34820,12608,17456],[32898,16900,7184,8544],[2562,16404,12576,33984],[20482,32836,3600,8608],[49154,4356,3264,8752],[8322,4164,18976,34064],[146,548,26880,37952],[3074,16452,12336,33664],[4130,1092,24848,35456],[290,2564,25728,36944],[10242,532,20672,34080],[4114,2308,25152,33952],[50,8324,23040,34112],[9218,4612,16832,34864],[8210,2180,20576,34560],[98,33796,13056,18576],[8258,388,22560,34320],[4354,8212,18624,34336]]

theorem row_hit (F : List Nat) (b : Nat) (hb : b ∈ F) (hno : No5 F)
    (r : List Nat) (h : rowGood b r = true) : ∃ m ∈ r, m ∉ F := by
  cases r with
  | nil => simp [rowGood] at h
  | cons u t =>
    cases t with
    | nil => simp [rowGood] at h
    | cons v t =>
      cases t with
      | nil => simp [rowGood] at h
      | cons w t =>
        cases t with
        | nil => simp [rowGood] at h
        | cons z t =>
          cases t with
          | cons x xs => simp [rowGood] at h
          | nil =>
            simp only [rowGood, decide_eq_true_eq] at h
            rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩
            by_cases hu : u ∈ F
            · by_cases hv : v ∈ F
              · by_cases hw : w ∈ F
                · by_cases hz : z ∈ F
                  · exact False.elim (hno b u v w z hb hu hv hw hz
                      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
                      h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
                  · exact ⟨z, by simp, hz⟩
                · exact ⟨w, by simp, hw⟩
              · exact ⟨v, by simp, hv⟩
            · exact ⟨u, by simp, hu⟩

theorem choose_missing (F : List Nat) (rs : List (List Nat))
    (hflat : rs.flatten.Nodup)
    (hhit : ∀ r ∈ rs, ∃ m ∈ r, m ∉ F) :
    ∃ D : List Nat, D.Nodup ∧ D.length = rs.length ∧
      ∀ m ∈ D, m ∈ rs.flatten ∧ m ∉ F := by
  induction rs with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons r rs ih =>
    obtain ⟨x,hxr,hxF⟩ := hhit r (by simp)
    have ha : (r ++ rs.flatten).Nodup := hflat
    have ht : rs.flatten.Nodup := (List.nodup_append.mp ha).2.1
    have hcross := (List.nodup_append.mp ha).2.2
    obtain ⟨D,hD,hlen,hmem⟩ := ih ht (fun q hq => hhit q (by simp [hq]))
    have hx : x ∉ D := by
      intro hx
      exact hcross x hxr x (hmem x hx).1 rfl
    refine ⟨x::D, List.nodup_cons.mpr ⟨hx,hD⟩, by simp [hlen], ?_⟩
    intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨by simp [hxr],hxF⟩
    · exact ⟨by simp [(hmem m hm).1],(hmem m hm).2⟩

theorem packet_bound (F : List Nat) (b : Nat) (hb : b ∈ F) (hno : No5 F)
    (rs : List (List Nat)) (hflat : rs.flatten.Nodup)
    (hgood : rs.all (rowGood b) = true)
    (hweights : rs.flatten.all (fun m => decide (m < 65536 ∧ 4 ≤ wt m)) = true) :
    rs.length ≤ (P.filter (fun m => decide (m ∉ F))).length := by
  obtain ⟨D,hD,hlen,hm⟩ := choose_missing F rs hflat
    (fun r hr => row_hit F b hb hno r ((List.all_eq_true).mp hgood r hr))
  rw [← hlen]
  apply List.Nodup.length_le_of_subset hD
  intro m hmD
  obtain ⟨hrow,hn⟩ := hm m hmD
  have hw := of_decide_eq_true ((List.all_eq_true).mp hweights m hrow)
  simp [P, hw.1, hw.2, hn]

theorem ordinary_triple (F : List Nat) (hb : 56 ∈ F) (hno : No5 F) :
    47 ≤ (P.filter (fun m => decide (m ∉ F))).length := by
  have h := packet_bound F 56 hb hno rowsA (by decide) (by decide) (by decide)
  exact h

theorem heavy_ordinary (F : List Nat) (hb : 9 ∈ F) (hno : No5 F) :
    67 ≤ (P.filter (fun m => decide (m ∉ F))).length := by
  have h := packet_bound F 9 hb hno rowsB (by decide) (by decide) (by decide)
  exact h

#print axioms ordinary_triple
#print axioms heavy_ordinary
#print axioms packet_bound
end KleitmanLocalStability

