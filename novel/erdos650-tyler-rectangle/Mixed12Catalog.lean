import Mixed12PatternReplay

namespace Tyler650.Mixed12
/-! The labelled coefficient catalogue after the forced-nonzero test.
All orientations are kept. Three extra impossible-positive patterns are
intentionally retained, which simplifies the completeness preflight. -/
def pattern0 : Pattern := ⟨[0,1,5,10],[[0,5,10,15],[1]]⟩
def pattern1 : Pattern := ⟨[0,1,5,15],[[0,5,15,10],[1]]⟩
def pattern2 : Pattern := ⟨[0,1,10,15],[[0,6],[1,11],[10,15,4]]⟩
def pattern3 : Pattern := ⟨[0,1,10,15],[[0,7],[1,14],[10,15,4]]⟩
def pattern4 : Pattern := ⟨[0,1,10,15],[[0,11],[1,6],[10,15,5]]⟩
def pattern5 : Pattern := ⟨[0,1,10,15],[[0,14],[1,7],[10,15,5]]⟩
def pattern6 : Pattern := ⟨[0,1,10,15],[[0,10,15,5],[1]]⟩
def pattern7 : Pattern := ⟨[0,2,5,10],[[0,5,10,15],[2]]⟩
def pattern8 : Pattern := ⟨[0,2,5,15],[[0,13],[2,11],[5,15,10]]⟩
def pattern9 : Pattern := ⟨[0,2,5,15],[[0,5,15,10],[2]]⟩
def pattern10 : Pattern := ⟨[0,2,9,15],[[0,5],[2,11],[9,15,4]]⟩
def pattern11 : Pattern := ⟨[0,2,10,15],[[0,10,15,5],[2]]⟩
def pattern12 : Pattern := ⟨[0,3,5,10],[[0,5,10,15],[3]]⟩
def pattern13 : Pattern := ⟨[0,3,5,15],[[0,5,15,10],[3]]⟩
def pattern14 : Pattern := ⟨[0,3,10,15],[[0,10,15,5],[3]]⟩
def pattern15 : Pattern := ⟨[0,4,5,10],[[0,5,10,15],[4]]⟩
def pattern16 : Pattern := ⟨[0,4,5,15],[[0,5,15,10],[4]]⟩
def pattern17 : Pattern := ⟨[0,4,10,15],[[0,9],[4,14],[10,15,1]]⟩
def pattern18 : Pattern := ⟨[0,4,10,15],[[0,11],[4,13],[10,15,5]]⟩
def pattern19 : Pattern := ⟨[0,4,10,15],[[0,13],[4,11],[10,15,1]]⟩
def pattern20 : Pattern := ⟨[0,4,10,15],[[0,14],[4,9],[10,15,5]]⟩
def pattern21 : Pattern := ⟨[0,4,10,15],[[0,10,15,5],[4]]⟩
def pattern22 : Pattern := ⟨[0,5,6,10],[[0,5,10,15],[6]]⟩
def pattern23 : Pattern := ⟨[0,5,6,15],[[0,5,15,10],[6]]⟩
def pattern24 : Pattern := ⟨[0,5,7,10],[[0,5,10,15],[7]]⟩
def pattern25 : Pattern := ⟨[0,5,7,15],[[0,5,15,10],[7]]⟩
def pattern26 : Pattern := ⟨[0,5,8,10],[[0,5,10,15],[8]]⟩
def pattern27 : Pattern := ⟨[0,5,8,15],[[0,7],[5,15,10],[8,14]]⟩
def pattern28 : Pattern := ⟨[0,5,8,15],[[0,5,15,10],[8]]⟩
def pattern29 : Pattern := ⟨[0,5,9,10],[[0,5,10,15],[9]]⟩
def pattern30 : Pattern := ⟨[0,5,9,15],[[0,5,15,10],[9]]⟩
def pattern31 : Pattern := ⟨[0,5,10,11],[[0,5,10,15],[11]]⟩
def pattern32 : Pattern := ⟨[0,5,10,12],[[0,5,10,15],[12]]⟩
def pattern33 : Pattern := ⟨[0,5,10,13],[[0,5,10,15],[13]]⟩
def pattern34 : Pattern := ⟨[0,5,10,14],[[0,5,10,15],[14]]⟩
def pattern35 : Pattern := ⟨[0,5,10,15],[[0,5,10,15]]⟩
def pattern36 : Pattern := ⟨[0,5,11,15],[[0,5,10],[11,2],[15,4]]⟩
def pattern37 : Pattern := ⟨[0,5,11,15],[[0,5,10],[11,6],[15,1]]⟩
def pattern38 : Pattern := ⟨[0,5,11,15],[[0,5,14],[11,1],[15,6]]⟩
def pattern39 : Pattern := ⟨[0,5,11,15],[[0,5,14],[11,4],[15,2]]⟩
def pattern40 : Pattern := ⟨[0,5,11,15],[[0,5,15,10],[11]]⟩
def pattern41 : Pattern := ⟨[0,5,12,15],[[0,5,15,10],[12]]⟩
def pattern42 : Pattern := ⟨[0,5,13,15],[[0,5,15,10],[13]]⟩
def pattern43 : Pattern := ⟨[0,5,14,15],[[0,5,10],[14,8],[15,1]]⟩
def pattern44 : Pattern := ⟨[0,5,14,15],[[0,5,10],[14,9],[15,4]]⟩
def pattern45 : Pattern := ⟨[0,5,14,15],[[0,5,11],[14,1],[15,8]]⟩
def pattern46 : Pattern := ⟨[0,5,14,15],[[0,5,11],[14,4],[15,9]]⟩
def pattern47 : Pattern := ⟨[0,5,14,15],[[0,5,15,10],[14]]⟩
def pattern48 : Pattern := ⟨[0,6,8,15],[[0,5],[6,15,1],[8,14]]⟩
def pattern49 : Pattern := ⟨[0,6,10,15],[[0,10,15,5],[6]]⟩
def pattern50 : Pattern := ⟨[0,6,11,14],[[0,11,5],[6,1],[14,8]]⟩
def pattern51 : Pattern := ⟨[0,6,13,15],[[0,6,11],[13,4],[15,10]]⟩
def pattern52 : Pattern := ⟨[0,7,9,15],[[0,9,14],[7,1],[15,10]]⟩
def pattern53 : Pattern := ⟨[0,7,10,15],[[0,10,5],[7,1],[15,8]]⟩
def pattern54 : Pattern := ⟨[0,7,10,15],[[0,10,15,5],[7]]⟩
def pattern55 : Pattern := ⟨[0,8,10,15],[[0,10,15,5],[8]]⟩
def pattern56 : Pattern := ⟨[0,9,10,15],[[0,10,15,5],[9]]⟩
def pattern57 : Pattern := ⟨[0,9,11,14],[[0,14,5],[9,4],[11,2]]⟩
def pattern58 : Pattern := ⟨[0,10,11,15],[[0,10,15,5],[11]]⟩
def pattern59 : Pattern := ⟨[0,10,12,15],[[0,10,15,5],[12]]⟩
def pattern60 : Pattern := ⟨[0,10,13,15],[[0,10,5],[13,4],[15,2]]⟩
def pattern61 : Pattern := ⟨[0,10,13,15],[[0,10,15,5],[13]]⟩
def pattern62 : Pattern := ⟨[0,10,14,15],[[0,10,15,5],[14]]⟩
def pattern63 : Pattern := ⟨[1,4,6,15],[[1,15,10],[4,13],[6,11]]⟩
def pattern64 : Pattern := ⟨[1,4,9,15],[[1,7],[4,15,10],[9,14]]⟩
def pattern65 : Pattern := ⟨[1,5,10,15],[[1],[5,10,15,0]]⟩
def pattern66 : Pattern := ⟨[2,5,10,15],[[2],[5,10,15,0]]⟩
def pattern67 : Pattern := ⟨[3,5,10,15],[[3],[5,10,15,0]]⟩
def pattern68 : Pattern := ⟨[4,5,10,15],[[4],[5,10,15,0]]⟩
def pattern69 : Pattern := ⟨[5,6,10,15],[[5,10,15,0],[6]]⟩
def pattern70 : Pattern := ⟨[5,7,10,15],[[5,10,15,0],[7]]⟩
def pattern71 : Pattern := ⟨[5,8,10,15],[[5,10,15,0],[8]]⟩
def pattern72 : Pattern := ⟨[5,9,10,15],[[5,10,15,0],[9]]⟩
def pattern73 : Pattern := ⟨[5,10,11,15],[[5,10,15,0],[11]]⟩
def pattern74 : Pattern := ⟨[5,10,12,15],[[5,10,15,0],[12]]⟩
def pattern75 : Pattern := ⟨[5,10,13,15],[[5,10,15,0],[13]]⟩
def pattern76 : Pattern := ⟨[5,10,14,15],[[5,10,15,0],[14]]⟩
def catalog : List Pattern := [pattern0,pattern1,pattern2,pattern3,pattern4,pattern5,pattern6,pattern7,pattern8,pattern9,pattern10,pattern11,pattern12,pattern13,pattern14,pattern15,pattern16,pattern17,pattern18,pattern19,pattern20,pattern21,pattern22,pattern23,pattern24,pattern25,pattern26,pattern27,pattern28,pattern29,pattern30,pattern31,pattern32,pattern33,pattern34,pattern35,pattern36,pattern37,pattern38,pattern39,pattern40,pattern41,pattern42,pattern43,pattern44,pattern45,pattern46,pattern47,pattern48,pattern49,pattern50,pattern51,pattern52,pattern53,pattern54,pattern55,pattern56,pattern57,pattern58,pattern59,pattern60,pattern61,pattern62,pattern63,pattern64,pattern65,pattern66,pattern67,pattern68,pattern69,pattern70,pattern71,pattern72,pattern73,pattern74,pattern75,pattern76]
def hardCatalog : List Pattern := [pattern2,pattern3,pattern4,pattern5,pattern8,pattern10,pattern17,pattern18,pattern19,pattern20,pattern27,pattern35,pattern36,pattern37,pattern38,pattern39,pattern43,pattern44,pattern45,pattern46,pattern48,pattern50,pattern51,pattern52,pattern53,pattern57,pattern60,pattern63,pattern64]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem catalog_partition :
    ∀ P∈catalog, extendible P=true ∨ P∈hardCatalog := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilot_translate_no_triple : tripleBad pattern35=true := by
  decide +kernel

#print axioms catalog_partition
#print axioms pilot_translate_no_triple
end Tyler650.Mixed12
