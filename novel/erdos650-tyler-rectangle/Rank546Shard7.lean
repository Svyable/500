import Rank546ShardsReplay

namespace Tyler650.Rank546Coverage

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t004 : (thirdOutputs ⟨4,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t008 : (thirdOutputs ⟨8,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t010 : (thirdOutputs ⟨10,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t017 : (thirdOutputs ⟨17,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t023 : (thirdOutputs ⟨23,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t029 : (thirdOutputs ⟨29,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t048 : (thirdOutputs ⟨48,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t049 : (thirdOutputs ⟨49,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t050 : (thirdOutputs ⟨50,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t087 : (thirdOutputs ⟨87,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

#print axioms t004
#print axioms t008
#print axioms t010
#print axioms t017
#print axioms t023
#print axioms t029
#print axioms t048
#print axioms t049
#print axioms t050
#print axioms t087
end Tyler650.Rank546Coverage
