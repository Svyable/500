import Rank546ShardsReplay

namespace Tyler650.Rank546Coverage

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t007 : (thirdOutputs ⟨7,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t022 : (thirdOutputs ⟨22,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t052 : (thirdOutputs ⟨52,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

#print axioms t007
#print axioms t022
#print axioms t052
end Tyler650.Rank546Coverage
