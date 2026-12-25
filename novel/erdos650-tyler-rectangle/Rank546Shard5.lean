import Rank546ShardsReplay

namespace Tyler650.Rank546Coverage

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t001 : (thirdOutputs ⟨1,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t013 : (thirdOutputs ⟨13,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t030 : (thirdOutputs ⟨30,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t051 : (thirdOutputs ⟨51,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t059 : (thirdOutputs ⟨59,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t226 : (thirdOutputs ⟨226,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

#print axioms t001
#print axioms t013
#print axioms t030
#print axioms t051
#print axioms t059
#print axioms t226
end Tyler650.Rank546Coverage
