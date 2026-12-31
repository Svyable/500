import Rank546ShardsReplay

namespace Tyler650.Rank546Coverage

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t000 : (thirdOutputs ⟨0,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

#print axioms t000
end Tyler650.Rank546Coverage
