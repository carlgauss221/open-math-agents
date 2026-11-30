import Erdos1052Z11NearSophieCofactorGridData

namespace OMA.Erdos1052Z11NearSophieCofactorGrid

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 7300

open private checkChunk from Erdos1052Z11NearSophieCofactorGridData

private theorem chunk_896 : checkChunk 896 64 = true := by
  decide +kernel

private theorem chunk_960 : checkChunk 960 64 = true := by
  decide +kernel

private theorem chunk_1024 : checkChunk 1024 64 = true := by
  decide +kernel

private theorem chunk_1088 : checkChunk 1088 64 = true := by
  decide +kernel

private theorem chunk_1152 : checkChunk 1152 64 = true := by
  decide +kernel

private theorem chunk_1216 : checkChunk 1216 64 = true := by
  decide +kernel

private theorem chunk_1280 : checkChunk 1280 64 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSophieCofactorGrid
