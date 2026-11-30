import Erdos1052Z11NearSophieCofactorGridData

namespace OMA.Erdos1052Z11NearSophieCofactorGrid

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 7300

open private checkChunk from Erdos1052Z11NearSophieCofactorGridData

private theorem chunk_1344 : checkChunk 1344 64 = true := by
  decide +kernel

private theorem chunk_1408 : checkChunk 1408 64 = true := by
  decide +kernel

private theorem chunk_1472 : checkChunk 1472 64 = true := by
  decide +kernel

private theorem chunk_1536 : checkChunk 1536 64 = true := by
  decide +kernel

private theorem chunk_1600 : checkChunk 1600 64 = true := by
  decide +kernel

private theorem chunk_1664 : checkChunk 1664 64 = true := by
  decide +kernel

private theorem chunk_1728 : checkChunk 1728 64 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSophieCofactorGrid
