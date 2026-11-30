import Erdos1052Z11NearSophieCofactorGridData

namespace OMA.Erdos1052Z11NearSophieCofactorGrid

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 7300

open private checkChunk from Erdos1052Z11NearSophieCofactorGridData

private theorem chunk_0 : checkChunk 0 64 = true := by
  decide +kernel

private theorem chunk_64 : checkChunk 64 64 = true := by
  decide +kernel

private theorem chunk_128 : checkChunk 128 64 = true := by
  decide +kernel

private theorem chunk_192 : checkChunk 192 64 = true := by
  decide +kernel

private theorem chunk_256 : checkChunk 256 64 = true := by
  decide +kernel

private theorem chunk_320 : checkChunk 320 64 = true := by
  decide +kernel

private theorem chunk_384 : checkChunk 384 64 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSophieCofactorGrid
