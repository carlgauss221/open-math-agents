import Erdos1052Z11NearSophieCofactorGridData

namespace OMA.Erdos1052Z11NearSophieCofactorGrid

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 7300

open private checkChunk from Erdos1052Z11NearSophieCofactorGridData

private theorem chunk_1792 : checkChunk 1792 64 = true := by
  decide +kernel

private theorem chunk_1856 : checkChunk 1856 64 = true := by
  decide +kernel

private theorem chunk_1920 : checkChunk 1920 64 = true := by
  decide +kernel

private theorem chunk_1984 : checkChunk 1984 64 = true := by
  decide +kernel

private theorem chunk_2048 : checkChunk 2048 64 = true := by
  decide +kernel

private theorem chunk_2112 : checkChunk 2112 60 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSophieCofactorGrid
