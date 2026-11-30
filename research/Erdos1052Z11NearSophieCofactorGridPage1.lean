import Erdos1052Z11NearSophieCofactorGridData

namespace OMA.Erdos1052Z11NearSophieCofactorGrid

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 7300

open private checkChunk from Erdos1052Z11NearSophieCofactorGridData

private theorem chunk_448 : checkChunk 448 64 = true := by
  decide +kernel

private theorem chunk_512 : checkChunk 512 64 = true := by
  decide +kernel

private theorem chunk_576 : checkChunk 576 64 = true := by
  decide +kernel

private theorem chunk_640 : checkChunk 640 64 = true := by
  decide +kernel

private theorem chunk_704 : checkChunk 704 64 = true := by
  decide +kernel

private theorem chunk_768 : checkChunk 768 64 = true := by
  decide +kernel

private theorem chunk_832 : checkChunk 832 64 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSophieCofactorGrid
