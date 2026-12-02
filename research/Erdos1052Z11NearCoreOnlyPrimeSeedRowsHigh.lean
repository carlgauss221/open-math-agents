import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData

open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def check (m : ℕ) : Bool := nearPrimeSeedsCheck (m - 1)

theorem prime_seed_row_16 :
    (primeSeedMultipliers 16).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_18 :
    (primeSeedMultipliers 18).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_20 :
    (primeSeedMultipliers 20).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_22 :
    (primeSeedMultipliers 22).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_24 :
    (primeSeedMultipliers 24).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_26 :
    (primeSeedMultipliers 26).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_28 :
    (primeSeedMultipliers 28).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_30 :
    (primeSeedMultipliers 30).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_32 :
    (primeSeedMultipliers 32).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_34 :
    (primeSeedMultipliers 34).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_36 :
    (primeSeedMultipliers 36).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_38 :
    (primeSeedMultipliers 38).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_40 :
    (primeSeedMultipliers 40).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

theorem prime_seed_row_42 :
    (primeSeedMultipliers 42).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData
