import Erdos1052Z11NearExactTwelveSeedWindowProducts

namespace OMA.Erdos1052Z11NearExactTwelveSeedCore

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11NearExactTwelveSeedSmall (binaryCoreFactors elevenCoreFactors)
open OMA.Erdos1052Z11NearExactTwelveSeedWindowProducts
  (binaryWindowProduct elevenWindowProduct binary_seed_dvd_window_product eleven_seed_dvd_window_product)

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

private theorem core_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (∀ p ∈ insert c (coreWith2179742219647188991 b),
      binaryWindowProduct % p = 0 → p ∈ binaryCoreFactors) ∧
    (∀ p ∈ insert c (coreWith2179742219647188991 b),
      elevenWindowProduct % p = 0 → p ∈ elevenCoreFactors) := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

theorem binary_seed_mem_core_factors {b c m p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hm4 : m % 4 = 2) (hmLo : 422 ≤ m) (hmHi : m < 1318)
    (hp : p ∈ insert c (coreWith2179742219647188991 b)) (hd : p ∣ 2 ^ m + 1) :
    p ∈ binaryCoreFactors :=
  (core_checked hb hc).1 p hp
    (Nat.dvd_iff_mod_eq_zero.mp (hd.trans (binary_seed_dvd_window_product hm4 hmLo hmHi)))

theorem eleven_seed_mem_core_factors {b c e p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (he4 : e % 4 = 2) (heLo : 78 ≤ e) (heHi : e < 338)
    (hp : p ∈ insert c (coreWith2179742219647188991 b)) (hd : p ∣ elevenSeed e) :
    p ∈ elevenCoreFactors :=
  (core_checked hb hc).2 p hp
    (Nat.dvd_iff_mod_eq_zero.mp (hd.trans (eleven_seed_dvd_window_product he4 heLo heHi)))

end OMA.Erdos1052Z11NearExactTwelveSeedCore
