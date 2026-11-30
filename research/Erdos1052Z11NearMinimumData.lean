import Erdos1052Z11NearFourBounds

namespace OMA.Erdos1052Z11NearMinimumData

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

/-- A uniform upper cutoff for the least prime outside the enlarged close-prime core. -/
def closeMinimumLimit (c : ℕ) : ℕ :=
  if c = 25364273089539473407 then 41 * 10 ^ 20 else 15 * 10 ^ 20

theorem close_minimum_limit_range {c : ℕ} (hc : c ∈ closePrimes) :
    1149339649797187947662 ≤ closeMinimumLimit c ∧ closeMinimumLimit c ≤ 41 * 10 ^ 20 :=
  (by decide +kernel : ∀ c ∈ closePrimes, 1149339649797187947662 ≤ closeMinimumLimit c ∧
    closeMinimumLimit c ≤ 41 * 10 ^ 20) c hc

end OMA.Erdos1052Z11NearMinimumData
