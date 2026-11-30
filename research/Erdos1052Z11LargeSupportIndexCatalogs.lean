import Erdos1052Z11FiveLargeHalfIndexPairs

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogs

open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (farFiveLargeHalfIndexPairs nearFiveLargeHalfIndexPairs)

/-- Refine a known catalog by a ceiling for the eleven valuation and the
lower relation appropriate to the specified support counts. -/
def restrictHalfIndexPairs (pairs : Finset (ℕ × ℕ)) (elevenLimit : ℕ)
    (binaryLowerIndex : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  pairs.filter fun st => 2 * st.2 < elevenLimit ∧
    15051 * binaryLowerIndex st.1 ≤ 104140 * st.2

def farTwoBinaryOneElevenPairs : Finset (ℕ × ℕ) :=
  restrictHalfIndexPairs farFiveLargeHalfIndexPairs 20284 (fun s => 2 * s - s / 2 - 1800)

def farTwoBinaryTwoElevenPairs : Finset (ℕ × ℕ) :=
  restrictHalfIndexPairs farFiveLargeHalfIndexPairs 30223 (fun s => 2 * s - 1639)

def farThreeBinaryOneElevenPairs : Finset (ℕ × ℕ) :=
  restrictHalfIndexPairs farFiveLargeHalfIndexPairs 19878 (fun s => 2 * s - 1789)

def nearTwoBinaryOneElevenPairs : Finset (ℕ × ℕ) :=
  restrictHalfIndexPairs nearFiveLargeHalfIndexPairs 21034 (fun s => 2 * s - s / 2 - 1870)

def nearTwoBinaryTwoElevenPairs : Finset (ℕ × ℕ) :=
  restrictHalfIndexPairs nearFiveLargeHalfIndexPairs 31337 (fun s => 2 * s - 1709)

def nearThreeBinaryOneElevenPairs : Finset (ℕ × ℕ) :=
  restrictHalfIndexPairs nearFiveLargeHalfIndexPairs 20608 (fun s => 2 * s - 1859)

end OMA.Erdos1052Z11LargeSupportIndexCatalogs
