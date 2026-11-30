import Erdos1052Z11BinarySmallFactorExclusions
import Erdos1052Z11BinaryIndexSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySmallIndexCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (small_binary_divisor_has_core_factor)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

-- Witnesses for the odd half-indices 285, 287, ..., 591. The values were
-- collected from the accepted binary divisor sieves and checked for both cores.
private def binaryWitnesses : Array ℕ :=
  #[
  13, 29, 137, 13, 22396921, 41, 13, 53, 29, 13,
  41, 1229, 13, 6221, 42569, 13, 344759057, 397, 13, 137,
  41, 13, 29, 589181, 13, 41, 2549069, 13, 397, 29,
  13, 2777, 8377, 13, 541028249071570661, 41, 13, 585889, 229, 13,
  41, 92525303484856757, 13, 29, 1493, 13, 53, 4549, 13, 4597,
  29, 13, 17117, 137, 13, 41, 25409, 13, 3209, 53,
  13, 149, 1637, 13, 29, 41, 13, 53633, 31142213, 13,
  41, 29, 13, 91373, 1733, 13, 229, 695377, 13, 773339215189,
  41, 13, 3593, 397, 13, 29, 71293, 13, 14753, 16694937341,
  13, 252181, 29, 13, 173, 41, 13, 39557737, 53, 13,
  41, 1949, 13, 3929, 137, 13, 29, 1997, 13, 6037,
  41, 13, 4073, 29, 13, 41, 397, 13, 16673, 8369,
  13, 137, 277, 13, 53, 41, 13, 29, 1281089, 13,
  41, 45232564075409, 13, 229, 29, 13, 91441702997, 53, 13, 51797,
  41, 13, 257189, 5536417, 13, 41, 2309, 13, 29, 397,
  13, 35221, 229, 13
  ]

private def binaryWitness (i : ℕ) : ℕ := binaryWitnesses[i]?.getD 1

private abbrev witnessValid (i : ℕ) : Prop :=
  let d := binaryWitness i
  1 < d ∧ d < 25364273089539473407 ∧ d ∣ 2 ^ (2 * (285 + 2 * i)) + 1 ∧
    ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d

private theorem checked_first : ∀ i ∈ Finset.range 50, witnessValid i := by
  decide +kernel

private theorem checked_middle : ∀ i ∈ Finset.range 50, witnessValid (50 + i) := by
  decide +kernel

private theorem checked_last : ∀ i ∈ Finset.range 54, witnessValid (100 + i) := by
  decide +kernel

private theorem checked_witness {i : ℕ} (hi : i < 154) : witnessValid i := by
  by_cases h : i < 50
  · exact checked_first i (Finset.mem_range.mpr h)
  by_cases h' : i < 100
  · have hEq : i = 50 + (i - 50) := by omega
    exact hEq ▸ checked_middle (i - 50) (Finset.mem_range.mpr (by omega))
  · have hEq : i = 100 + (i - 100) := by omega
    exact hEq ▸ checked_last (i - 100) (Finset.mem_range.mpr (by omega))

/-- The small seed factor tests exclude every odd index from 285 to 591. -/
theorem core45_binary_not_dvd_of_small_index {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 285 ≤ j) (hjHi : j < 593) :
    ¬ j ∣ padicValNat 2 n := by
  intro hjDvd
  have hjMod := Nat.odd_iff.mp hj
  let i := (j - 285) / 2
  have hi : i < 154 := by dsimp [i]; omega
  have hjEq : 285 + 2 * i = j := by dsimp [i]; omega
  obtain ⟨hd, hdSmall, hdPow, hdNo⟩ := checked_witness hi
  rw [hjEq] at hdPow
  have hdSeed := hdPow.trans (binary_seed_dvd_of_odd_index hm4 hj hjDvd)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p,hpCore,_,hpDvd⟩ :=
    small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hdSeed
  exact hdNo b hb p hpCore hpDvd

end OMA.Erdos1052Z11BinarySmallIndexCases
