import Erdos1052OddIndexPowerDivisibility
import Erdos1052Z11ElevenSmallFactor
import Erdos1052Z11Core45BinaryIndicesBelow1203
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ElevenIndicesBelow97

open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ElevenSmallFactor (small_eleven_divisor_has_core_factor)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryIndicesBelow1203 (fourteen_exterior_and_binary_ge_2406)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512

-- The entries for 78, 82, ..., 190 are small divisors of 11^e+1.
-- The kernel verifies the divisibilities and coprimality with both cores.
private def witnesses : Array ℕ :=
  #[
  13, 2789, 173, 13, 1693, 29, 13, 410982353, 251857, 13,
  1291321673, 733, 13, 521, 47271776033, 13, 192553, 293, 13, 29,
  21621681589, 13, 4331273, 137, 13, 46993, 29, 13, 212601841
  ]

private def witness (i : ℕ) : ℕ := witnesses[i]?.getD 1

private theorem checked_witnesses :
    ∀ i ∈ Finset.range 29, let d := witness i
      1 < d ∧ d < 25364273089539473407 ∧ ¬ 2 ∣ d ∧ ¬ 11 ∣ d ∧
      d ∣ 11 ^ (2 * (39 + 2 * i)) + 1 ∧
      ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d := by
  decide +kernel

/-- A small factor of an eleven seed with no prime factor in the core excludes the index. -/
theorem core45_eleven_not_dvd_of_witness {n b j d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hd : 1 < d) (hdSmall : d < 25364273089539473407)
    (hd2 : ¬ 2 ∣ d) (hd11 : ¬ 11 ∣ d) (hdSeed : d ∣ 11 ^ (2 * j) + 1)
    (hdNo : ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d) :
    ¬ j ∣ n.factorization 11 := by
  intro hjDvd
  have hdBig := hdSeed.trans (pow_add_one_dvd_of_odd_index he4 hj hjDvd)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p,hpCore,_,hpDvd⟩ :=
    small_eleven_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hd2 hd11 hdBig
  exact hdNo p hpCore hpDvd

/-- No odd index from 39 to 95 divides the exponent of eleven in either core. -/
theorem core45_eleven_excludes_index_interval {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 39 ≤ j) (hjHi : j < 97) :
    ¬ j ∣ n.factorization 11 := by
  have hjMod := Nat.odd_iff.mp hj
  let i := (j - 39) / 2
  have hi : i ∈ Finset.range 29 := Finset.mem_range.mpr (by dsimp [i]; omega)
  have hjEq : 39 + 2 * i = j := by dsimp [i]; omega
  obtain ⟨hd,hdSmall,hd2,hd11,hdSeed,hdNo⟩ := checked_witnesses i hi
  rw [hjEq] at hdSeed
  exact core45_eleven_not_dvd_of_witness h hS hm4 he4 hb hCore hj hd hdSmall hd2 hd11
    hdSeed (hdNo b hb)

/-- The two cores have at least fourteen exteriors and both seed exponents are large. -/
theorem fourteen_exterior_and_seed_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧
      2406 ≤ padicValNat 2 n ∧ 194 ≤ n.factorization 11 := by
  obtain ⟨hCount,hm⟩ := fourteen_exterior_and_binary_ge_2406 h hS hm4 he4 hb hCore
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have heLo := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  refine ⟨hCount,hm,le_of_not_gt fun heHi => ?_⟩
  let j := n.factorization 11 / 2
  have hjOdd : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hjLo : 39 ≤ j := by dsimp [j]; omega
  have hjHi : j < 97 := by dsimp [j]; omega
  have hjDvd : j ∣ n.factorization 11 := ⟨2, by dsimp [j]; omega⟩
  exact core45_eleven_excludes_index_interval h hS hm4 he4 hb hCore hjOdd hjLo hjHi hjDvd

end OMA.Erdos1052Z11Core45ElevenIndicesBelow97
