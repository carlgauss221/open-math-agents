import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Core
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed000
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed001
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed002
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed003
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed004
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed005
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed006
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed007
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Mixed008
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch000
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch001
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch002
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch003
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch004
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch005
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch006
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch007
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch008
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch009
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch010
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch011
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch012
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Batch013

namespace OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446 (pairCoreExteriorPrimes2446 pairCoreFreeMultipliers2446)

set_option maxRecDepth 33000
set_option maxHeartbeats 18000000

private def checkedMixedFirsts : List ℕ :=
  (((((prefixMixed000) ++
            (prefixMixed001)) ++
          ((prefixMixed002) ++
            (prefixMixed003))) ++
        (((prefixMixed004) ++
            (prefixMixed005)) ++
          ((prefixMixed006) ++
            ((prefixMixed007) ++
              (prefixMixed008))))) ++
      ((((prefixMixed009) ++
            (prefixMixed010)) ++
          ((prefixMixed011) ++
            ((prefixMixed012) ++
              (prefixMixed013)))) ++
        (((prefixMixed014) ++
            (prefixMixed015)) ++
          ((prefixMixed016) ++
            ((prefixMixed017) ++
              (prefixMixed018)))))) ++
    (((((prefixMixed019) ++
            (prefixMixed020)) ++
          ((prefixMixed021) ++
            (prefixMixed022))) ++
        (((prefixMixed023) ++
            (prefixMixed024)) ++
          ((prefixMixed025) ++
            ((prefixMixed026) ++
              (prefixMixed027))))) ++
      ((((prefixMixed028) ++
            (prefixMixed029)) ++
          ((prefixMixed030) ++
            ((prefixMixed031) ++
              (prefixMixed032)))) ++
        (((prefixMixed033) ++
            (prefixMixed034)) ++
          ((prefixMixed035) ++
            ((prefixMixed036) ++
              (prefixMixed037))))))

private theorem checked_mixed_firsts_eq : nearSeedPrefixExteriors2446 = checkedMixedFirsts :=
  eq_of_beq (by decide +kernel)

private theorem checkedMixed : NearSeedBasesChecked2446 (nearSeedMixedBases2446 nearSeedPrefixExteriors2446) := by
  rw [checked_mixed_firsts_eq]
  exact near_seed_mixed_checks_append2446
    (near_seed_mixed_checks_append2446
      (near_seed_mixed_checks_append2446
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed000)
            (checkedMixed001))
          (near_seed_mixed_checks_append2446
            (checkedMixed002)
            (checkedMixed003)))
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed004)
            (checkedMixed005))
          (near_seed_mixed_checks_append2446
            (checkedMixed006)
            (near_seed_mixed_checks_append2446
              (checkedMixed007)
              (checkedMixed008)))))
      (near_seed_mixed_checks_append2446
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed009)
            (checkedMixed010))
          (near_seed_mixed_checks_append2446
            (checkedMixed011)
            (near_seed_mixed_checks_append2446
              (checkedMixed012)
              (checkedMixed013))))
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed014)
            (checkedMixed015))
          (near_seed_mixed_checks_append2446
            (checkedMixed016)
            (near_seed_mixed_checks_append2446
              (checkedMixed017)
              (checkedMixed018))))))
    (near_seed_mixed_checks_append2446
      (near_seed_mixed_checks_append2446
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed019)
            (checkedMixed020))
          (near_seed_mixed_checks_append2446
            (checkedMixed021)
            (checkedMixed022)))
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed023)
            (checkedMixed024))
          (near_seed_mixed_checks_append2446
            (checkedMixed025)
            (near_seed_mixed_checks_append2446
              (checkedMixed026)
              (checkedMixed027)))))
      (near_seed_mixed_checks_append2446
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed028)
            (checkedMixed029))
          (near_seed_mixed_checks_append2446
            (checkedMixed030)
            (near_seed_mixed_checks_append2446
              (checkedMixed031)
              (checkedMixed032))))
        (near_seed_mixed_checks_append2446
          (near_seed_mixed_checks_append2446
            (checkedMixed033)
            (checkedMixed034))
          (near_seed_mixed_checks_append2446
            (checkedMixed035)
            (near_seed_mixed_checks_append2446
              (checkedMixed036)
              (checkedMixed037))))))

private def checkedPairFirsts : List ℕ :=
  (((prefixPair000) ++
        ((prefixPair001) ++
          (prefixPair002))) ++
      ((prefixPair003) ++
        ((prefixPair004) ++
          (prefixPair005)))) ++
    (((prefixPair006) ++
        ((prefixPair007) ++
          (prefixPair008))) ++
      ((prefixPair009) ++
        ((prefixPair010) ++
          (prefixPair011))))

private theorem checked_pair_firsts_eq : nearSeedPairFirsts2446 = checkedPairFirsts :=
  eq_of_beq (by decide +kernel)

private theorem checkedPair : NearSeedBasesChecked2446 (nearSeedPairBases2446 nearSeedPairFirsts2446) := by
  rw [checked_pair_firsts_eq]
  exact near_seed_pair_checks_append2446
    (near_seed_pair_checks_append2446
      (near_seed_pair_checks_append2446
        (checkedPair000)
        (near_seed_pair_checks_append2446
          (checkedPair001)
          (checkedPair002)))
      (near_seed_pair_checks_append2446
        (checkedPair003)
        (near_seed_pair_checks_append2446
          (checkedPair004)
          (checkedPair005))))
    (near_seed_pair_checks_append2446
      (near_seed_pair_checks_append2446
        (checkedPair006)
        (near_seed_pair_checks_append2446
          (checkedPair007)
          (checkedPair008)))
      (near_seed_pair_checks_append2446
        (checkedPair009)
        (near_seed_pair_checks_append2446
          (checkedPair010)
          (checkedPair011))))


/-- A small binary seed cannot have its successor supported entirely in the prefix. -/
theorem near_prefix_small_binary_seed_not_dvd2446 {t j A : ℕ}
    (ht : t = 2657 ∨ t = 2659) (hj : j ≤ 42) (hBound : 11 ^ j * A ≤ 10 ^ 45 / 2)
    (hRes : (11 ^ j * A) % t = 1) (hFloor : 25364273089539473407 ≤ 2 * (11 ^ j * A) - 1)
    (hShape : A ∈ nearSeedCoreProducts2446 ∨
      (∃ d f, d ∈ pairCoreExteriorPrimes2446 ∧ d ≤ 5000001 * 10 ^ 31 ∧
        f ∈ 1 :: pairCoreFreeMultipliers2446 ∧ A = d * f) ∨
      (∃ d f, d ∈ pairCoreExteriorPrimes2446 ∧ d ≤ 5000001 * 10 ^ 31 ∧
        f ∈ pairCoreExteriorPrimes2446 ∧ f ≤ 5000001 * 10 ^ 31 ∧ d < f ∧ A = d * f)) :
    ¬ (2 * (11 ^ j * A) - 1) ∣ 1 + 2 ^ (2 * t) := by
  rcases hShape with hCore | ⟨d, f, hd, hdLimit, hf, rfl⟩ | ⟨d, f, hd, hdLimit, hf, hfLimit, hdf, rfl⟩
  · exact near_seed_base_rejects2446 checkedCore hCore ht hj hBound hRes hFloor
  · exact near_seed_base_rejects2446 checkedMixed
      (near_seed_mixed_base_mem2446 hd hdLimit hf hBound hFloor) ht hj hBound hRes hFloor
  · exact near_seed_base_rejects2446 checkedPair
      (near_seed_pair_base_mem2446 hd hdLimit hf hfLimit hdf hBound hFloor) ht hj hBound hRes hFloor

#print axioms near_prefix_small_binary_seed_not_dvd2446

end OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
