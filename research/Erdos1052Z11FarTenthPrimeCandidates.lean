import Erdos1052Z11FarTenthPrimeRows00
import Erdos1052Z11FarTenthPrimeRows01
import Erdos1052Z11FarTenthPrimeRows02
import Erdos1052Z11FarTenthPrimeRows03
import Erdos1052Z11FarTenthPrimeRows04
import Erdos1052Z11FarTenthPrimeRows05
import Erdos1052Z11FarTenthPrimeRows06
import Erdos1052Z11FarTenthPrimeRows07
import Erdos1052Z11FarTenthShapeWindow
import Erdos1052Z11FarTwentyTenthMinimum

namespace OMA.Erdos1052Z11FarTenthPrimeCandidates

open OMA.Erdos1052Z11FarTenthShapeCatalog
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTwentyTenthMinimum (core45_far_twenty_tenth_minimum_in_catalog)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

/-- A finite catalog containing all primes among the far tenth successor shapes. -/
def farTenthPrimeCandidates : List ℕ :=
  (((((farTenthPrimeBlock0 ++
            farTenthPrimeBlock1) ++
          (farTenthPrimeBlock2 ++
            farTenthPrimeBlock3)) ++
        ((farTenthPrimeBlock4 ++
            farTenthPrimeBlock5) ++
          (farTenthPrimeBlock6 ++
            (farTenthPrimeBlock7 ++
              farTenthPrimeBlock8)))) ++
      (((farTenthPrimeBlock9 ++
            farTenthPrimeBlock10) ++
          (farTenthPrimeBlock11 ++
            farTenthPrimeBlock12)) ++
        ((farTenthPrimeBlock13 ++
            farTenthPrimeBlock14) ++
          (farTenthPrimeBlock15 ++
            (farTenthPrimeBlock16 ++
              farTenthPrimeBlock17))))) ++
    ((((farTenthPrimeBlock18 ++
            farTenthPrimeBlock19) ++
          (farTenthPrimeBlock20 ++
            farTenthPrimeBlock21)) ++
        ((farTenthPrimeBlock22 ++
            farTenthPrimeBlock23) ++
          (farTenthPrimeBlock24 ++
            (farTenthPrimeBlock25 ++
              farTenthPrimeBlock26)))) ++
      (((farTenthPrimeBlock27 ++
            farTenthPrimeBlock28) ++
          (farTenthPrimeBlock29 ++
            (farTenthPrimeBlock30 ++
              farTenthPrimeBlock31))) ++
        ((farTenthPrimeBlock32 ++
            farTenthPrimeBlock33) ++
          (farTenthPrimeBlock34 ++
            (farTenthPrimeBlock35 ++
              farTenthPrimeBlock36))))))

/-- The candidate list is the exact checked wheel and Fermat filter. -/
theorem far_tenth_prime_candidate_list_exact :
    farTenthShapeList.filter farTenthPrimeShapeCheck = farTenthPrimeCandidates := by
  unfold farTenthShapeList farTenthShapeTree farTenthPrimeCandidates
  exact (filter_branch (n := 37722) (pivot := 3533556216982421560716230655)
      (filter_branch (n := 18432) (pivot := 42477009370165269879501631)
        (filter_branch (n := 9216) (pivot := 482691907076231416249855)
          (filter_branch (n := 4096) (pivot := 20740667882181818667007)
            (filter_branch (n := 2048) (pivot := 1979011154100525515871)
              far_tenth_prime_block_0_exact
              far_tenth_prime_block_1_exact)
            (filter_branch (n := 2048) (pivot := 120672976769057854062463)
              far_tenth_prime_block_2_exact
              far_tenth_prime_block_3_exact))
          (filter_branch (n := 5120) (pivot := 4206870398127152111363743)
            (filter_branch (n := 2048) (pivot := 1571367446346392433373183)
              far_tenth_prime_block_4_exact
              far_tenth_prime_block_5_exact)
            (filter_branch (n := 3072) (pivot := 10038511847735077893029887)
              far_tenth_prime_block_6_exact
              (filter_branch (n := 2048) (pivot := 21238504683785680611966975)
                far_tenth_prime_block_7_exact
                far_tenth_prime_block_8_exact))))
        (filter_branch (n := 9216) (pivot := 425541888306191085892268031)
          (filter_branch (n := 4096) (pivot := 151832057239396423378470783)
            (filter_branch (n := 2048) (pivot := 83020440615525505820354167)
              far_tenth_prime_block_9_exact
              far_tenth_prime_block_10_exact)
            (filter_branch (n := 2048) (pivot := 259393692121570468394172411)
              far_tenth_prime_block_11_exact
              far_tenth_prime_block_12_exact))
          (filter_branch (n := 5120) (pivot := 1106239516795141371816853261)
            (filter_branch (n := 2048) (pivot := 679632149606511790625128447)
              far_tenth_prime_block_13_exact
              far_tenth_prime_block_14_exact)
            (filter_branch (n := 3072) (pivot := 1670157263019339853666381855)
              far_tenth_prime_block_15_exact
              (filter_branch (n := 2048) (pivot := 2429319899175414822992432335)
                far_tenth_prime_block_16_exact
                far_tenth_prime_block_17_exact)))))
      (filter_branch (n := 19290) (pivot := 56536899471689974209729881727)
        (filter_branch (n := 9216) (pivot := 14134223449023173883274656823)
          (filter_branch (n := 4096) (pivot := 7417523790639563283937779711)
            (filter_branch (n := 2048) (pivot := 5139718131399245416602533887)
              far_tenth_prime_block_18_exact
              far_tenth_prime_block_19_exact)
            (filter_branch (n := 2048) (pivot := 10279435235653217369654246911)
              far_tenth_prime_block_20_exact
              far_tenth_prime_block_21_exact))
          (filter_branch (n := 5120) (pivot := 25261131139081852573573709791)
            (filter_branch (n := 2048) (pivot := 19282719561527219899870261503)
              far_tenth_prime_block_22_exact
              far_tenth_prime_block_23_exact)
            (filter_branch (n := 3072) (pivot := 33943494730081706097825349401)
              far_tenth_prime_block_24_exact
              (filter_branch (n := 2048) (pivot := 43496457595049236356609173487)
                far_tenth_prime_block_25_exact
                far_tenth_prime_block_26_exact))))
        (filter_branch (n := 10074) (pivot := 191037301732797726003027771135)
          (filter_branch (n := 5120) (pivot := 95518652116171992843677335551)
            (filter_branch (n := 2048) (pivot := 73486926950056295841629077495)
              far_tenth_prime_block_27_exact
              far_tenth_prime_block_28_exact)
            (filter_branch (n := 3072) (pivot := 119615258326386590714218184703)
              far_tenth_prime_block_29_exact
              (filter_branch (n := 2048) (pivot := 151937783881488616339782029311)
                far_tenth_prime_block_30_exact
                far_tenth_prime_block_31_exact)))
          (filter_branch (n := 4954) (pivot := 293947674452757248923288813567)
            (filter_branch (n := 2048) (pivot := 237361440507524610678808444443)
              far_tenth_prime_block_32_exact
              far_tenth_prime_block_33_exact)
            (filter_branch (n := 2906) (pivot := 359723109243826866510104625151)
              far_tenth_prime_block_34_exact
              (filter_branch (n := 1882) (pivot := 427560302254873008847930877385)
                far_tenth_prime_block_35_exact
                far_tenth_prime_block_36_exact))))))

theorem far_tenth_prime_candidate_list_length : farTenthPrimeCandidates.length = 869 := by
  decide +kernel

theorem far_tenth_prime_candidate_list_nodup : farTenthPrimeCandidates.Nodup := by
  have hOrdered : farTenthShapeList.Pairwise (· < ·) :=
    (CoreTree.valid_spec far_tenth_shape_tree_valid).2.1
  have hNodup : farTenthShapeList.Nodup := hOrdered.imp (fun h => ne_of_lt h)
  rw [← far_tenth_prime_candidate_list_exact]
  exact hNodup.filter _

theorem far_tenth_prime_candidate_mem {q : ℕ} (hq : q.Prime) (hqShape : q ∈ farTenthShapeList) :
    q ∈ farTenthPrimeCandidates := by
  obtain ⟨hLo,hHi⟩ := (CoreTree.valid_spec far_tenth_shape_tree_valid).2.2 q hqShape
  rw [← far_tenth_prime_candidate_list_exact]
  exact List.mem_filter.mpr ⟨hqShape,far_tenth_prime_shape_filter hq hLo hHi⟩

/-- The tenth exterior in the far nine-large profile lies in the refined prime candidate catalog. -/
theorem core45_far_twenty_tenth_minimum_in_prime_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧
        (∀ p ∈ U, ∀ q ∈ S \ U, p < q) ∧
        ∃ x ∈ S \ U, (∀ q ∈ T \ U, x ≤ q) ∧ x ∈ farTenthPrimeCandidates := by
  intro P T S G hCount hNine
  obtain ⟨U,hUS,hUCard,hUCat,hOrder,x,hxS,hxMin,hxCat⟩ :=
    core45_far_twenty_tenth_minimum_in_catalog h hS hm4 he4 hb hCore hAbsent hCount hNine
  have hxT : x ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hxS).1
  have hxPrime : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hxT).1))
  exact ⟨U,hUS,hUCard,hUCat,hOrder,x,hxS,hxMin,far_tenth_prime_candidate_mem hxPrime hxCat⟩

#print axioms far_tenth_prime_candidate_list_exact
#print axioms far_tenth_prime_candidate_list_length
#print axioms far_tenth_prime_candidate_list_nodup
#print axioms far_tenth_prime_candidate_mem
#print axioms core45_far_twenty_tenth_minimum_in_prime_catalog

end OMA.Erdos1052Z11FarTenthPrimeCandidates
