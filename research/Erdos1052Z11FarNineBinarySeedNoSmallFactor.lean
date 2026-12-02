import Erdos1052Z11FarPrimeBinaryCoreOnlyRows
import Erdos1052Z11FarPrimeBinaryNoCoreRows
import Erdos1052Z11FarPrimeBinaryOneCoreRows
import Erdos1052Z11FarPrimeBinaryTwoCoreRows
import Erdos1052Z11FarPrimeBinaryTwoParentRows
import Erdos1052Z11FarNineElevenSeedNoSmallFactor

namespace OMA.Erdos1052Z11FarNineBinarySeedNoSmallFactor

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck
  (nearElevenWidePrimeRange mem_near_eleven_wide_prime_range)
open OMA.Erdos1052Z11FarNineElevenSeedNoSmallFactor (core45_far_nine_small_seed_factor_check)
open OMA.Erdos1052Z11FarPrimeBinarySuccessorCheck
  (farPrimeBinarySuccessorCheck far_prime_binary_successor_check_sound)
open OMA.Erdos1052Z11FarPrimeBinaryCoreOnlyRows (far_prime_binary_core_only_rows)
open OMA.Erdos1052Z11FarPrimeBinaryNoCoreRows (far_prime_binary_rows_no_core)
open OMA.Erdos1052Z11FarPrimeBinaryOneCoreRows (far_prime_binary_rows_one_core)
open OMA.Erdos1052Z11FarPrimeBinaryTwoCoreRows (far_prime_binary_rows_two_core)
open OMA.Erdos1052Z11FarPrimeBinaryTwoParentRows (far_prime_binary_rows_two_parent)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- No exterior at most the cutoff divides the binary seed in the far nine-large profile. -/
theorem core45_far_nine_binary_seed_has_no_small_factor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → G.card = 9 → ∀ p ∈ S, ¬ p ∣ 2 ^ m + 1 := by
  intro P T S G m hCount hNine p hpS hRaw
  have hChecked := core45_far_nine_small_seed_factor_check h hS hm4 he4 hb hCore hAbsent
    (check := farPrimeBinarySuccessorCheck) (seed := 2 ^ m + 1) (Or.inl rfl)
    (fun _ hj hEven => far_prime_binary_core_only_rows hb hj hEven)
    (fun _ hj hEven => far_prime_binary_rows_no_core hj hEven)
    (fun _ hj hEven => far_prime_binary_rows_one_core hj hEven)
    (fun _ hj hEven => far_prime_binary_rows_two_core hj hEven)
    (fun _ hj hEven => far_prime_binary_rows_two_parent hj hEven)
    hCount hNine p hpS hRaw
  let s := m / 2
  obtain ⟨hsPrime,hsLo,hsHi⟩ := core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount
  have hs : s ∈ nearElevenWidePrimeRange 2503 104333 :=
    (mem_near_eleven_wide_prime_range (by omega : s ≤ 245817)).mpr ⟨hsLo,by omega,hsPrime⟩
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpS
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  have hm : 2 * s = m := by change m % 4 = 2 at hm4; dsimp only [s]; omega
  have hpPower : p ∣ 1 + 2 ^ (2 * s) := by rw [hm,Nat.add_comm 1]; exact hRaw
  exact far_prime_binary_successor_check_sound hpPrime hChecked.1 (Finset.mem_filter.mp hpS).2 hs
    hChecked.2 hpPower

#print axioms core45_far_nine_binary_seed_has_no_small_factor

end OMA.Erdos1052Z11FarNineBinarySeedNoSmallFactor
