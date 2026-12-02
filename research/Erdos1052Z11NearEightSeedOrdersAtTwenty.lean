import Erdos1052Z11NearEighteenBinaryPrefixExclusion
import Erdos1052Z11NearSevenLargeElevenPrefixExclusion
import Erdos1052Z11NearTwentyBinaryHalfCatalog
import Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightSeedOrdersAtTwenty

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_eight_prime_list_subset_nine)
open OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion (near_eighteen_prefix_prime_not_dvd_binary)
open OMA.Erdos1052Z11NearSevenLargeElevenPrefixExclusion (near_prefix_prime_not_dvd_eleven)
open OMA.Erdos1052Z11NearTwentyBinaryHalfCatalog (nearTwentyBinaryHalfIndices)
open OMA.Erdos1052Z11NearTwentyUpperBinaryDivisorCertificate (nearTwentyUpperBinarySurvivors)
open OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty (sevenLargeElevenPrimeIndicesAtTwenty)
open OMA.Erdos1052Z11ElevenHalfIndex69679Tail (elevenHalfTailSurvivors69679)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (elevenGcdResidueCheck evenSeedGcdResidueCheck eleven_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open private dvd_list_product_of_mem from Erdos1052Z11NearEighteenBinaryPrefixData
open private old_index_le_62317 from Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty

set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

private def tailIndexProduct : ℕ := 0x22a334653ec9f930a5e2f11b1a124847fa905af73ddbeacd04048f981bcaf159c796177624bcf687ed95e4ae0a68502c4596f035cb55f5307f7a581652fc0a8eb5dbf91193964fc7ffc7124737c6a92f7b4cdcd40fb2caadec1ba31373585042bffc00dd001249ba1bb379ac5ed4afca8e26bc244f2bf25762631944e3f7c815fb50d71dcbf16014bc5fbfd484effe8e66330eb833a22850ca0ba317e7719d54d46c633e5a1ff149f509ae83e6c1c4d0dced6e52ae933560457ad2004b41ce716de3ca01f18b97283037dc1166ddc14676d604b3e3687056c882295a3eb64c6d13b63206d7288482d071e1edf419732efd62353c5e8d7c57c52650e13ae5f1c382d32c8b731b320677c17b114f8b4339f1209426e28303d027603f9829b14aa82952bc5865b5d0486316930112a2ba0e6b974b8e80e634a63cc132751cf3c2adde06173e9cc1cf54d2aa3d177783723aa0554b4fde7343ab6f4fac28260e375fa68e9c8a9bc4dc7f0e93dc77b19d47ba36341e9ae41244e79a48634dfa1d2e2ecec429f9469c3c127b5c12e6d7c64c242af538f4c29168192f22426f76bba4eef6fbc2a0f549f7c050bb41e86773deb85ea565a7f4b0eb353be0db0283a15ee3657a1d7eaff9d843689c3c1a258e84efb03f86c4fd674ef88e714c34296398ac0dfea670c98c7085e293a88efd910670ecc325d987c92111e2cf773ec1b47b0e6528f9fc3d202ec722382c07954f8bdb7794940530b0c254ba6062a4fa3d4cc9250c8eb5af3ce4224d56046f300787eae9038bd3242147fe1f06aaca19b7480c2f5dc614d08a1090cac8c362011c2ac778cfff9977812c89edcb081bff00302cefb741b4933da7e2b2c40ee396e9ebffb439af57f1689718e9e33bd5c4c778d059c04f2cf1835b607437d5fbaad45424bda3f7c6940ea41a90dad224d8ac56c0c8600f7a3220e6930db7257664d1078dcc4b2c6f0ea8350d3438a0d505da5525a002d52ad92a18ce792ceb4e89d65805950aac68c3b8a86a953e1ed306c820a84ca6a15fb0eac2d2bf5f9f80a8f59dee3be7fa7d35b

private theorem tail_index_product_eq :
    (nearTwentyUpperBinarySurvivors ++ elevenHalfTailSurvivors69679).prod = tailIndexProduct := by
  decide +kernel

private theorem tail_index_product_odd : Odd tailIndexProduct :=
  Nat.odd_iff.mpr (by decide +kernel)

private def prefixTailCheck (p : ℕ) : Bool :=
  decide (122 < p) &&
    if p % 4 = 1 then decide (Nat.gcd ((p - 1) / 4) tailIndexProduct = 1) else true

private theorem close_tail_checked : ∀ p ∈ closePrimes, prefixTailCheck p = true := by
  decide +kernel

private theorem near_eight_tail_checked : nearEightPrimeList.all prefixTailCheck = true := by
  decide +kernel

private theorem tail_order_facts {p : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearEightPrimeList) :
    122 < p ∧ (p % 4 = 1 → Nat.gcd ((p - 1) / 4) tailIndexProduct = 1) := by
  have hCheck : prefixTailCheck p = true :=
    hCat.elim (close_tail_checked p) (List.all_eq_true.mp near_eight_tail_checked p)
  obtain ⟨hSize, hMod⟩ := Bool.and_eq_true_iff.mp hCheck
  refine ⟨of_decide_eq_true hSize, fun hp => ?_⟩
  rw [if_pos hp] at hMod
  exact of_decide_eq_true hMod

/-- The close primes and the catalog of the following eight minima avoid
the binary seed throughout the extended half-index catalog. -/
theorem near_eight_prefix_prime_not_dvd_binary_at_twenty {p s : ℕ}
    (hp : p.Prime) (hCat : p ∈ closePrimes ∨ p ∈ nearEightPrimeList)
    (hs : s ∈ nearTwentyBinaryHalfIndices) (hsPrime : s.Prime) (hsOdd : Odd s) :
    ¬ p ∣ 2 ^ (2 * s) + 1 := by
  have hCatNine : p ∈ closePrimes ∨ p ∈ nearNinePrimeList :=
    hCat.imp_right (near_eight_prime_list_subset_nine p)
  rcases List.mem_append.mp hs with hsOld | hsTail
  · exact near_eighteen_prefix_prime_not_dvd_binary hCatNine hsOld hp hsPrime hsOdd
  · intro hpDvd
    obtain ⟨hpLo, hCoprime⟩ := tail_order_facts hCat
    have hOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hp
      ((by decide : 5 ≤ 122).trans_lt hpLo) hsPrime hsOdd hpDvd
    have hFour := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hOrder)
    have hpMod : p % 4 = 1 := by omega
    have hsQuarter : s ∣ (p - 1) / 4 := by
      obtain ⟨k, hk⟩ := hOrder
      exact ⟨k, by rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]⟩
    have hsProduct : s ∣ tailIndexProduct :=
      tail_index_product_eq ▸ dvd_list_product_of_mem (List.mem_append.mpr (Or.inl hsTail))
    exact hsPrime.not_dvd_one (hCoprime hpMod ▸ Nat.dvd_gcd hsQuarter hsProduct)

/-- The same catalog avoids the eleven seed on the extended prime
half-indices and the three remaining composite half-indices. -/
theorem near_eight_prefix_prime_not_dvd_eleven_at_twenty {p t : ℕ}
    (hp : p.Prime) (hCat : p ∈ closePrimes ∨ p ∈ nearEightPrimeList) (htLo : 191 ≤ t)
    (ht : (t.Prime ∧ t ∈ sevenLargeElevenPrimeIndicesAtTwenty) ∨
      t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) :
    ¬ p ∣ 1 + 11 ^ (2 * t) := by
  have hCatNine : p ∈ closePrimes ∨ p ∈ nearNinePrimeList :=
    hCat.imp_right (near_eight_prime_list_subset_nine p)
  rcases ht with ⟨htPrime, htMem⟩ | htComposite
  · rcases Finset.mem_union.mp htMem with htOld | htTail
    · exact near_prefix_prime_not_dvd_eleven hp hCatNine htLo
        (old_index_le_62317 htOld) (Or.inl htPrime)
    · obtain ⟨hpLo, hCoprime⟩ := tail_order_facts hCat
      have htOdd : Odd t := htPrime.odd_of_ne_two (by omega)
      have htProduct : t ∣ tailIndexProduct := tail_index_product_eq ▸
        dvd_list_product_of_mem (List.mem_append.mpr (Or.inr (List.mem_toFinset.mp htTail)))
      have hCheck : elevenGcdResidueCheck tailIndexProduct p = true := by
        by_cases hpMod : p % 4 = 1
        · rw [elevenGcdResidueCheck, evenSeedGcdResidueCheck, if_pos hpMod, if_pos (hCoprime hpMod)]
        · rw [elevenGcdResidueCheck, evenSeedGcdResidueCheck, if_neg hpMod]
      exact eleven_seed_not_dvd_of_gcd_residue_check hp hpLo tail_index_product_odd htOdd
        htProduct hCheck
  · have htHi : t ≤ 62317 := by
      rcases htComposite with rfl | rfl | rfl <;> decide
    exact near_prefix_prime_not_dvd_eleven hp hCatNine htLo htHi (Or.inr htComposite)

#print axioms near_eight_prefix_prime_not_dvd_binary_at_twenty
#print axioms near_eight_prefix_prime_not_dvd_eleven_at_twenty

end OMA.Erdos1052Z11NearEightSeedOrdersAtTwenty
