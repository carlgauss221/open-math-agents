import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11SeparateLargeListFactors
import Erdos1052Z11ExteriorSeedFactors

namespace OMA.Erdos1052Z11SixLargeOfFourBinaryBlocks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11SeparateLargeListFactors (separate_large_list_factors)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

/-- Each large block gives a distinct large prime outside the prescribed
large primes that avoid their product. -/
theorem large_count_of_binary_blocks_and_others {T R : Finset ℕ} {D : List ℕ} {K : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hR : R ⊆ T) (hRest : (T \ R).card ≤ K)
    (hRInfo : ∀ p ∈ R, 10 ^ 45 < p ∧ ¬ p ∣ D.prod)
    (hBig : ∀ d ∈ D, ((10 : ℕ) ^ 45) ^ K < d)
    (hDvd : D.prod ∣ ∏ p ∈ T, p) :
    R.card + D.length ≤ (T.filter (fun p => 10 ^ 45 < p)).card := by
  have hCoprime : D.prod.Coprime (∏ p ∈ R, p) := Nat.Coprime.prod_right fun p hp =>
    ((hPrime p (hR hp)).coprime_iff_not_dvd.mpr (hRInfo p hp).2).symm
  have hRestDvd : D.prod ∣ ∏ p ∈ T \ R, p := by
    apply hCoprime.dvd_of_dvd_mul_right
    rwa [Finset.prod_sdiff hR]
  obtain ⟨V, hV, hVCard, hVInfo⟩ :=
    separate_large_list_factors (L := 10 ^ 45)
      (fun p hp => hPrime p (Finset.mem_sdiff.mp hp).1) hRest
      (by decide +kernel) hBig hRestDvd
  have hDisjoint : Disjoint R V := Finset.disjoint_left.mpr fun _ hpR hpV =>
    (Finset.mem_sdiff.mp (hV hpV)).2 hpR
  have hSubset : R ∪ V ⊆ T.filter (fun p => 10 ^ 45 < p) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpR | hpV
    · exact Finset.mem_filter.mpr ⟨hR hpR, (hRInfo p hpR).1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hV hpV)).1, (hVInfo p hpV).2⟩
  simpa only [Finset.card_union_of_disjoint hDisjoint, hVCard] using Finset.card_le_card hSubset

/-- Four large blocks and two prescribed large primes give six large primes. -/
theorem six_large_of_four_binary_blocks_and_two_others {T R : Finset ℕ} {D : List ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hCount : T.card ≤ 18)
    (hR : R ⊆ T) (hRCard : R.card = 2)
    (hRInfo : ∀ p ∈ R, 10 ^ 45 < p ∧ ¬ p ∣ D.prod)
    (hLen : D.length = 4) (hBig : ∀ d ∈ D, ((10 : ℕ) ^ 45) ^ 16 < d)
    (hDvd : D.prod ∣ ∏ p ∈ T, p) :
    6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card := by
  have hRest : (T \ R).card ≤ 16 := by
    rw [Finset.card_sdiff_of_subset hR, hRCard]
    omega
  have hLarge := large_count_of_binary_blocks_and_others hPrime hR hRest hRInfo hBig hDvd
  simpa only [hRCard, hLen] using hLarge

/-- Four large factors of the normalized binary seed and the two remaining
representatives give six large exteriors in the high eleven profile. -/
theorem core45_six_large_of_four_binary_blocks {n b : ℕ} {D : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18)
    (hLen : D.length = 4) (hProd : D.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBig : ∀ d ∈ D, 10 ^ 751 < d) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 at hCount
  change D.prod = X at hProd
  change 6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    exact (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hpP).1).2).1
  obtain ⟨r, hr, u, hu, v, hv, y, hy, _, hrBig, hrNoX, hrNoY, _, _, hyRaw, _, _, hyBig⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hrNeY : r ≠ y := fun heq => hrNoY (heq.symm ▸ hyRaw)
  have hyLarge : 10 ^ 47 < y := hyBig heLarge
  obtain ⟨hQuotients, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hrAvoid : ¬ r ∣ X := fun hrX => hrNoX (hrX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hyNorm : y ∣ 122 * Y := by
    dsimp only [Y]
    rwa [Nat.mul_div_cancel' h122]
  have hyY : y ∣ Y := ((hPrime y hy).dvd_mul.mp hyNorm).resolve_left fun hy122 =>
    ((by decide +kernel : (122 : ℕ) ≤ 10 ^ 47).trans_lt hyLarge).not_ge
      (Nat.le_of_dvd (by decide) hy122)
  have hyAvoid : ¬ y ∣ X :=
    (hPrime y hy).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm
  let R : Finset ℕ := {r, y}
  have hR : R ⊆ T := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hy)
  have hRCard : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hrNeY),
      Finset.card_singleton]
  have hRInfo (p : ℕ) (hp : p ∈ R) : 10 ^ 45 < p ∧ ¬ p ∣ D.prod := by
    rw [hProd]
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨(by decide +kernel : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig, hrAvoid⟩
    · exact ⟨(by decide +kernel : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt hyLarge, hyAvoid⟩
  have hDvd : D.prod ∣ ∏ p ∈ T, p := by
    rw [hProd]
    exact (dvd_mul_right X Y).trans hQuotients
  exact six_large_of_four_binary_blocks_and_two_others hPrime hCount hR hRCard hRInfo hLen
    (fun d hd => (by decide +kernel : ((10 : ℕ) ^ 45) ^ 16 ≤ 10 ^ 751).trans_lt (hBig d hd)) hDvd

#print axioms large_count_of_binary_blocks_and_others
#print axioms six_large_of_four_binary_blocks_and_two_others
#print axioms core45_six_large_of_four_binary_blocks

end OMA.Erdos1052Z11SixLargeOfFourBinaryBlocks
