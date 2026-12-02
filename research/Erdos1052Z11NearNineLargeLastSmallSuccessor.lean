import Erdos1052Z11NearNineLargeRemainingSmall
import Erdos1052Z11NearLastSmallSeedSuccessor
import Erdos1052Z11NearLastSmallCoefficientPairs
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineLargeLastSmallSuccessor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearNineLargeRemainingSmall (core45_near_remaining_small_at_twenty_of_nine_large)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor
  (nearLastSmallAvailableFactors core45_near_last_small_successor)
open OMA.Erdos1052Z11NearLastSmallCoefficientPairs
  (nearLastSmallParityCoefficientPairs mem_near_last_small_coefficient_pairs_of_bound)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private theorem factor_product_mod_three {F : Finset ℕ} (h : ∀ d ∈ F, d % 3 = 1) :
    (∏ d ∈ F, d) % 3 = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => decide
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, h a (Finset.mem_insert_self _ _),
      ih (fun d hd => h d (Finset.mem_insert_of_mem hd))]

private theorem coefficient_parity {a j x : ℕ} {F : Finset ℕ}
    (hx : x % 3 = 1) (hF : ∀ d ∈ F, d % 3 = 1)
    (hEq : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) : (a + j) % 2 = 1 := by
  by_contra! hOdd
  have hEven : a + j = 2 * ((a + j) / 2) := by omega
  have hPow : (2 : ℕ) ^ (a + j) ≡ 1 [MOD 3] := by
    conv_lhs => rw [hEven, pow_mul]
    simpa only [one_pow] using
      ((by decide : (2 : ℕ) ^ 2 ≡ 1 [MOD 3]).pow ((a + j) / 2))
  have hCoeff : (2 : ℕ) ^ a * 11 ^ j ≡ 2 ^ (a + j) [MOD 3] := by
    rw [pow_add]
    exact ((by decide : (11 : ℕ) ≡ 2 [MOD 3]).pow j).mul_left _
  have hMod : ((2 : ℕ) ^ a * 11 ^ j) % 3 = 1 := hCoeff.trans hPow
  have hxMod : (x + 1) % 3 = 2 := by omega
  rw [hEq, Nat.mul_mod ((2 : ℕ) ^ a * 11 ^ j), hMod, factor_product_mod_three hF] at hxMod
  exact (by decide : ¬ (1 * 1) % 3 = 2) hxMod

/-- The remaining small exterior has a successor supported by unused
prefix factors. The two prime-power exponents belong to the finite
coefficient set for the number of earlier non-close factors. -/
theorem core45_near_remaining_small_successor_at_twenty_of_nine_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 → ∃ p q r s t u v w z x : ℕ,
      let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
      let R := ∏ d ∈ C ∪ U, W d
      NearFourteenEightCatalogs b c p q r s t u v w ∧ U ⊆ S ∧ U.card = 10 ∧ c ∈ U ∧
      (∀ d ∈ U, d ∈ closePrimes ∨ d ∈ nearNinePrimeList) ∧
      S \ U = {x} ∧ x.Prime ∧ x ∈ T \ U ∧ (∀ d ∈ T \ U, x ≤ d) ∧
      (16 : ℚ) / 10 ^ 45 ≤ 2 - R ∧ x ≤ 10 ^ 45 - 36 ∧
      R / (2 - R) < (x : ℚ) ∧ (x : ℚ) < R / (2 - R - (14 : ℚ) / 10 ^ 45) ∧
      ∃ a j : ℕ, ∃ F ⊆ nearLastSmallAvailableFactors b c U,
        (F ∩ U.erase c).card ≤ 2 ∧
        (a, j) ∈ nearLastSmallParityCoefficientPairs (F ∩ U.erase c).card ∧
        x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d ∧
        (∀ d ∈ F, ¬ d ∣ 2 ^ m + 1 ∧ ¬ d ∣ 1 + 11 ^ e) ∧
        ((x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) → a = 1) := by
  intro P C T S G m e hCount hNine
  obtain ⟨p,q,r,s,t,u,v,w,z,x,hCat,hUS,hCard,hcU,hCatalog,hOnly,hPrime,hOut,hMin,
    hGap,hCut,hLo,hHi,_⟩ :=
    core45_near_remaining_small_at_twenty_of_nine_large h hS hm4 he4 hb hCore hc hcD hCount hNine
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  have hUT : U ⊆ T := hUS.trans (Finset.filter_subset _ _)
  have hxHi : x ≤ 10 ^ 45 := hCut.trans (Nat.sub_le _ _)
  obtain ⟨a,j,ha,F,hF,hFCount,hWeighted,hEq⟩ :=
    core45_near_last_small_successor h hS hm4 he4 hb hCore hc hUT hcU hOut hMin hxHi
  have hAvailable (d : ℕ) (hd : d ∈ F) : d ∈ availableFactors b c ∨ d ∈ U.erase c :=
    Finset.mem_union.mp (Finset.mem_filter.mp (hF hd)).1
  have hExteriorMod : ∀ d ∈ T, d % 3 = 1 := core45_exterior_mod_three h hS hm4 hb hCore
  have hCoreMod : ∀ d ∈ availableFactors b c, d % 3 = 1 :=
    (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ d ∈ availableFactors b c, d % 3 = 1) b hb c hc
  have hFMod (d : ℕ) (hd : d ∈ F) : d % 3 = 1 :=
    (hAvailable d hd).elim (hCoreMod d) (fun hdU => hExteriorMod d (hUT (Finset.mem_of_mem_erase hdU)))
  have hOdd := coefficient_parity (hExteriorMod x (Finset.mem_sdiff.mp hOut).1) hFMod hEq
  have hPair : (a, j) ∈ nearLastSmallParityCoefficientPairs (F ∩ U.erase c).card :=
    Finset.mem_filter.mpr
      ⟨mem_near_last_small_coefficient_pairs_of_bound ha (hWeighted.trans (by omega)), hOdd⟩
  obtain ⟨hP,hBalance,hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hUP : U ⊆ P := hUT.trans Finset.sdiff_subset
  have hxP : x ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hOut).1).1
  obtain ⟨_,hBase,_,_,_⟩ := available_factors_data hb hc
  obtain ⟨_,_,_,hBinaryUnique,_,_,_,hElevenUnique⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hUnassigned (d : ℕ) (hdF : d ∈ F) : ¬ d ∣ 2 ^ m + 1 ∧ ¬ d ∣ 1 + 11 ^ e := by
    have hdP : d ∈ P := by
      rcases hAvailable d hdF with hAvail | hdU
      · rcases Finset.mem_insert.mp (hBase hAvail) with heq | hdC
        · exact heq.symm ▸ hUP hcU
        · exact hCP hdC
      · exact hUP (Finset.mem_of_mem_erase hdU)
    obtain ⟨hdPrime,hdTwo⟩ := hP d hdP
    have hdEleven : d ∉ ({11} : Finset ℕ) := (Finset.mem_filter.mp hdP).2
    have hdDvd : d ∣ x + 1 := by
      rw [hEq]
      exact (Finset.dvd_prod_of_mem (fun d : ℕ => d) hdF).trans (dvd_mul_left _ _)
    exact ⟨fun hB => hBinaryUnique d hdPrime hdTwo hdEleven hB x hxP hdDvd,
      fun hE => hElevenUnique d hdPrime hdTwo hdEleven hE x hxP hdDvd⟩
  have haSeed (hSeed : x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) : a = 1 := by
    change m % 4 = 2 at hm4
    change e % 4 = 2 at he4
    have hWeight : padicValNat 2 (x + 1) = 1 := by
      rcases hSeed with hB | hE
      · exact binary_weight_of_even_seed hPrime (hP x hxP).2 (by omega) hB
      · exact binary_weight_of_even_seed hPrime (hP x hxP).2 (by omega : e % 2 = 0)
          (by simpa only [Nat.add_comm] using hE)
    have hDvd : (2 : ℕ) ^ a ∣ x + 1 := by
      rw [hEq]
      exact (dvd_mul_right (2 ^ a) (11 ^ j)).trans (dvd_mul_right _ _)
    have haHi : a ≤ (x + 1).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x)).mp hDvd
    rw [Nat.factorization_def _ Nat.prime_two, hWeight] at haHi
    omega
  exact ⟨p,q,r,s,t,u,v,w,z,x,hCat,hUS,hCard,hcU,hCatalog,hOnly,hPrime,hOut,hMin,
    hGap,hCut,hLo,hHi,a,j,F,hF,hFCount,hPair,hEq,hUnassigned,haSeed⟩

#print axioms core45_near_remaining_small_successor_at_twenty_of_nine_large

end OMA.Erdos1052Z11NearNineLargeLastSmallSuccessor
