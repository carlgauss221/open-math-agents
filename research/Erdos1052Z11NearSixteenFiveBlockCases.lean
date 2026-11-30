import Erdos1052Z11NearSixteenSophieBlockCount
import Erdos1052Z11NearSixteenFiveHugeBlocks
import Erdos1052Z11NearFiveBlocksRelativeBound
import Erdos1052Z11CoprimeElevenPrimeSeedBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenFiveBlockCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11Core45ElevenExponentCases
  (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11NearSixteenSophieBlockCount (core45_near_sixteen_half_index_shapes)
open OMA.Erdos1052Z11NearFiveSeedTail (core45_near_five_seed_tail)
open OMA.Erdos1052Z11NearSixteenFiveHugeBlocks (core45_near_sixteen_no_five_huge_blocks)
open OMA.Erdos1052Z11NearFiveBlocksRelativeBound (core45_near_five_blocks_relative_bound)
open OMA.Erdos1052Z11CoprimeElevenPrimeSeedBlocks (coprime_eleven_prime_seed_blocks_746)
open OMA.Erdos1052Z11CoprimeElevenSeedBlocks (coprime_eleven_seed_blocks_with_quotients_large)
open OMA.Erdos1052Z11SophieBinarySeedQuotientChain (binary_seed_quotient_chain_with_sophie_large)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain_395 eleven_seed_quotient_chain_806)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenResidueData (prime_between_191_and_419)
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000

private theorem eleven_base_at_lt_389 {n q : ℕ}
    (hPerfect : Erdos1052ElevenExponentExclusions.ProductPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (h13 : ¬ 13 ∣ n) (hq : q.Prime) (hqDvd : q ∣ n.factorization 11 / 2)
    (hqHi : q < 389) : q = 191 ∨ q = 193 := by
  have hqLo := Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
    hPerfect hS he4 hm4 h13 hq hqDvd
  have hCases := prime_between_191_and_419 ⟨q, by omega⟩ hq hqLo
  change q = 191 ∨ q = 193 ∨ q ∈ Erdos1052ElevenResidueData.extraExclusions at hCases
  rw [← or_assoc] at hCases
  exact hCases.resolve_right fun hEx =>
    Erdos1052ElevenExponentExclusions.excluded_additional_half_exponent_divisors
      hPerfect hS he4 hm4 h13 q hEx hqDvd

private theorem binary_blocks_of_prime_power {p a m : ℕ}
    (hp : p.Prime) (hpLo : 2503 ≤ p) (ha : 1 ≤ a) (hm : m = 2 * p ^ a) :
    ∃ A : List ℕ, A.length = a + 1 ∧ (∀ x ∈ A, 10 ^ 751 < x) ∧
      A.prod = (2 ^ m + 1) / 5 := by
  have hInput (x : ℕ) (hx : x ∈ List.replicate a p) : Odd x ∧ 2503 ≤ x := by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    exact ⟨hp.odd_of_ne_two (by omega), hpLo⟩
  have hNonempty : List.replicate a p ≠ [] := by
    simp [List.replicate_eq_nil_iff, show a ≠ 0 by omega]
  obtain ⟨A, hLen, hLarge, hProd⟩ := binary_seed_quotient_chain_with_sophie_large hInput hNonempty
  rw [List.prod_replicate, ← hm] at hProd
  rw [hProd, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  exact ⟨A, by simpa only [List.length_replicate] using hLen, hLarge, rfl⟩

private theorem core45_near_prime_power_sum_four {n b c p q a d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ u, u.Prime ∧ u ≠ 2 ∧ u ^ 2 ∣ n ↔ u = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hd : 1 ≤ d) (hSum : a + d = 4)
    (hs : padicValNat 2 n / 2 = p ^ a) (ht : n.factorization 11 / 2 = q ^ d) :
    let P := (n.primeFactors.erase 2).filter (fun u => ¬ u ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      a = 1 ∧ d = 3 ∧ (q = 191 ∨ q = 193) ∧ padicValNat 2 n ≤ 57513683 := by
  let m := padicValNat 2 n
  let e := n.factorization 11
  change _ → a = 1 ∧ d = 3 ∧ (q = 191 ∨ q = 193) ∧ m ≤ 57513683
  intro hCount
  have hm : m = 2 * p ^ a := by dsimp only [m]; omega
  have he : e = 2 * q ^ d := by dsimp only [e]; omega
  have hpDvd : p ∣ m / 2 := hs.symm ▸ dvd_pow_self p (by omega : a ≠ 0)
  have hqDvd : q ∣ e / 2 := ht.symm ▸ dvd_pow_self q (by omega : d ≠ 0)
  have hpLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hpDvd
  have hPerfect : Erdos1052ElevenExponentExclusions.ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
  have h13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
  have hqLo := Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
    hPerfect hS he4 hm4 h13 hq hqDvd
  have he382 : 382 ≤ e := by
    have hPower : q ≤ q ^ d := by
      simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hd
    omega
  obtain ⟨A, hALen, hALarge, hAProd⟩ := binary_blocks_of_prime_power hp hpLo ha hm
  have hAHuge (x : ℕ) (hx : x ∈ A) : 10 ^ 746 < x :=
    (by decide +kernel : (10 : ℕ) ^ 746 ≤ 10 ^ 751).trans_lt (hALarge x hx)
  have hqOdd := hq.odd_of_ne_two (by omega)
  have hqHi : q < 389 := by
    by_contra! hLo
    have hInput (x : ℕ) (hx : x ∈ List.replicate d q) : Odd x ∧ 389 ≤ x := by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
      exact ⟨hqOdd, hLo⟩
    obtain ⟨B, hBLen, hBLarge, hBSeed⟩ := eleven_seed_quotient_chain_806 hInput
    rw [List.prod_replicate, ← he] at hBSeed
    have hBProd : B.prod = (1 + 11 ^ e) / 122 := by
      rw [hBSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
    simp only [List.length_replicate] at hBLen
    exact core45_near_sixteen_no_five_huge_blocks h hS hm4 he4 hb hCore hc hcD he382
      hAProd hBProd hAHuge
      (fun x hx => (by decide +kernel : (10 : ℕ) ^ 746 ≤ 10 ^ 806).trans_lt (hBLarge x hx))
      (by omega) (by omega) hCount
  have hInput (x : ℕ) (hx : x ∈ List.replicate d q) : Odd x ∧ 191 ≤ x := by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    exact ⟨hqOdd, hqLo⟩
  obtain ⟨B, hBLen, hBLarge, hBSeed⟩ := eleven_seed_quotient_chain_395 hInput
  rw [List.prod_replicate, ← he] at hBSeed
  have hBProd : B.prod = (1 + 11 ^ e) / 122 := by
    rw [hBSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  simp only [List.length_replicate] at hBLen
  obtain ⟨U, r, hTail⟩ := core45_near_five_seed_tail h hS hm4 he4 hb hCore hc hcD he382
    hAProd hBProd
    (fun x hx => (by decide +kernel : (10 : ℕ) ^ 266 ≤ 10 ^ 751).trans_lt (hALarge x hx))
    (fun x hx => (by decide +kernel : (10 : ℕ) ^ 266 ≤ 5 * 10 ^ 395).trans_lt (hBLarge x hx))
    (by omega) hCount
  have hRel := core45_near_five_blocks_relative_bound h hS hm4 he4 hb hCore
    hAProd hBProd hALarge (by omega) hTail
  change m ≤ 4 * e + 1227 at hRel
  have haOne : a = 1 := by
    by_contra hNot
    have hmLo : 12530018 ≤ m := by
      rw [hm]
      exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left hpLo 2).trans
        (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ a)))
    have heHi : e ≤ 302642 := by
      rw [he]
      exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_right hq.pos (by omega : d ≤ 2)).trans
        (Nat.pow_le_pow_left (by omega : q ≤ 389) 2))
    omega
  have hdThree : d = 3 := by omega
  have hqCases := eleven_base_at_lt_389 hPerfect hS hm4 he4 h13 hq hqDvd hqHi
  have heHi : e ≤ 14378114 := by
    rw [he, hdThree]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : q ≤ 193) 3)
  exact ⟨haOne, hdThree, hqCases, by omega⟩

private theorem core45_near_coprime_eleven_bases {n b c q z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ u, u.Prime ∧ u ≠ 2 ∧ u ^ 2 ∣ n ↔ u = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hs : (padicValNat 2 n / 2).Prime) (hq : q.Prime) (hz : z.Prime)
    (hqz : q ≠ z) (ht : n.factorization 11 / 2 = q * z) :
    let P := (n.primeFactors.erase 2).filter (fun u => ¬ u ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      (q = 191 ∨ q = 193 ∨ z = 191 ∨ z = 193) ∧ padicValNat 2 n ≤ 4 * n.factorization 11 + 1227 := by
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let P := (n.primeFactors.erase 2).filter (fun u => ¬ u ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → (q = 191 ∨ q = 193 ∨ z = 191 ∨ z = 193) ∧ m ≤ 4 * e + 1227
  intro hCount
  have hm : m = 2 * s ^ 1 := by rw [pow_one]; dsimp only [s, m]; omega
  have he : e = 2 * (q * z) := by dsimp only [e]; omega
  have hsLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hs (dvd_refl s)
  have hPerfect : Erdos1052ElevenExponentExclusions.ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
  have h13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
  have hqDvd : q ∣ e / 2 := ht.symm ▸ dvd_mul_right q z
  have hzDvd : z ∣ e / 2 := ht.symm ▸ dvd_mul_left z q
  have hBaseLo {p : ℕ} (hp : p.Prime) (hpd : p ∣ e / 2) : 191 ≤ p :=
    Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191 hPerfect hS he4 hm4 h13 hp hpd
  have hqLo := hBaseLo hq hqDvd
  have hzLo := hBaseLo hz hzDvd
  have he382 : 382 ≤ e := by
    have := Nat.le_mul_of_pos_right q hz.pos
    omega
  have hqOdd := hq.odd_of_ne_two (by omega)
  have hzOdd := hz.odd_of_ne_two (by omega)
  have hCoprime : q.Coprime z :=
    hq.coprime_iff_not_dvd.mpr fun hDvd => hqz ((Nat.prime_dvd_prime_iff_eq hq hz).mp hDvd)
  have hYDiv : Y ∣ ∏ u ∈ T, u :=
    (dvd_mul_left _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (u : ℕ) (hu : u ∈ T) : u.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1)).1
  have hNo2 : ¬ 2 ∣ Y := fun hDiv =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp
      (mem_of_prime_dvd_prime_product hPrime Nat.prime_two (hDiv.trans hYDiv))).1).1).1 rfl
  have hNo61 : ¬ 61 ∣ Y := by
    intro hDiv
    have h61T := mem_of_prime_dvd_prime_product hPrime (by decide : Nat.Prime 61) (hDiv.trans hYDiv)
    have h61C : ∀ b ∈ partners, 61 ∈ coreWith2179742219647188991 b := by decide +kernel
    exact (Finset.mem_sdiff.mp h61T).2 (h61C b hb)
  have hNo2' : ¬ 2 ∣ (1 + 11 ^ (2 * (q * z))) / 122 := he ▸ hNo2
  have hNo61' : ¬ 61 ∣ (1 + 11 ^ (2 * (q * z))) / 122 := he ▸ hNo61
  obtain ⟨A, hALen, hALarge, hAProd⟩ := binary_blocks_of_prime_power hs hsLo (by decide) hm
  have hOneSmall : q < 389 ∨ z < 389 := by
    by_contra! hBoth
    obtain ⟨B, hBLen, hBLarge, hBProd⟩ :=
      coprime_eleven_prime_seed_blocks_746 hqOdd hzOdd hBoth.1 hBoth.2 hCoprime hNo2' hNo61'
    have hYProd : B.prod = Y := by simpa only [Y, ← he] using hBProd
    exact core45_near_sixteen_no_five_huge_blocks h hS hm4 he4 hb hCore hc hcD he382
      hAProd hYProd
      (fun x hx => (by decide +kernel : (10 : ℕ) ^ 746 ≤ 10 ^ 751).trans_lt (hALarge x hx))
      hBLarge (by omega) (by omega) hCount
  obtain ⟨D, E, F, hSplit, hD, hE, hF, _, _⟩ :=
    coprime_eleven_seed_blocks_with_quotients_large hqOdd hzOdd hqLo hzLo hCoprime hNo2' hNo61'
  let B : List ℕ := [D, E, F]
  have hBProd : B.prod = Y := by
    rw [show Y = (1 + 11 ^ (2 * (q * z))) / 122 by unfold Y; rw [he], hSplit]
    simp [B, mul_assoc]
  have hBLarge (x : ℕ) (hx : x ∈ B) : 10 ^ 266 < x := by
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hSize : (10 : ℕ) ^ 266 ≤ 10 ^ 394 := by decide +kernel
    rcases hx with rfl | rfl | rfl
    · exact hSize.trans_lt hD
    · exact hSize.trans_lt hE
    · exact hSize.trans_lt hF
  obtain ⟨U, r, hTail⟩ := core45_near_five_seed_tail h hS hm4 he4 hb hCore hc hcD he382
    hAProd hBProd
    (fun x hx => (by decide +kernel : (10 : ℕ) ^ 266 ≤ 10 ^ 751).trans_lt (hALarge x hx))
    hBLarge (by simp [B, hALen]) hCount
  refine ⟨?_, core45_near_five_blocks_relative_bound h hS hm4 he4 hb hCore
    hAProd hBProd hALarge (by omega) hTail⟩
  rcases hOneSmall with hqSmall | hzSmall
  · rcases eleven_base_at_lt_389 hPerfect hS hm4 he4 h13 hq hqDvd hqSmall with hEq | hEq
    · exact Or.inl hEq
    · exact Or.inr (Or.inl hEq)
  · exact Or.inr (Or.inr (eleven_base_at_lt_389 hPerfect hS hm4 he4 h13 hz hzDvd hzSmall))

/-- In the five-block prime-power cases only the cubes of 191 and 193
remain on the eleven side. A split with two distinct eleven bases must
include one of those two primes. -/
theorem core45_near_sixteen_refined_half_index_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ u, u.Prime ∧ u ≠ 2 ∧ u ^ 2 ∣ n ↔ u = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun u => ¬ u ∈ ({11} : Finset ℕ))
    let m := padicValNat 2 n
    let e := n.factorization 11
    let s := m / 2
    let t := e / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      (∃ p q a d : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ a ∧ 1 ≤ d ∧ a + d ≤ 3 ∧
        s = p ^ a ∧ t = q ^ d) ∨
      (s.Prime ∧ (t = 191 ^ 3 ∨ t = 193 ^ 3) ∧ m ≤ 57513683) ∨
      (s.Prime ∧ (∃ q z : ℕ, (q = 191 ∨ q = 193) ∧ z.Prime ∧ q ≠ z ∧ t = q * z) ∧
        m ≤ 4 * e + 1227) := by
  intro P m e s t hCount
  rcases core45_near_sixteen_half_index_shapes h hS hm4 he4 hb hCore hc hcD hCount with
    ⟨p, q, a, d, hp, hq, ha, hd, hSum, hs, ht⟩ | ⟨q, z, hs, hq, hz, hqz, ht⟩
  · by_cases hFour : a + d = 4
    · obtain ⟨rfl, rfl, hqCases, hm⟩ :=
        core45_near_prime_power_sum_four h hS hm4 he4 hb hCore hc hcD hp hq ha hd hFour hs ht hCount
      rw [pow_one] at hs
      have hsPrime : s.Prime := by
        change (padicValNat 2 n / 2).Prime
        rwa [hs]
      exact Or.inr (Or.inl ⟨hsPrime, hqCases.imp (fun hq => ht.trans (congrArg (· ^ 3) hq))
        (fun hq => ht.trans (congrArg (· ^ 3) hq)), hm⟩)
    · exact Or.inl ⟨p, q, a, d, hp, hq, ha, hd, by omega, hs, ht⟩
  · obtain ⟨hBase, hm⟩ := core45_near_coprime_eleven_bases h hS hm4 he4 hb hCore hc hcD
      hs hq hz hqz ht hCount
    refine Or.inr (Or.inr ⟨hs, ?_, hm⟩)
    rcases hBase with hqEq | hqEq | hzEq | hzEq
    · exact ⟨q, z, Or.inl hqEq, hz, hqz, ht⟩
    · exact ⟨q, z, Or.inr hqEq, hz, hqz, ht⟩
    · exact ⟨z, q, Or.inl hzEq, hq, hqz.symm, ht.trans (Nat.mul_comm q z)⟩
    · exact ⟨z, q, Or.inr hzEq, hq, hqz.symm, ht.trans (Nat.mul_comm q z)⟩

#print axioms core45_near_sixteen_refined_half_index_cases

end OMA.Erdos1052Z11NearSixteenFiveBlockCases
