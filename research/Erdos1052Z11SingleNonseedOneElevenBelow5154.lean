import Erdos1052Z11SingleNonseedJointObstruction
import Erdos1052Z11SingleNonseedJointResidueCasesBelow5154
import Erdos1052Z11BinarySeedSuccessorCap
import Erdos1052Z11SixLargeElevenWeightBounds
import Erdos1052Z11ExcludeBelow2764
import Erdos1052Z11SixLargeCasesBelow2764

namespace OMA.Erdos1052Z11SingleNonseedOneElevenBelow5154

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeHalfPrime (core45_binary_half_prime_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11ExcludeBelow2764 (core45_eleven_exponent_ge_2894_at_most_six_large)
open OMA.Erdos1052Z11SingleNonseedJointObstruction (no_single_nonseed_of_joint_residue)
open OMA.Erdos1052Z11SingleNonseedJointResidueCases
open OMA.Erdos1052Z11SixLargeElevenWeightBounds
  (core45_small_eleven_successor_weight_le_350 core45_single_large_eleven_seed_successor_bounds)
open OMA.Erdos1052Z11BinarySeedSuccessorCap (binary_seed_successor_weight_le_of_sophie_checks)

/-- Below eleven exponent 5154, a unique large nonseed and a unique
large divisor of the normalized eleven seed cannot occur together. -/
theorem core45_one_large_nonseed_one_large_eleven_ge_5154 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun y => y ∣ Y)).card = 1 → 5154 ≤ e := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun y => y ∣ Y)).card = 1 → 5154 ≤ e
  intro hCount hG hN hYG
  by_contra! heHi
  have heLo := core45_eleven_exponent_ge_2894_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have htMem := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsPrime : s.Prime := core45_binary_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsMod : s % 8 = 1 ∨ s % 8 = 3 := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hmLo : 5314 ≤ m := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmEq : 2 * s = m := by dsimp only [s, m]; omega
  have hsLo : 2503 ≤ s := by omega
  have hsOdd : Odd s := by
    refine ⟨s / 2, ?_⟩
    rcases hsMod with hs | hs <;> omega
  let A := singleNonseedBinaryCutoff e
  let B := (Y + 2 ^ A - 5) / (2 ^ A - 4)
  let cap := sophieWeightCap s
  let M := singleNonseedJointModulus e s
  let BJ := (Y + M - 5) / (M - 4)
  obtain ⟨hMod, hPos, hBound, hRem⟩ := single_nonseed_eleven_binary_residue_below_5154 heLo heHi he4 htMem
  have hALe : A ≤ 8844 := single_nonseed_binary_cutoff_le_below_5154 heLo heHi he4 htMem
  apply no_single_nonseed_of_joint_residue (A := A) (B := B) (cap := cap) (BJoint := BJ)
    h hS hm4 he4 hb hCore (by omega) hMod ⟨hPos,hBound,hRem⟩ hCount hG hN hYG
  · exact core45_small_eleven_successor_weight_le_350 h hS hm4 he4 hb hCore hCount
  · intro y hyG hyY
    obtain ⟨_, _, _, _, _, hWeight⟩ :=
      core45_single_large_eleven_seed_successor_bounds h hS hm4 he4 hb hCore hCount hYG hyG hyY
    exact hWeight
  · intro hmHi p hp hpSeed
    change m ≤ 1408 + (A - 1) at hmHi
    have hsHi : s ≤ 5125 := by omega
    obtain ⟨hMinus, hPlus⟩ :=
      single_nonseed_sophie_residues_below_5154 hsPrime hsLo hsHi hsMod
    have hpRaw : p ∣ 2 ^ (2 * s) + 1 := by rwa [hmEq]
    exact binary_seed_successor_weight_le_of_sophie_checks hsOdd hp hpRaw hMinus hPlus
  · intro hmHi
    have hmBound : 2 * s ≤ 1408 + (A - 1) := by omega
    have hJoint := single_nonseed_joint_residue_below_5154 heLo heHi he4 htMem hsPrime hsLo hsMod hmBound
    let M' : ℕ := 2 ^ (m - 1408) * 11 ^ (e - 80 - 350 - 348 - 4 * cap)
    change 5 ≤ M' ∧ 0 < Y ∧ Y ≤ (M' - 4) * BJ ∧ Y % M' + 4 * BJ < M'
    have hMEq : M' = M := by
      dsimp only [M', M, singleNonseedJointModulus, cap]
      rw [hmEq]
    rw [hMEq]
    exact hJoint

#print axioms core45_one_large_nonseed_one_large_eleven_ge_5154

end OMA.Erdos1052Z11SingleNonseedOneElevenBelow5154
