import Erdos1052Z11NonseedWeightsThrough2558
import Erdos1052Z11FarElevenWeightBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleNonseedJointObstruction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NonseedWeightsThrough2558 (core45_single_large_nonseed_of_residue)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- The other large exterior primes divide the binary seed. Their successor
weights, together with the unique large eleven divisor and nonseed, account
for the eleven valuation outside the core and the small exteriors. -/
theorem single_nonseed_successor_budget {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hry : r < y) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    G.card ≤ 6 → N = {r} → y ∈ G → y ∣ Y → (G.filter (fun p => p ∣ Y)).card = 1 →
    (∑ p ∈ S, padicValNat 11 (p + 1)) ≤ 350 → padicValNat 11 (y + 1) ≤ 348 →
    0 < r ∧ padicValNat 11 (r + 1) ≤ e ∧
      ∃ B : Finset ℕ, B.card ≤ 4 ∧ (∀ p ∈ B, p.Prime ∧ p ∣ 2 ^ m + 1) ∧
        e ≤ 778 + (∑ p ∈ B, padicValNat 11 (p + 1)) + padicValNat 11 (r + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  change G.card ≤ 6 → N = {r} → y ∈ G → y ∣ Y → (G.filter (fun p => p ∣ Y)).card = 1 →
    (∑ p ∈ S, W p) ≤ 350 → W y ≤ 348 → 0 < r ∧ W r ≤ e ∧
      ∃ B : Finset ℕ, B.card ≤ 4 ∧ (∀ p ∈ B, p.Prime ∧ p ∣ 2 ^ m + 1) ∧
        e ≤ 778 + (∑ p ∈ B, W p) + W r
  intro hG hrEq hyG hyY hYG hSmall hyBound
  have hrG : r ∈ G :=
    (Finset.mem_filter.mp (hrEq.symm ▸ Finset.mem_singleton_self r)).1
  have hyG' : y ∈ G.erase r := Finset.mem_erase.mpr ⟨hry.ne.symm, hyG⟩
  obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hYG
  have hyz : y = z := by
    have hyMem : y ∈ G.filter (fun p => p ∣ Y) := Finset.mem_filter.mpr ⟨hyG, hyY⟩
    simpa only [hzEq, Finset.mem_singleton] using hyMem
  have hYUnique : G.filter (fun p => p ∣ Y) = {y} := hyz ▸ hzEq
  let nonterminal := (G.erase r).erase y
  have hCard := Finset.card_erase_of_mem hyG'
  rw [Finset.card_erase_of_mem hrG] at hCard
  have hCardBound : nonterminal.card ≤ 4 := by dsimp only [nonterminal]; omega
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hBinary (p : ℕ) (hp : p ∈ nonterminal) : p.Prime ∧ p ∣ 2 ^ m + 1 := by
    obtain ⟨hpy, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpr, hpG⟩ := Finset.mem_erase.mp hp'
    have hpP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpG).1).1
    have hpPrime := (hP p hpP).1
    refine ⟨hpPrime, ?_⟩
    by_contra hpB
    have hpRaw : p ∣ 1 + 11 ^ e := by
      by_contra hpNotY
      have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG, hpB, hpNotY⟩
      exact hpr (by simpa only [hrEq, Finset.mem_singleton] using hpN)
    have hpLo : 122 < p := (by decide +kernel : (122 : ℕ) ≤ 10^45).trans_lt
      (Finset.mem_filter.mp hpG).2
    have hpY := (eleven_normalized_dvd_iff he4 hpPrime hpLo).2 hpRaw
    have hpYMem : p ∈ G.filter (fun y => y ∣ Y) := Finset.mem_filter.mpr ⟨hpG, hpY⟩
    exact hpy (by simpa only [hYUnique, Finset.mem_singleton] using hpYMem)
  have hGSplit := (Finset.sum_erase_add G W hrG)
  have hG'Split := (Finset.sum_erase_add (G.erase r) W hyG')
  change (∑ p ∈ nonterminal, W p) + W y = ∑ p ∈ G.erase r, W p at hG'Split
  have hSplit : (∑ p ∈ S, W p) + (∑ p ∈ G, W p) = ∑ p ∈ T, W p := by
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) W
  have heWeight : e = ∑ p ∈ P, W p := core45_eleven_weight_eq hP E hm4 he4
  rw [← Finset.sum_sdiff (f := W) hCP] at heWeight
  change e = (∑ p ∈ T, W p) + ∑ p ∈ C, W p at heWeight
  rw [← hSplit] at heWeight
  have hCoreWeight : (∑ p ∈ C, W p) ≤ 80 := core45_eleven_successor_weight_le hb

  have hrPos : 0 < r := (hP r (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrG).1).1).1.pos
  exact ⟨hrPos, by omega, nonterminal, hCardBound, hBinary, by omega⟩

/-- When there is only one large prime of the eleven seed, the successor
of the unique large nonseed must carry both remaining powers. -/
theorem no_single_nonseed_of_joint_residue {n b A B cap BJoint : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmLo : 5006 ≤ padicValNat 2 n) (hMod : 5 ≤ (2 : ℕ) ^ A)
    (hResidue : let Y := (1 + 11 ^ n.factorization 11) / 122
      0 < Y ∧ Y ≤ ((2 : ℕ) ^ A - 4) * B ∧ Y % (2 ^ A) + 4 * B < 2 ^ A) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let M := 2 ^ (m - 1408) * 11 ^ (e - 80 - 350 - 348 - 4 * cap)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun y => y ∣ Y)).card = 1 →
    (∑ p ∈ S, padicValNat 11 (p + 1)) ≤ 350 →
    (∀ y ∈ G, y ∣ Y → padicValNat 11 (y + 1) ≤ 348) →
    (m ≤ 1408 + (A - 1) → ∀ p : ℕ, p.Prime → p ∣ 2 ^ m + 1 →
      padicValNat 11 (p + 1) ≤ cap) →
    (m ≤ 1408 + (A - 1) →
      5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * BJoint ∧ Y % M + 4 * BJoint < M) → False := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  let j := e - 80 - 350 - 348 - 4 * cap
  let M := 2 ^ (m - 1408) * 11 ^ j
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun y => y ∣ Y)).card = 1 →
    (∑ p ∈ S, W p) ≤ 350 → (∀ y ∈ G, y ∣ Y → W y ≤ 348) →
    (m ≤ 1408 + (A - 1) → ∀ p : ℕ, p.Prime → p ∣ 2 ^ m + 1 → W p ≤ cap) →
    (m ≤ 1408 + (A - 1) →
      5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * BJoint ∧ Y % M + 4 * BJoint < M) → False
  intro hCount hG hN hYG hSmall hYCap hBCap hJoint
  obtain ⟨r, hrEq, hrWeight, y, hyG, hry, hrDvd, hyY, _⟩ :=
    core45_single_large_nonseed_of_residue h hS hm4 he4 hb hCore hmLo hMod hResidue
      hCount hG hN
  change N = {r} at hrEq
  change y ∈ G at hyG
  change y ∣ Y at hyY
  obtain ⟨_, _, _, _, _, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  change m ≤ 1408 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  rw [hrEq, Finset.sum_singleton] at hBudget
  have hmHi : m ≤ 1408 + (A - 1) := by omega
  obtain ⟨_, _, B', hCard, hBinary, heBound⟩ :=
    single_nonseed_successor_budget h hS hm4 he4 hb hCore hry hG hrEq hyG hyY hYG
      hSmall (hYCap y hyG hyY)
  change e ≤ 778 + (∑ p ∈ B', W p) + W r at heBound
  have hWeight : (∑ p ∈ B', W p) ≤ 4 * cap := calc
    _ ≤ ∑ _ ∈ B', cap := Finset.sum_le_sum fun p hp =>
      hBCap hmHi p (hBinary p hp).1 (hBinary p hp).2
    _ = B'.card * cap := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hCard
  have hj : j ≤ W r := by dsimp only [j]; omega
  have hDvdTwo : (2 : ℕ) ^ (m - 1408) ∣ r + 1 :=
    (pow_dvd_pow 2 (by omega : m - 1408 ≤ padicValNat 2 (r + 1))).trans pow_padicValNat_dvd
  have hDvdEleven : (11 : ℕ) ^ j ∣ r + 1 :=
    (pow_dvd_pow 11 hj).trans pow_padicValNat_dvd
  have hCoprime : (2 : ℕ).Coprime 11 := by decide
  have hDvd : M ∣ r + 1 := (hCoprime.pow _ _).mul_dvd_of_dvd_of_dvd hDvdTwo hDvdEleven
  obtain ⟨hM, hYPos, hYBound, hYRem⟩ := hJoint hmHi
  exact no_terminal_of_chain_of_residue hM hDvd hYPos hYBound hYRem hyY (Or.inl ⟨hry, hrDvd⟩)

#print axioms single_nonseed_successor_budget
#print axioms no_single_nonseed_of_joint_residue

end OMA.Erdos1052Z11SingleNonseedJointObstruction
