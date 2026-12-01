import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Erdos1052Z11SuccessorClusterWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseeds_have_eleven_link)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private distinct_mate_of_card_two from Erdos1052Z11Core45SixLargeTwoNonseedLinks

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

/-- The first nonseed has the unique eleven supplier. The second has a binary
supplier or reaches that eleven supplier in one or two steps. -/
theorem core45_six_large_two_nonseed_single_eleven_link_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 2 →
      ∃ y ∈ E, ∃ q ∈ N, ∃ r ∈ N,
        E = {y} ∧ q ≠ r ∧ N = {q, r} ∧ q ∣ y + 1 ∧
          ((∃ p ∈ B, r ∣ p + 1) ∨ r ∣ y + 1 ∨ r ∣ q + 1) := by
  intro P T G m e B E N hCount hG hE hN
  obtain ⟨y, hyE, q, hqN, hqDvd⟩ :=
    core45_six_large_two_nonseeds_have_eleven_link h hS hm4 he4 hb hCore hCount hG hN
  change y ∈ E at hyE
  change q ∈ N at hqN
  have hESingle : E = {y} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyE) (by simp [hE])).symm
  obtain ⟨r, hrN, hqr, hNPair⟩ := distinct_mate_of_card_two hN hqN
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  obtain ⟨hPrimeG, hNext, _, _⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hPartition, _, _, _⟩ :=
    large_seed_support_partition (fun p hp => (hPrimeG p hp).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPartition
  obtain ⟨p, hpG, hrBefore, hrDvd⟩ := hNext r hrN
  change p ∈ G at hpG
  refine ⟨y, hyE, q, hqN, r, hrN, hESingle, hqr, hNPair, hqDvd, ?_⟩
  rcases Finset.mem_union.mp (hPartition ▸ hpG) with hSeed | hpN
  · rcases Finset.mem_union.mp hSeed with hpB | hpE
    · exact Or.inl ⟨p, hpB, hrDvd⟩
    · have hpEq := Finset.mem_singleton.mp (hESingle ▸ hpE)
      exact Or.inr (Or.inl (hpEq ▸ hrDvd))
  · rw [hNPair] at hpN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpN
    have hpEq : p = q := by omega
    exact Or.inr (Or.inr (hpEq ▸ hrDvd))

/-- When both nonseeds reach the unique eleven factor, its successor bounds
their total binary weight. A separate binary supplier adds at most the
binary block's supplier bound. -/
theorem core45_six_large_two_nonseed_weight_le_of_single_eleven {n b L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 2 →
      (1 + 11 ^ e) / 122 + 1 ≤ 2 ^ L →
      (∑ p ∈ N, w p) ≤ m / 4 + 5 + L ∧
        ((∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) → (∑ p ∈ N, w p) ≤ L + 2) := by
  intro P T G m e B E N w hCount hG hE hN hCap
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  obtain ⟨y, hyE, q, hqN, r, hrN, _, hqr, hNPair, hqDvd, hLink⟩ :=
    core45_six_large_two_nonseed_single_eleven_link_cases h hS hm4 he4 hb hCore hCount hG hE hN
  change y ∈ E at hyE
  change q ∈ N at hqN
  change r ∈ N at hrN
  change N = {q, r} at hNPair
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqN
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) := hP p (hGP hp)
  have hyBig : 122 < y := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyRaw : y ∣ 1 + 11 ^ e :=
    (eleven_normalized_dvd_iff he4 (hPrimeG y hyG).1 hyBig).mp (Finset.mem_filter.mp hyE).2
  have hyFresh : y ∉ N := fun hy => (Finset.mem_filter.mp hy).2.2 hyRaw
  have hyCap : y + 1 ≤ (2 : ℕ) ^ L := by
    have hPow : (11 : ℕ) ^ 2 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have hYPos : 0 < (1 + (11 : ℕ) ^ e) / 122 := Nat.div_pos (by omega) (by decide)
    exact (Nat.succ_le_succ (Nat.le_of_dvd hYPos (Finset.mem_filter.mp hyE).2)).trans hCap
  rcases hLink with ⟨p, hpB, hrDvd⟩ | hBoth
  · change p ∈ B at hpB
    have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpB
    have hrWeight : w r ≤ m / 4 + 5 := by
      by_contra! hHeavy
      change m / 4 + 5 < padicValNat 2 (r + 1) at hHeavy
      have hpRaw : p ∣ 2 ^ m + 1 :=
        (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
      exact high_weight_nonseed_supplier_not_binary hm4 (by omega) (hPrimeG r hrG).1.pos
        (hPrimeG p hpG).1 hrDvd (by omega) hpRaw
    have hqWeight : w q ≤ L := by
      obtain ⟨hqPrime, hqTwo⟩ := hPrimeG q hqG
      obtain ⟨hyPrime, hyTwo⟩ := hPrimeG y hyG
      have hTwice := two_mul_le hqPrime hqTwo hyPrime hyTwo hqDvd
      have hqBefore : q + 1 ≤ y + 1 := by omega
      have hQPow : (2 : ℕ) ^ w q ∣ q + 1 := pow_padicValNat_dvd
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        ((Nat.le_of_dvd (Nat.succ_pos q) hQPow).trans (hqBefore.trans hyCap))
    constructor
    · rw [hNPair, Finset.sum_pair hqr]
      omega
    · exact fun hNo => (hNo p hpB r hrN hrDvd).elim
  · have hC : (∑ p ∈ N, w p) ≤ L + 2 := by
      have hNext (p : ℕ) (hp : p ∈ N) : ∃ s ∈ insert y N, p ∣ s + 1 := by
        rcases Finset.mem_insert.mp (hNPair ▸ hp) with rfl | hpR
        · exact ⟨y, Finset.mem_insert_self _ _, hqDvd⟩
        · obtain rfl := Finset.mem_singleton.mp hpR
          exact hBoth.elim
            (fun hDvd => ⟨y, Finset.mem_insert_self _ _, hDvd⟩)
            (fun hDvd => ⟨q, Finset.mem_insert_of_mem hqN, hDvd⟩)
      have hPrime (p : ℕ) (hp : p ∈ N) := hPrimeG p (Finset.mem_of_mem_filter _ hp)
      have hCluster := successor_cluster_weight_le (fun p hp => (hPrime p hp).1)
        (fun p hp => (hPrime p hp).1.odd_of_ne_two (hPrime p hp).2) hyFresh hNext hyCap
      simpa only [hN] using hCluster
    exact ⟨hC.trans (by omega), fun _ => hC⟩

/-- A binary exponent bound for the successor of a divisor of the normalized
eleven seed. Blocks of thirteen use the inequality `11 ^ 26 ≤ 2 ^ 90`. -/
def elevenTerminalExponent (e : ℕ) : ℕ :=
  7 * (e / 2) - (e / 2) / 13 - 6

theorem eleven_normalized_successor_le_pow {e : ℕ} (heLo : 2 ≤ e) (heEven : e % 2 = 0) :
    (1 + (11 : ℕ) ^ e) / 122 + 1 ≤ 2 ^ elevenTerminalExponent e := by
  let t := e / 2
  let d := t / 13
  let r := t % 13
  have ht : t = 13 * d + r := by dsimp [d, r]; omega
  have he : e = 2 * t := by dsimp [t]; omega
  have hN : 7 * t - d = 90 * d + 7 * r := by omega
  have hPower : (11 : ℕ) ^ e ≤ 2 ^ (7 * t - d) := calc
    _ = ((11 : ℕ) ^ 2) ^ (13 * d + r) := by rw [← ht, ← pow_mul, ← he]
    _ = ((11 : ℕ) ^ 26) ^ d * ((11 : ℕ) ^ 2) ^ r := by
      rw [pow_add, pow_mul ((11 : ℕ) ^ 2) 13 d, ← pow_mul (11 : ℕ) 2 13]
    _ ≤ ((2 : ℕ) ^ 90) ^ d * ((2 : ℕ) ^ 7) ^ r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul (2 : ℕ) 90 d, ← pow_mul (2 : ℕ) 7 r, ← pow_add, hN]
  have hExp : 7 * t - d = 6 + elevenTerminalExponent e := by
    change 7 * t - d = 6 + (7 * t - d - 6)
    have htPos : 0 < t := by dsimp [t]; omega
    have hd : d ≤ t := Nat.div_le_self _ _
    omega
  have hScaled : (11 : ℕ) ^ e ≤ 64 * 2 ^ elevenTerminalExponent e := by
    have hSix : (2 : ℕ) ^ 6 = 64 := by decide
    simpa only [hExp, pow_add, hSix] using hPower
  have hPos : 0 < (2 : ℕ) ^ elevenTerminalExponent e := Nat.pow_pos (by decide)
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < (122 : ℕ))).mpr (by omega))

/-- A single large eleven factor and two large nonseeds exclude the two
small eleven exponents. The remaining bounds retain the savings from
each small eleven factor. -/
theorem core45_six_large_two_nonseed_eleven_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 2 →
      838 ≤ e ∧
      m + 149 * U.card ≤ m / 4 + 2488 + elevenTerminalExponent e ∧
      ((∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) →
        m + 149 * U.card ≤ 2485 + elevenTerminalExponent e) := by
  intro P T S G m e B E N U hCount hG hE hN
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hW, hNoB⟩ := core45_six_large_two_nonseed_weight_le_of_single_eleven
    h hS hm4 he4 hb hCore hCount hG hE hN
    (eleven_normalized_successor_le_pow (e := e) (by omega) (by omega))
  obtain ⟨hU, hVal⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U.card ≤ 20 - G.card at hU
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
    ∑ p ∈ N, w p at hVal
  change (∑ p ∈ N, w p) ≤ m / 4 + 5 + elevenTerminalExponent e at hW
  have hBudget : m + 149 * U.card ≤ 2483 + ∑ p ∈ N, w p := by omega
  have hMixed : m + 149 * U.card ≤ m / 4 + 2488 + elevenTerminalExponent e := by omega
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  change e = 382 ∨ e = 386 ∨ 838 ≤ e at heCases
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  refine ⟨?_, hMixed, ?_⟩
  · by_contra! heSmall
    have hSmall : e ≤ 386 := by omega
    have hTerm : elevenTerminalExponent e ≤ 1351 := by unfold elevenTerminalExponent; omega
    omega
  · intro hNo
    have hTight := hNoB hNo
    change (∑ p ∈ N, w p) ≤ elevenTerminalExponent e + 2 at hTight
    omega

#print axioms core45_six_large_two_nonseed_single_eleven_link_cases
#print axioms core45_six_large_two_nonseed_weight_le_of_single_eleven
#print axioms eleven_normalized_successor_le_pow
#print axioms core45_six_large_two_nonseed_eleven_bounds

end OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound
