import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11SixLargeShortEleven

namespace OMA.Erdos1052Z11FiveLargeSupportDistribution

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private theorem prime_dvd_quotient_iff {p d a : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hSmall : d < p) (hdDvd : d ∣ a) :
    p ∣ a / d ↔ p ∣ a := by
  refine ⟨fun h => h.trans (Nat.div_dvd_of_dvd hdDvd), ?_⟩
  intro h
  have hMul : p ∣ d * (a / d) := by rwa [Nat.mul_div_cancel' hdDvd]
  exact (hp.dvd_mul.mp hMul).resolve_left fun hpd => hSmall.not_ge (Nat.le_of_dvd hd hpd)

/-- A prime greater than five divides the binary seed exactly when it divides its quotient. -/
theorem binary_normalized_dvd_iff {m p : ℕ} (hm4 : m % 4 = 2)
    (hp : p.Prime) (hpBig : 5 < p) :
    p ∣ (2 ^ m + 1) / 5 ↔ p ∣ 2 ^ m + 1 :=
  prime_dvd_quotient_iff hp (by decide) hpBig (five_dvd_binary_seed hm4)

/-- A prime greater than \(122\) divides the eleven seed exactly when it divides its quotient. -/
theorem eleven_normalized_dvd_iff {e p : ℕ} (he4 : e % 4 = 2)
    (hp : p.Prime) (hpBig : 122 < p) :
    p ∣ (1 + 11 ^ e) / 122 ↔ p ∣ 1 + 11 ^ e := by
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  exact prime_dvd_quotient_iff hp (by decide) hpBig h122

/-- The two normalized seed supports and primes dividing neither raw seed
partition any set of primes above \(122\) when the quotients are coprime. -/
theorem large_seed_support_partition {G : Finset ℕ} {m e : ℕ}
    (hPrime : ∀ p ∈ G, p.Prime) (hBig : ∀ p ∈ G, 122 < p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hCoprime : Nat.Coprime ((2 ^ m + 1) / 5) ((1 + 11 ^ e) / 122)) :
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N := by
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change X.Coprime Y at hCoprime
  change G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N
  have hBinary (p : ℕ) (hp : p ∈ G) : p ∣ X ↔ p ∣ 2 ^ m + 1 :=
    binary_normalized_dvd_iff hm4 (hPrime p hp) ((by decide : 5 ≤ 122).trans_lt (hBig p hp))
  have hEleven (p : ℕ) (hp : p ∈ G) : p ∣ Y ↔ p ∣ 1 + 11 ^ e :=
    eleven_normalized_dvd_iff he4 (hPrime p hp) (hBig p hp)
  refine ⟨Finset.Subset.antisymm ?_ ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hpX : p ∣ X
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpX⟩))
    by_cases hpY : p ∣ Y
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpY⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hp, fun h => hpX ((hBinary p hp).mpr h), fun h => hpY ((hEleven p hp).mpr h)⟩)
  · exact Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  · apply Finset.disjoint_left.mpr
    intro p hpB hpE
    obtain ⟨hp, hpX⟩ := Finset.mem_filter.mp hpB
    have hpY := (Finset.mem_filter.mp hpE).2
    exact (hPrime p hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hpY).symm hpX
  · exact Finset.disjoint_left.mpr fun p hpB hpN =>
      (Finset.mem_filter.mp hpN).2.1 ((hBinary p (Finset.mem_filter.mp hpB).1).mp
        (Finset.mem_filter.mp hpB).2)
  · exact Finset.disjoint_left.mpr fun p hpE hpN =>
      (Finset.mem_filter.mp hpN).2.2 ((hEleven p (Finset.mem_filter.mp hpE).1).mp
        (Finset.mem_filter.mp hpE).2)

/-- For at most eighteen exterior primes and five large ones, both binary
blocks, the eleven seed, and a nonseed prime occupy distinct large positions. -/
theorem core45_five_large_support_distribution {n b : ℕ}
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
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 →
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 2 ∧ N.card = 1) ∨
      (B.card = 3 ∧ E.card = 1 ∧ N.card = 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 5 →
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 2 ∧ N.card = 1) ∨
      (B.card = 3 ∧ E.card = 1 ∧ N.card = 1)
  intro hCount hGCount
  have hGCard : G.card = 5 := hGCount.antisymm
    (core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount)
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hCover, hBE, hBN, hEN⟩ :
      G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition hPrime hBig hm4 he4 hCoprime
  have hSum : B.card + E.card + N.card = 5 := by
    calc
      _ = ((B ∪ E) ∪ N).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
          Finset.card_union_of_disjoint hBE]
      _ = G.card := congrArg Finset.card hCover.symm
      _ = 5 := hGCard
  have heHigh := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hGCount
  obtain ⟨r, hr, u, hu, v, hv, y, hy, hDistinct, hrBig, hrNoBinary, hrNoEleven,
      huSeed, hvSeed, hySeed, huBig, hvBig, hyBig⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have huv : u ≠ v := by
    intro hEq
    subst v
    simp at hDistinct
  have hrG : r ∈ G :=
    Finset.mem_filter.mpr ⟨hr, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig⟩
  have huG : u ∈ G :=
    Finset.mem_filter.mpr ⟨hu, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt huBig⟩
  have hvG : v ∈ G :=
    Finset.mem_filter.mpr ⟨hv, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt hvBig⟩
  have hyG : y ∈ G := Finset.mem_filter.mpr
    ⟨hy, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt (hyBig heHigh)⟩
  have memBinary {p : ℕ} (hp : p ∈ G) (hDiv : p ∣ 2 ^ m + 1) : p ∈ B :=
    Finset.mem_filter.mpr ⟨hp, (binary_normalized_dvd_iff hm4 (hPrime p hp)
      ((by decide : 5 ≤ 122).trans_lt (hBig p hp))).mpr hDiv⟩
  have hyE : y ∈ E := Finset.mem_filter.mpr
    ⟨hyG, (eleven_normalized_dvd_iff he4 (hPrime y hyG) (hBig y hyG)).mpr hySeed⟩
  have hrN : r ∈ N := Finset.mem_filter.mpr ⟨hrG, hrNoBinary, hrNoEleven⟩
  have hBinaryMin : 2 ≤ B.card := by
    rw [← Finset.card_pair_eq_two_iff.mpr huv]
    exact Finset.card_le_card
      (Finset.insert_subset (memBinary huG huSeed) (Finset.singleton_subset_iff.mpr (memBinary hvG hvSeed)))
  have hElevenMin : 1 ≤ E.card := Finset.one_le_card.mpr ⟨y, hyE⟩
  have hNonseedMin : 1 ≤ N.card := Finset.one_le_card.mpr ⟨r, hrN⟩
  omega

#print axioms binary_normalized_dvd_iff
#print axioms eleven_normalized_dvd_iff
#print axioms large_seed_support_partition
#print axioms core45_five_large_support_distribution

end OMA.Erdos1052Z11FiveLargeSupportDistribution
