import Erdos1052Z11TwoBinarySuccessorCongruence
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OffSingletonBinarySupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinarySuccessorCongruence (core45_two_large_binary_forces_binary_supplier)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_eleven_supplier_of_five_large)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- For two large binary divisors and two large nonseed primes, deleting one
binary divisor leaves enough successors to cover the nonseed product. -/
theorem core45_off_singleton_binary_supplier {n b : ℕ}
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
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → B.card = 2 → N.card = 2 →
      ∃ u ∈ B, (∏ r ∈ N, r) ∣ ∏ p ∈ G \ ({u} : Finset ℕ), (p + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 5 → B.card = 2 → N.card = 2 →
    ∃ u ∈ B, (∏ r ∈ N, r) ∣ ∏ p ∈ G \ ({u} : Finset ℕ), (p + 1)
  intro hCount hG hB hN
  obtain ⟨rOff, hrOff, ⟨x, hxB, hxDvd⟩, hOnlyBinary⟩ :=
    core45_two_large_binary_forces_binary_supplier h hS hm4 he4 hb hCore hCount hG hB
  have he838 := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨r, hrG, y, hyG, hrNoB, hrNoV, hyV, _, _, hPath⟩ :=
    core45_eleven_supplier_of_five_large h hS hm4 he4 hb hCore he838 hCount hG
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP {p : ℕ} (hp : p ∈ G) : p ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1
  have hrN : r ∈ N := Finset.mem_filter.mpr ⟨hrG, hrNoB, hrNoV⟩
  have hrOutside : ∃ z ∈ G \ B, r ∣ z + 1 := by
    rcases hPath with hDirect | ⟨q, hqG, _, _, hrDvd, hqDvd⟩
    · refine ⟨y, Finset.mem_sdiff.mpr ⟨hyG, ?_⟩, hDirect⟩
      intro hyB
      have hyPrime := (hP y (hGP hyG)).1
      have hyBig : 122 < y := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt
        (Finset.mem_filter.mp hyG).2
      have hyNorm := (eleven_normalized_dvd_iff he4 hyPrime hyBig).mpr hyV
      have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
      exact hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyNorm).symm
        (Finset.mem_filter.mp hyB).2
    · refine ⟨q, Finset.mem_sdiff.mpr ⟨hqG, ?_⟩, hrDvd⟩
      intro hqB
      have hqP := hGP hqG
      obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
      have hq11 : q ∉ ({11} : Finset ℕ) := (Finset.mem_filter.mp hqP).2
      have hqRaw : q ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hqB).2.trans
        (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
      have hNoDual := (facts hP (supported_eleven (e := e)) hBalance).2.2.2.1
      exact hNoDual q hqPrime hqTwo hq11 hqRaw y (hGP hyG) hqDvd
  obtain ⟨z, hzOff, hzDvd⟩ := hrOutside
  have hrNe : rOff ≠ r := by
    intro hEq
    exact (Finset.mem_sdiff.mp hzOff).2
      (hOnlyBinary z (Finset.mem_sdiff.mp hzOff).1 (by simpa only [hEq] using hzDvd))
  obtain ⟨u, huB, hux⟩ := Finset.exists_mem_ne (s := B) (by omega : 1 < B.card) x
  have hxKept : x ∈ G \ ({u} : Finset ℕ) := Finset.mem_sdiff.mpr
    ⟨Finset.mem_of_mem_filter _ hxB, fun hxU => hux (Finset.mem_singleton.mp hxU).symm⟩
  have hzKept : z ∈ G \ ({u} : Finset ℕ) := by
    obtain ⟨hzG, hzNoB⟩ := Finset.mem_sdiff.mp hzOff
    exact Finset.mem_sdiff.mpr ⟨hzG, fun hzU =>
      hzNoB ((Finset.mem_singleton.mp hzU).symm ▸ huB)⟩
  have hSub : ({rOff, r} : Finset ℕ) ⊆ N :=
    Finset.insert_subset hrOff (Finset.singleton_subset_iff.mpr hrN)
  have hNEq : N = {rOff, r} :=
    (Finset.eq_of_subset_of_card_le hSub (by rw [hN, Finset.card_pair hrNe])).symm
  have hrOffPrime := (hP rOff (hGP (Finset.mem_of_mem_filter _ hrOff))).1
  have hrPrime := (hP r (hGP hrG)).1
  refine ⟨u, huB, ?_⟩
  rw [hNEq, Finset.prod_pair hrNe]
  exact ((Nat.coprime_primes hrOffPrime hrPrime).mpr hrNe).mul_dvd_of_dvd_of_dvd
    (hxDvd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hxKept))
    (hzDvd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hzKept))

end OMA.Erdos1052Z11OffSingletonBinarySupplier
