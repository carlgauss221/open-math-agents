import Erdos1052Z11FarPrefixSeedExclusions
import Erdos1052Z11NearPrefixSeedCandidates
import Erdos1052Z11NearSecondExterior
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrefixSeedExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45 (least_prime_cases)
open OMA.Erdos1052Z11NearSecondExterior (near_second_exterior_cases)
open OMA.Erdos1052Z11NearPrefixSeedCandidates
  (nearPrefixCandidates near_candidate_not_dvd_binary near_candidate_dvd_eleven_eq)
open OMA.Erdos1052Z11FarSeedIndex842465452428012702013 (eleven_early_candidate_forces_index)
open OMA.Erdos1052Z11Core45SeedSmallOrders
  (binary_small_prime_not_dvd eleven_small_orders_not_dvd five_dvd_binary_seed
    sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11Core45ElevenIndicesBelow97
  (fourteen_exterior_and_seed_bounds core45_eleven_not_dvd_of_witness)
open OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors
  (core45_binary_2426_and_half_prime_or_ge_2942738)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarPrefixSeedExclusions
  (far_three_prefix_seed_sources large_exterior_of_three_seed_free)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

/-- In the four close profiles, the close prime and the next two minima
cannot divide either seed when the eleven exponent is below 838. -/
theorem near_first_three_seed_free {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (heSmall : n.factorization 11 < 838) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    c ∈ T ∧ ∃ p ∈ T, ∃ q ∈ T, c < p ∧ p < q ∧
      ∀ u ∈ ({c, p, q} : Finset ℕ),
        ¬ u ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ u ∣ 1 + 11 ^ n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨first, hFirst, _, hMin, hClose⟩ := least_prime_cases h hS hm4 he4 hb hCore
  have hFirstEq : first = c := hClose c hc hcD
  subst first
  have hcT : c ∈ T := hFirst
  obtain ⟨p, hp, q, hq, hpList, hqList, hpq, _, _, _⟩ :=
    near_second_exterior_cases h hS hm4 he4 hb hCore hc hcD
  have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,
    fun hpc => (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_of_mem hpc)⟩
  have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1,
    fun hqc => (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqc))⟩
  have hcp : c < p := lt_of_le_of_ne (hMin p hpT)
    (fun hEq => (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert.mpr (Or.inl hEq.symm)))
  have heLo := (fourteen_exterior_and_seed_bounds h hS hm4 he4 hb hCore).2.2
  have hePos : 0 < n.factorization 11 := (by decide : 0 < 194).trans_le heLo
  have hm3 : ¬ 3 ∣ padicValNat 2 n :=
    binary_small_prime_not_dvd h hS hm4 he4 hb hCore (by decide) (by decide) (by decide)
  have hm11 : ¬ 11 ∣ padicValNat 2 n :=
    binary_small_prime_not_dvd h hS hm4 he4 hb hCore (by decide) (by decide) (by decide)
  have hm31 : ¬ 31 ∣ padicValNat 2 n :=
    binary_small_prime_not_dvd h hS hm4 he4 hb hCore (by decide) (by decide) (by decide)
  have he3 : ¬ 3 ∣ n.factorization 11 :=
    eleven_small_orders_not_dvd h hS hm4 he4 hb hCore (by decide)
  have hFactorAbsent : ∀ b ∈ partners, ∀ t ∈ coreWith2179742219647188991 b,
      ¬ t ∣ 212601841 := by decide +kernel
  have he5 : ¬ 5 ∣ n.factorization 11 :=
    core45_eleven_not_dvd_of_witness h hS hm4 he4 hb hCore
      (j := 5) (d := 212601841) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hFactorAbsent b hb)
  have heEven : n.factorization 11 % 2 = 0 := by omega
  have he439 : ¬ 439 ∣ n.factorization 11 := by
    intro heD
    have hBoth : 878 ∣ n.factorization 11 :=
      (by decide : Nat.Coprime 2 439).mul_dvd_of_dvd_of_dvd (by omega) heD
    exact heSmall.not_ge ((by decide : 838 ≤ 878).trans (Nat.le_of_dvd hePos hBoth))
  have heNoIndex : ¬ 70205454369001058501 ∣ n.factorization 11 := by
    intro hD
    exact heSmall.not_ge ((by decide : 838 ≤ 70205454369001058501).trans (Nat.le_of_dvd hePos hD))
  have classified (u : ℕ) (huP : u ∈ P) (huList : u ∈ nearPrefixCandidates b c) :
      ¬ u ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ u ∣ 1 + 11 ^ n.factorization 11 := by
    have huPrime := (hP u huP).1
    refine ⟨near_candidate_not_dvd_binary hb hc huList huPrime (by omega) hm3 hm11 hm31, ?_⟩
    intro huF
    have hEq := near_candidate_dvd_eleven_eq hb hc huList huPrime heEven he3 he5 he439 huF
    subst u
    exact heNoIndex (eleven_early_candidate_forces_index huPrime huF)
  have hcList : c ∈ nearPrefixCandidates b c := Finset.mem_insert_self _ _
  have hpCatalog : p ∈ nearPrefixCandidates b c :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hpList)
  have hqCatalog : q ∈ nearPrefixCandidates b c :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpList, hqList⟩))
  refine ⟨hcT, p, hpT, q, hqT, hcp, hpq, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with hEq | hEq | hEq
  · subst t
    exact classified c (Finset.mem_sdiff.mp hcT).1 hcList
  · subst t
    exact classified p (Finset.mem_sdiff.mp hpT).1 hpCatalog
  · subst t
    exact classified q (Finset.mem_sdiff.mp hqT).1 hqCatalog

private theorem three_element_subset {T : Finset ℕ} {p q r : ℕ}
    (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) (hpq : p < q) (hqr : q < r) :
    ({p,q,r} : Finset ℕ) ⊆ T ∧ ({p,q,r} : Finset ℕ).card = 3 := by
  refine ⟨?_, by simp [hpq.ne, hqr.ne, (hpq.trans hqr).ne]⟩
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact hr

/-- The first three exterior primes can be omitted when forming either
seed quotient in the range below 838 for the exponent of eleven. -/
theorem core45_three_seed_free_prefix {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 < 838) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ U ⊆ T, U.card = 3 ∧ ∀ u ∈ U,
      ¬ u ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ u ∣ 1 + 11 ^ n.factorization 11 := by
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨hcT, p, hp, q, hq, hcp, hpq, hNo⟩ :=
      near_first_three_seed_free h hS hm4 he4 hb hCore hc hcD heSmall
    obtain ⟨hU,hCard⟩ := three_element_subset hcT hp hq hcp hpq
    exact ⟨{c,p,q}, hU, hCard, hNo⟩
  have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hNear ⟨c,hc,hcD⟩
  obtain ⟨p, hp, q, hq, r, hr, hpq, hqr, _, _, _, hNo⟩ :=
    far_three_prefix_seed_sources h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hU,hCard⟩ := three_element_subset hp hq hr hpq hqr
  have he := (fourteen_exterior_and_seed_bounds h hS hm4 he4 hb hCore).2.2
  have hePos : 0 < n.factorization 11 := (by decide : 0 < 194).trans_le he
  refine ⟨{p,q,r}, hU, hCard, fun u hu => ⟨(hNo u hu).1, ?_⟩⟩
  intro huF
  have heDvd := ((hNo u hu).2 huF).2
  exact heSmall.not_ge ((by decide : 838 ≤ 70205454369001058501).trans (Nat.le_of_dvd hePos heDvd))

/-- The necessary largest exterior prime in the fourteen-prime window,
including both cores and both close choices. -/
theorem core45_large_exterior_at_fourteen_all_profiles {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ p ∈ T, 10 ^ 84 < p ∧ (382 ≤ n.factorization 11 → 10 ^ 102 < p) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 14 → ∃ p ∈ T, 10 ^ 84 < p ∧ (382 ≤ e → 10 ^ 102 < p)
  intro hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hT (u : ℕ) (hu : u ∈ T) : u.Prime := (hP u (Finset.mem_sdiff.mp hu).1).1
  have hm : 2426 ≤ m :=
    (core45_binary_2426_and_half_prime_or_ge_2942738 h hS hm4 he4 hb hCore).1
  have he : 194 ≤ e := (fourteen_exterior_and_seed_bounds h hS hm4 he4 hb hCore).2.2
  have hDvd := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  refine large_exterior_of_three_seed_free (m := m) (e := e) hT hCount hm he hDvd ?_
  intro heSmall
  obtain ⟨U, hU, hCard, hNo⟩ := core45_three_seed_free_prefix h hS hm4 he4 hb hCore heSmall
  have hBX : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hF122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hFY : (1 + 11 ^ e) / 122 ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd hF122
  refine ⟨U, hU, hCard, fun u hu hd => ?_⟩
  rcases (hT u (hU hu)).dvd_mul.mp hd with hdX | hdY
  · exact (hNo u hu).1 (hdX.trans hBX)
  · exact (hNo u hu).2 (hdY.trans hFY)

end OMA.Erdos1052Z11NearPrefixSeedExclusions
