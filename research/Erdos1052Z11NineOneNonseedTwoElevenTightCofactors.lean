import Erdos1052Z11NineSophieCompanionCofactors
import Erdos1052Z11NineCleanSophieTriple
import Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOneNonseedTwoElevenTightCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
  (core45_single_large_nonseed_no_binary_supplier_at_twenty)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree (sophie_three_half_index_avoids_raw_residue)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private exact_eleven_weight from Erdos1052Z11NineSophieCompanionCofactors

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 1000

private theorem cofactor_lower_bound {p k A : ℕ} (hp : 10 ^ 45 < p) (hk : k ≤ 3)
    (hShape : p + 1 = 2 * 11 ^ k * A) : 10 ^ 41 ≤ A := by
  by_contra! hA
  have hUpper : p + 1 ≤ 2 * 11 ^ 3 * 10 ^ 41 := hShape.trans_le
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hk)) hA.le)
  exact hp.not_ge ((Nat.le_succ p).trans (hUpper.trans (by decide +kernel)))

/-- One low eleven weight in each Sophie block uses at least (10^{82})
of the joint ordinary cofactor budget. The two eleven seed successors
and the unique large nonseed share the residual budget. -/
theorem core45_nine_one_nonseed_two_eleven_tight_cofactors {n b y z r : ℕ}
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
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (x : ℕ) := G.filter (fun p => p ∣ x + 1)
    T.card ≤ 20 → G.card = 9 → N.card = 1 → E = {y, z} → y ≠ z →
      r ∈ N → C y = {r} → C z = ∅ → C r = ∅ → 8314 ≤ m →
      ∃ A D F : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 10 ^ 426 ∧
        y + 1 = 2 * 11 ^ padicValNat 11 (y + 1) * A * r ∧
        z + 1 = 2 * 11 ^ padicValNat 11 (z + 1) * D ∧
        r + 1 = 2 ^ padicValNat 2 (r + 1) * 11 ^ padicValNat 11 (r + 1) * F := by
  intro P T G m e Y E N C hCount hNine hN hE hyz hrN hCy hCz hCr hmLo
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let u := m / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huEnough : 2503 ≤ u := huLo.trans' (by decide)
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore
    hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨hPrime, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime := (hPrime p (hGP (hBG hp))).1
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hDisjoint := (normalized_sophie_prime_factor_partition hOdd huEnough hPrimes hProduct).1
  obtain ⟨p, hpB, hpDvd, hpJ⟩ := low_eleven_prime_factor_of_sophie_residue
    hOdd huEnough hProduct hPrimes true
    (sophie_three_half_index_avoids_raw_residue hIndex huLo huHi hOdd true)
  obtain ⟨q, hqB, hqDvd, hqJ⟩ := low_eleven_prime_factor_of_sophie_residue
    hOdd huEnough hProduct hPrimes false
    (sophie_three_half_index_avoids_raw_residue hIndex huLo huHi hOdd false)
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product hOdd huEnough
  have hpSophie : p ∈ (plusBlock u).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hPrimes p hpB, hpDvd, (Nat.zero_lt_of_lt hPlus).ne'⟩
  have hqSophie : q ∈ (minusBlock u).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hPrimes q hqB, hqDvd, (Nat.zero_lt_of_lt hMinus).ne'⟩
  have hpq : p ≠ q := by
    intro heq
    exact Finset.disjoint_left.mp hDisjoint hpSophie (heq.symm ▸ hqSophie)
  have hyE : y ∈ E := hE.symm ▸ Finset.mem_insert_self y {z}
  have hzE : z ∈ E := hE.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hzG : z ∈ G := Finset.mem_of_mem_filter _ hzE
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hParts : G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition (fun a ha => (hPrime a (hGP ha)).1)
      (fun a ha => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp ha).2)
      hm4 he4 hCoprime
  obtain ⟨_, hBE, hBN, hEN⟩ := hParts
  have hBNeE {a d : ℕ} (ha : a ∈ B) (hd : d ∈ E) : a ≠ d :=
    fun heq => Finset.disjoint_left.mp hBE ha (heq.symm ▸ hd)
  have hBNeR {a : ℕ} (ha : a ∈ B) : a ≠ r :=
    fun heq => Finset.disjoint_left.mp hBN ha (heq.symm ▸ hrN)
  have hENeR {a : ℕ} (ha : a ∈ E) : a ≠ r :=
    fun heq => Finset.disjoint_left.mp hEN ha (heq.symm ▸ hrN)
  let I : Finset ℕ := {y, z, r, p, q}
  have hI : I ⊆ G := by
    simp only [I, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hyG, hzG, hrG, hBG hpB, hBG hqB⟩
  have hyI : y ∈ I := by simp [I]
  have hzI : z ∈ I := by simp [I]
  have hrI : r ∈ I := by simp [I]
  have hpI : p ∈ I := by simp [I]
  have hqI : q ∈ I := by simp [I]
  obtain ⟨j, U, hEach, hJoint⟩ :=
    core45_nine_joint_successor_support h hS hm4 he4 hb hCore hCount hNine hI
  let cf (v : ℕ) := ∏ a ∈ U v, a
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hNoEleven {v : ℕ} (hvP : v ∈ P) : ¬ 11 ∣ v := by
    intro hDvd
    have hEq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (hPrime v hvP).1).mp hDvd
    exact (Finset.mem_filter.mp hvP).2 (Finset.mem_singleton.mpr hEq.symm)
  have hOrdinary {v a : ℕ} (hvI : v ∈ I) (haU : a ∈ U v) : a ∈ P :=
    hFreeSmall ((hEach v hvI).1 haU)
  have hPositive {v : ℕ} (hvI : v ∈ I) : 0 < cf v :=
    Finset.prod_pos fun a ha => (hPrime a (hOrdinary hvI ha)).1.pos
  have hExact {v L : ℕ} (hvI : v ∈ I) (hLocal : (∏ a ∈ C v, a) = L)
      (hL : ¬ 11 ∣ L) :
      v + 1 = 2 ^ padicValNat 2 (v + 1) * 11 ^ padicValNat 11 (v + 1) * cf v * L := by
    have hVal : v + 1 = 2 ^ padicValNat 2 (v + 1) * 11 ^ j v * cf v * L := by
      rw [← hLocal]
      exact (hEach v hvI).2.2
    have hNoCofactor : ¬ 11 ∣ cf v := by
      apply (by decide : Nat.Prime 11).prime.not_dvd_finsetProd
      exact fun a ha => hNoEleven (hOrdinary hvI ha)
    rw [exact_eleven_weight hVal hNoCofactor hL]
    exact hVal
  have hClean {v : ℕ} (hvB : v ∈ B) : C v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨haG, haDvd⟩ := Finset.mem_filter.mp ha
    exact core45_single_large_nonseed_no_binary_supplier_at_twenty h hS hm4 he4 hb hCore
      hCount hN v hvB a haG haDvd
  have hBShape {v : ℕ} (hvB : v ∈ B) (hvI : v ∈ I) :
      v + 1 = 2 * 11 ^ padicValNat 11 (v + 1) * cf v := by
    have hvDvd : v ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hvB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    obtain ⟨hvPrime, hvTwo⟩ := hPrime v (hGP (hBG hvB))
    have hvWeight := binary_weight_of_even_seed hvPrime hvTwo (by omega : m % 2 = 0) hvDvd
    simpa only [hClean hvB, Finset.prod_empty, hvWeight, pow_one, mul_one] using
      (hExact hvI (L := 1) (by rw [hClean hvB, Finset.prod_empty]) (by decide))
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hEWeight {v : ℕ} (hvE : v ∈ E) : padicValNat 2 (v + 1) = 1 := by
    have hvDvd : v ∣ 1 + 11 ^ e :=
      (Finset.mem_filter.mp hvE).2.trans (Nat.div_dvd_of_dvd h122)
    obtain ⟨hvPrime, hvTwo⟩ := hPrime v (hGP (Finset.mem_of_mem_filter _ hvE))
    exact binary_weight_of_even_seed (a := 11) (j := e) hvPrime hvTwo (by omega)
      (by simpa only [Nat.add_comm] using hvDvd)
  have hyShape := hExact hyI (L := r) (by rw [hCy, Finset.prod_singleton]) (hNoEleven (hGP hrG))
  have hzShape := hExact hzI (L := 1) (by rw [hCz, Finset.prod_empty]) (by decide)
  have hrShape := hExact hrI (L := 1) (by rw [hCr, Finset.prod_empty]) (by decide)
  have hpCost := cofactor_lower_bound (Finset.mem_filter.mp (hBG hpB)).2 hpJ (hBShape hpB hpI)
  have hqCost := cofactor_lower_bound (Finset.mem_filter.mp (hBG hqB)).2 hqJ (hBShape hqB hqI)
  have hyOut : y ∉ ({z, r, p, q} : Finset ℕ) := by
    simp [hyz, hENeR hyE, (hBNeE hpB hyE).symm, (hBNeE hqB hyE).symm]
  have hzOut : z ∉ ({r, p, q} : Finset ℕ) := by
    simp [hENeR hzE, (hBNeE hpB hzE).symm, (hBNeE hqB hzE).symm]
  have hrOut : r ∉ ({p, q} : Finset ℕ) := by
    simp [(hBNeR hpB).symm, (hBNeR hqB).symm]
  have hpOut : p ∉ ({q} : Finset ℕ) := by simp [hpq]
  have hBudget : (cf y * cf z * cf r) * (cf p * cf q) ≤ 10 ^ 508 := by
    simpa only [I, Finset.prod_insert hyOut, Finset.prod_insert hzOut, Finset.prod_insert hrOut,
      Finset.prod_insert hpOut, Finset.prod_singleton, cf, Nat.mul_assoc] using hJoint
  have hTight : cf y * cf z * cf r ≤ 10 ^ 426 := by
    have hL := Nat.mul_le_mul_left (cf y * cf z * cf r) (Nat.mul_le_mul hpCost hqCost)
    have hU : (cf y * cf z * cf r) * (10 ^ 41 * 10 ^ 41) ≤ 10 ^ 426 * (10 ^ 41 * 10 ^ 41) :=
      hL.trans (hBudget.trans (by decide +kernel))
    exact Nat.le_of_mul_le_mul_right hU (by decide +kernel)
  exact ⟨cf y, cf z, cf r, hPositive hyI, hPositive hzI, hPositive hrI, hTight,
    by simpa only [hEWeight hyE, pow_one] using hyShape,
    by simpa only [hEWeight hzE, pow_one, mul_one] using hzShape,
    by simpa only [mul_one] using hrShape⟩

#print axioms core45_nine_one_nonseed_two_eleven_tight_cofactors

end OMA.Erdos1052Z11NineOneNonseedTwoElevenTightCofactors
