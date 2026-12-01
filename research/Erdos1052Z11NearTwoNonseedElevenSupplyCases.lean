import Erdos1052Z11NearElevenSuccessorSupport
import Erdos1052Z11NearElevenResiduesAt1722
import Erdos1052Z11NearElevenHalfIndexOfSingleFactor
import Erdos1052Z11NearElevenBoundOfTwoNonseeds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoNonseedElevenSupplyCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearElevenSuccessorSupport (core45_near_eleven_successor_support)
open OMA.Erdos1052Z11NearElevenResiduesAt1722
  (near_eleven_no_negative_cofactor_mod_1722 near_eleven_no_positive_cofactor_mod_1722)
open OMA.Erdos1052Z11NearElevenHalfIndexOfSingleFactor (core45_near_eleven_half_index_of_single_factor)
open OMA.Erdos1052Z11NearElevenBoundOfTwoNonseeds
  (core45_near_eleven_supplier_of_two_nonseeds core45_near_eleven_lower_of_two_nonseeds)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private eleven_base_dvd from Erdos1052Z11NearEighteenLargeSeedProducts

private theorem mod_eq_one_of_two_negative_factors {r s M : ℕ}
    (hr : M ∣ r + 1) (hs : M ∣ s + 1) : r * s ≡ 1 [MOD M] := by
  have hr0 := Nat.modEq_zero_iff_dvd.mpr hr
  have hs0 := Nat.modEq_zero_iff_dvd.mpr hs
  have hSum : r + s + 2 ≡ 0 [MOD M] := by
    simpa only [show (r + 1) + (s + 1) = r + s + 2 by omega, zero_add] using hr0.add hs0
  have hMul : r * s + (r + s + 2) ≡ 1 [MOD M] := by
    rw [show r * s + (r + s + 2) = (r + 1) * (s + 1) + 1 by ring]
    simpa only [zero_mul, zero_add] using (hr0.mul hs0).add_right 1
  simpa only [add_zero] using (((Nat.ModEq.refl (r * s)).add hSum).symm.trans hMul)

/-- With two large nonseeds and a single eleven factor, one nonseed carries
the larger weight and the smaller weight is below 1722. The eleven factor
supplies both directly or supplies the lower-weight nonseed at the head of a chain. -/
theorem core45_near_two_nonseed_eleven_supply_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 18 → N.card = 2 → E.card = 1 →
      ∃ r s : ℕ, r ≠ s ∧ N = {r, s} ∧ m - 2830 ≤ w r ∧ w s < 1722 ∧
        s ∣ Y + 1 ∧ (r ∣ Y + 1 ∨ (r + 1 ≤ s ∧ r ∣ s + 1 ∧ ¬ r ∣ Y + 1)) := by
  intro P T G m e Y E N w hCount hN hE
  let R := N.filter (fun p => p ∣ Y + 1)
  obtain ⟨r, hr, y, hy, hrWeight, _, hSupply⟩ :=
    core45_near_eleven_supplier_of_two_nonseeds h hS hm4 he4 hb hCore hc hcD hCount hN
  change r ∈ N at hr
  change y ∈ E at hy
  change (m - 1108) / 2 ≤ w r at hrWeight
  obtain ⟨s, hrs, hPair⟩ : ∃ s : ℕ, r ≠ s ∧ N = {r, s} := by
    obtain ⟨u, v, huv, hPair⟩ := Finset.card_eq_two.mp hN
    have hMem : r ∈ ({u, v} : Finset ℕ) := hPair ▸ hr
    rcases Finset.mem_insert.mp hMem with hrU | hrV
    · subst u
      exact ⟨v, huv, hPair⟩
    · have hrV' := Finset.mem_singleton.mp hrV
      subst v
      exact ⟨u, huv.symm, hPair.trans (Finset.pair_comm _ _)⟩
  obtain ⟨_, _, _, _, hYProd, _, _, _, _, _, hBudget, _, _⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change (∏ p ∈ E, p) = Y at hYProd
  change m + N.card ≤ 1111 + ∑ p ∈ N, w p at hBudget
  rw [hN, hPair, Finset.sum_pair hrs] at hBudget
  have hESingle : E = {y} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy) (by simp [hE])).symm
  rw [hESingle, Finset.prod_singleton] at hYProd
  have hyG : Y ∈ G := hYProd ▸ (Finset.mem_filter.mp hy).1
  rw [hYProd] at hSupply
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 566 ≤ e :=
    (core45_near_eleven_lower_of_two_nonseeds h hS hm4 he4 hb hCore hc hcD hCount hN).1
  have ht := core45_near_eleven_half_index_of_single_factor h hS hm4 he4 hb hCore hc hcD hCount hE
  have ht191 : e / 2 ≠ 191 := by omega
  change e % 4 = 2 at he4
  have he : 2 * (e / 2) = e := by omega
  have hRaw : 122 * (Y + 1) = 11 ^ e + 123 := by
    rw [mul_add, mul_one, show 122 * Y = 1 + 11 ^ e from Nat.mul_div_cancel' (eleven_base_dvd he4)]
    omega
  obtain ⟨A, hA, hCap, hFact⟩ :=
    core45_near_eleven_successor_support h hS hm4 he4 hb hCore hc hcD hCount hE
  change Y + 1 = 2 * A * ∏ p ∈ R, p at hFact
  have hPow {p : ℕ} (hw : 1722 ≤ w p) : (2 : ℕ) ^ 1722 ∣ p + 1 :=
    (pow_dvd_pow 2 hw).trans pow_padicValNat_dvd
  have hrPow := hPow (by omega : 1722 ≤ w r)
  have hExcludeSingle {p : ℕ} (hOnly : R = {p}) (hp : 1722 ≤ w p) : False := by
    have hMod : (2 : ℕ) ^ 1722 ∣ 11 ^ (2 * (e / 2)) + 123 + 244 * A := by
      rw [he, ← hRaw, hFact, hOnly, Finset.prod_singleton,
        show 122 * (2 * A * p) + 244 * A = (p + 1) * (244 * A) by ring]
      exact (hPow hp).trans (dvd_mul_right _ _)
    exact near_eleven_no_negative_cofactor_mod_1722 ht hA hCap hMod
  have hShapes : w s < 1722 ∧ s ∣ Y + 1 ∧
      (r ∣ Y + 1 ∨ (r + 1 ≤ s ∧ r ∣ s + 1 ∧ ¬ r ∣ Y + 1)) := by
    rcases hSupply with hrY | ⟨q, hq, hrq, hqY, hrSucc, hqSupply, _⟩
    · change r ∣ Y + 1 at hrY
      by_cases hsY : s ∣ Y + 1
      · have hR : R = {r, s} := by
          simp [R, hPair, Finset.filter_insert, Finset.filter_singleton, hrY, hsY]
        have hsWeight : w s < 1722 := by
          by_contra! hsHigh
          have hTwo := mod_eq_one_of_two_negative_factors hrPow (hPow hsHigh)
          have hMod : (11 : ℕ) ^ (2 * (e / 2)) + 123 ≡ 244 * A [MOD 2 ^ 1722] := by
            rw [he, ← hRaw, hFact, hR, Finset.prod_pair hrs,
              show 122 * (2 * A * (r * s)) = (r * s) * (244 * A) by ring]
            simpa only [one_mul] using hTwo.mul_right (244 * A)
          exact near_eleven_no_positive_cofactor_mod_1722 ht ht191 hCap hMod
        exact ⟨hsWeight, hsY, Or.inl hrY⟩
      · have hR : R = {r} := by
          simp [R, hPair, Finset.filter_insert, Finset.filter_singleton, hrY, hsY]
        exact (hExcludeSingle hR (by omega)).elim
    · change q ∈ N at hq
      rcases Finset.mem_insert.mp (hPair ▸ hq) with hEq | hEq
      · omega
      · have hEq' := Finset.mem_singleton.mp hEq
        subst q
        have hNoR : ¬ r ∣ Y + 1 := by
          intro hrY
          obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
          obtain ⟨_, _, hUnique, _⟩ := facts hP (supported_eleven (e := e)) hBalance
          have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
          have hrP := hGP (Finset.mem_of_mem_filter _ hr)
          have hsP := hGP (Finset.mem_of_mem_filter _ hq)
          have heq := hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
            s hsP Y (hGP hyG) hrSucc hrY
          omega
        have hOnly : R = {s} := by simp [R, hPair, Finset.filter_insert, hNoR, hqSupply]
        have hsWeight : w s < 1722 := by
          by_contra! hsHigh
          exact hExcludeSingle hOnly hsHigh
        exact ⟨hsWeight, hqSupply, Or.inr ⟨hrq, hrSucc, hNoR⟩⟩
  exact ⟨r, s, hrs, hPair, by have := hShapes.1; omega, hShapes⟩

#print axioms core45_near_two_nonseed_eleven_supply_cases

end OMA.Erdos1052Z11NearTwoNonseedElevenSupplyCases
