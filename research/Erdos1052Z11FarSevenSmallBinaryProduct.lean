import Erdos1052Z11FarSevenExteriorCandidates
import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11Core45SeedSmallOrders

namespace OMA.Erdos1052Z11FarSevenSmallBinaryProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 1024

private theorem remaining_small_product_bound :
    (11 : ℕ) * 10 ^ 27 * (18 * 10 ^ 28 * (10 ^ 45) ^ 4) ≤ 10 ^ 238 := by
  decide +kernel

/-- If the first seven exterior primes cannot divide the binary seed, the
small binary divisors have at most two factors from the first nine exteriors. -/
theorem core45_far_small_binary_support_le_238 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hNo : ∀ p ∈ farSevenExteriorCandidates b, p.Prime → ¬ p ∣ 2 ^ padicValNat 2 n + 1)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 238 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  change (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 238
  change T.card ≤ 18 at hCount
  have hLarge : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSmallCount : S.card ≤ 13 := by omega
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
      hPair, hrList, hsList, htList, huList, hvList, _, _, _, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
      huHi, hvHi, hwHi, hyHi, _⟩ := far_ninth_short_minimum h hS hm4 he4 hb hCore hAbsent
  have hpFirst : p ∈ farFirsts b := by
    obtain ⟨hIndependent, hpHi, _⟩ := Finset.mem_filter.mp hPair
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).1, hpHi⟩
  have hqImage : q ∈ (weightedSecondPairs b).image Prod.snd :=
    Finset.mem_image_of_mem Prod.snd hPair
  have hrHi : r < (10 : ℕ) ^ 26 := by omega
  have hsHi : s < (10 : ℕ) ^ 26 := by omega
  have htHi : t < (10 : ℕ) ^ 26 := by omega
  have hvCut : v < 12 * (10 : ℕ) ^ 26 := hvHi
  let xs : List ℕ := [p, q, r, s, t, u, v, w, y]
  let U := xs.toFinset
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hUCard : U.card = 9 := List.toFinset_card_of_nodup (hOrder.imp ne_of_lt)
  have hy45 : y < 10 ^ 45 := hyHi.trans_le (by decide +kernel)
  have memSmall {D : Finset ℕ} {a : ℕ} (hCD : C ⊆ D) (ha : a ∈ P \ D)
      (haHi : a ≤ 10 ^ 45) : a ∈ S := by
    obtain ⟨haP, haOut⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haP, fun haC => haOut (hCD haC)⟩, haHi⟩
  have hD1 : C ⊆ insert p C := Finset.subset_insert p C
  have hD2 := hD1.trans (Finset.subset_insert q _)
  have hD3 := hD2.trans (Finset.subset_insert r _)
  have hD4 := hD3.trans (Finset.subset_insert s _)
  have hD5 := hD4.trans (Finset.subset_insert t _)
  have hD6 := hD5.trans (Finset.subset_insert u _)
  have hD7 := hD6.trans (Finset.subset_insert v _)
  have hD8 := hD7.trans (Finset.subset_insert w _)
  have hUS : U ⊆ S := by
    intro a ha
    simp only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact memSmall (Finset.Subset.refl C) hp (by omega)
    · exact memSmall hD1 hq (by omega)
    · exact memSmall hD2 hr (by omega)
    · exact memSmall hD3 hs (by omega)
    · exact memSmall hD4 ht (by omega)
    · exact memSmall hD5 hu (by omega)
    · exact memSmall hD6 hv (by omega)
    · exact memSmall hD7 hw (by omega)
    · exact memSmall hD8 hy hy45.le
  have hwU : w ∈ U := by simp [U, xs]
  have hyU : y ∈ U := by simp [U, xs]
  have hCatalog {a : ℕ} (ha : a ∈ U) (haW : a ≠ w) (haY : a ≠ y) :
      a ∈ farSevenExteriorCandidates b := by
    simp only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [farSevenExteriorCandidates, Finset.mem_union, Finset.mem_filter]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | haW' | haY'
    · simp only [hpFirst, true_or]
    · simp only [hqImage, or_true, true_or]
    · simp only [hrList, hrHi, and_self, or_true, true_or]
    · simp only [hsList, hsHi, and_self, or_true, true_or]
    · simp only [htList, htHi, and_self, or_true, true_or]
    · simp only [huList, huHi, and_self, or_true, true_or]
    · simp only [hvList, hvCut, and_self, or_true]
    · exact (haW haW').elim
    · exact (haY haY').elim
  let R := S \ U
  let V := insert w (insert y R)
  have hVS : V ⊆ S :=
    Finset.insert_subset (hUS hwU) (Finset.insert_subset (hUS hyU) Finset.sdiff_subset)
  have hPrime (a : ℕ) (ha : a ∈ S) : a.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ ha)).1))
  have hKeep : S ∩ Q ⊆ V := by
    intro a ha
    obtain ⟨haS, haQ⟩ := Finset.mem_inter.mp ha
    by_cases haU : a ∈ U
    · by_cases haW : a = w
      · exact Finset.mem_insert.mpr (Or.inl haW)
      by_cases haY : a = y
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl haY))
      exact absurd ((Finset.mem_filter.mp haQ).2.trans
        (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
        (hNo a (hCatalog haU haW haY) (hPrime a haS))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨haS, haU⟩))
  have hRCard : R.card ≤ 4 := by
    change (S \ U).card ≤ 4
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hRProd : (∏ a ∈ R, a) ≤ ((10 : ℕ) ^ 45) ^ 4 := calc
    _ ≤ ∏ _a ∈ R, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun a ha =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
    _ = ((10 : ℕ) ^ 45) ^ R.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by decide +kernel) hRCard
  have hyFresh : y ∉ R := fun hMem => (Finset.mem_sdiff.mp hMem).2 hyU
  have hwFresh : w ∉ insert y R := fun hMem =>
    (Finset.mem_insert.mp hMem).elim (ne_of_lt hwy) (fun hwR => (Finset.mem_sdiff.mp hwR).2 hwU)
  calc
    _ ≤ ∏ a ∈ V, a := Finset.prod_le_prod_of_subset_of_one_le hKeep (fun _ _ => Nat.zero_le _)
      (fun a ha _ => (hPrime a (hVS ha)).pos)
    _ = w * (y * ∏ a ∈ R, a) := by dsimp only [V]; rw [Finset.prod_insert hwFresh, Finset.prod_insert hyFresh]
    _ ≤ 11 * 10 ^ 27 * (18 * 10 ^ 28 * (10 ^ 45) ^ 4) :=
      Nat.mul_le_mul hwHi.le (Nat.mul_le_mul hyHi.le hRProd)
    _ ≤ _ := remaining_small_product_bound

end OMA.Erdos1052Z11FarSevenSmallBinaryProduct
