import Erdos1052Z11NearFifthCandidateCases
import Erdos1052Z11NearExactTenSeedFifthTable
import Erdos1052Z11ExcludeNearExactTen
import Erdos1052Z11NearSixteenTwelveWithClose
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLowElevenShortPrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFifthCandidateCases (near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds close_prime_not_dvd_even_seed)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

private def binaryExtra (p : ℕ) : ℕ :=
  if p = 1977111682926146648054693887 then 1 else
  if p = 1571367447174874444857343 then 12 else
  if p = 553121341405555804589785087 then 17 else
  if p = 618970019642690137449562111 then 31 else 0

private def binaryExceptions : Finset ℕ :=
  {1977111682926146648054693887, 1571367447174874444857343, 553121341405555804589785087,
    618970019642690137449562111}

private def fifthTableCheck (p : ℕ) : Bool :=
  decide (¬ p ∣ 1 + 11 ^ 382 ∧ ¬ p ∣ 1 + 11 ^ 386 ∧
    ¬ (2 : ℕ) ^ (58 + binaryExtra p + 1) ∣ p + 1)

private theorem fifth_table_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (beforeSixthList b c).all fifthTableCheck = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem fifth_table_data {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ beforeSixthTable b c) :
    ¬ p ∣ 1 + 11 ^ 382 ∧ ¬ p ∣ 1 + 11 ^ 386 ∧
      ¬ (2 : ℕ) ^ (58 + binaryExtra p + 1) ∣ p + 1 := by
  have hpList : p ∈ beforeSixthList b c := List.mem_toFinset.mp hp
  exact of_decide_eq_true (List.all_eq_true.mp (fifth_table_checked hb hc) p hpList)

private theorem binary_weight_le_of_nondivisibility {p k : ℕ}
    (h : ¬ (2 : ℕ) ^ (k + 1) ∣ p + 1) : padicValNat 2 (p + 1) ≤ k := by
  by_contra! hHi
  exact h ((padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
    (Nat.succ_ne_zero p)).mpr hHi)

private theorem binary_extra_zero_of_not_mem {p : ℕ} (hp : p ∉ binaryExceptions) :
    binaryExtra p = 0 := by
  simp only [binaryExceptions, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [binaryExtra, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

private theorem binary_extra_sum_le (V : Finset ℕ) : (∑ p ∈ V, binaryExtra p) ≤ 61 := by
  calc
    _ = ∑ p ∈ V ∩ binaryExceptions, binaryExtra p := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp hpOut
      exact binary_extra_zero_of_not_mem (fun hpEx => hpOut (Finset.mem_inter.mpr ⟨hp, hpEx⟩))
    _ ≤ ∑ p ∈ binaryExceptions, binaryExtra p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; exact Nat.zero_le _)
    _ = 61 := by decide +kernel

private theorem binary_table_sum_le {b c : ℕ} {V : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hV : V ⊆ beforeSixthTable b c) (hCard : V.card = 5) :
    (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 351 := by
  calc
    _ ≤ ∑ p ∈ V, (58 + binaryExtra p) := Finset.sum_le_sum fun _ hp =>
      binary_weight_le_of_nondivisibility (fifth_table_data hb hc (hV hp)).2.2
    _ = 290 + (∑ p ∈ V, binaryExtra p) := by
      simp [Finset.sum_add_distrib, hCard]
    _ ≤ 351 := by
      have := binary_extra_sum_le V
      omega

/-- The close prime and the first five exterior primes avoid the eleven seed
at either low exponent, with a combined binary valuation of at most 381. -/
theorem core45_near_six_short_nondivisors_of_low_eleven_index {n b c e₀ : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (heLow : e₀ = 382 ∨ e₀ = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ U ⊆ T, U.card = 6 ∧ (∀ p ∈ U, p < 10 ^ 47) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 381 ∧
      ∀ p ∈ U, ¬ p ∣ 1 + 11 ^ e₀ := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let D := insert c C
  change ∃ U ⊆ T, U.card = 6 ∧ (∀ p ∈ U, p < 10 ^ 47) ∧
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 381 ∧
    ∀ p ∈ U, ¬ p ∣ 1 + 11 ^ e₀
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, _, htGlobal, _, _, _, _, _⟩ :=
    near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  let xs : List ℕ := [p, q, r, s, t]
  let V := xs.toFinset
  have hVShape : V = ({p, q, r, s, t} : Finset ℕ) := by
    ext d
    simp [V, xs]
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hVCard : V.card = 5 := List.toFinset_card_of_nodup (hOrder.imp ne_of_lt)
  have hVTable : V ⊆ beforeSixthTable b c := fun _ hd =>
    first_five_covered hb hc hpList hqList hrList hsList htList (hVShape ▸ hd)
  have hD1 : D ⊆ insert p D := Finset.subset_insert p D
  have hD2 : D ⊆ insert q (insert p D) := hD1.trans (Finset.subset_insert q _)
  have hD3 : D ⊆ insert r (insert q (insert p D)) := hD2.trans (Finset.subset_insert r _)
  have hD4 : D ⊆ insert s (insert r (insert q (insert p D))) :=
    hD3.trans (Finset.subset_insert s _)
  have hVOuter : V ⊆ P \ D := by
    intro d hd
    rw [hVShape] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hD1 hq
    · exact mem_base_tail hD2 hr
    · exact mem_base_tail hD3 hs
    · exact mem_base_tail hD4 ht
  have hcOut : c ∉ V := fun hcV => (Finset.mem_sdiff.mp (hVOuter hcV)).2 (Finset.mem_insert_self _ _)
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hcT : c ∈ T := Finset.mem_sdiff.mpr ⟨hcP, hcC⟩
  have hVT : V ⊆ T := fun _ hd => mem_base_tail (Finset.subset_insert c C) (hVOuter hd)
  have hcSmall : c < 10 ^ 47 := (close_prime_bounds hc).2.1.trans_lt (by decide +kernel)
  have htSmall : t < 10 ^ 47 := htGlobal.trans_le (by decide +kernel)
  refine ⟨insert c V, Finset.insert_subset hcT hVT, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hcOut, hVCard]
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hcSmall
    · rw [hVShape] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [Finset.sum_insert hcOut]
    have hcWeight := (close_prime_bounds hc).2.2.1
    have hVWeight := binary_table_sum_le hb hc hVTable hVCard
    omega
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · have he₀4 : e₀ % 4 = 2 := by
        rcases heLow with rfl | rfl <;> decide +kernel
      exact (close_prime_not_dvd_even_seed hc hm4 he₀4).2
    · obtain ⟨h382, h386, _⟩ := fifth_table_data hb hc (hVTable hd)
      rcases heLow with hE | hE
      · rw [hE]
        exact h382
      · rw [hE]
        exact h386

/-- Specialization of the short-prefix certificate to the actual eleven exponent. -/
theorem core45_near_six_short_nondivisors_of_low_eleven {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (heLow : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ U ⊆ T, U.card = 6 ∧ (∀ p ∈ U, p < 10 ^ 47) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 381 ∧
      ∀ p ∈ U, ¬ p ∣ 1 + 11 ^ n.factorization 11 :=
  core45_near_six_short_nondivisors_of_low_eleven_index h hS hm4 he4 hb hCore hc hcD heLow

#print axioms core45_near_six_short_nondivisors_of_low_eleven_index
#print axioms core45_near_six_short_nondivisors_of_low_eleven

end OMA.Erdos1052Z11NearLowElevenShortPrefix
