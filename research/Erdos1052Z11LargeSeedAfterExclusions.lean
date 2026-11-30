import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Defs

namespace OMA.Erdos1052Z11LargeSeedAfterExclusions

open scoped BigOperators

/-- A divisor exceeding the prefix product times the remaining weight bound
has a prime above the cutoff outside the prefix and the excluded set. -/
theorem exists_large_prime_of_prefix_product {T U R : Finset ℕ} {Y L k : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : U ⊆ T)
    (hExclude : ∀ p ∈ R, ¬ p ∣ Y) (hTail : (T \ (U ∪ R)).card ≤ k)
    (hY : Y ∣ ∏ p ∈ T, p) (hL : 0 < L) (hGap : (∏ p ∈ U, p) * L ^ k < Y) :
    ∃ q ∈ T \ (U ∪ R), q ∣ Y ∧ L < q := by
  by_contra hNone
  let V := (T \ (U ∪ R)).filter (fun p => p ≤ L)
  let W := U ∪ V
  have hV : V ⊆ T \ (U ∪ R) := Finset.filter_subset _ _
  have hW : W ⊆ T := Finset.union_subset hU (hV.trans Finset.sdiff_subset)
  have hDisjoint : Disjoint U V := Finset.disjoint_left.mpr fun _ hpU hpV =>
    (Finset.mem_sdiff.mp (hV hpV)).2 (Finset.mem_union_left _ hpU)
  have hCoprime : Y.Coprime (∏ p ∈ T \ W, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpT, hpW⟩ := Finset.mem_sdiff.mp hp
    apply Nat.Coprime.symm
    apply ((hT p hpT).coprime_iff_not_dvd).mpr
    by_cases hpR : p ∈ R
    · exact hExclude p hpR
    · have hpU : p ∉ U := fun hp => hpW (Finset.mem_union_left _ hp)
      have hpOut : p ∈ T \ (U ∪ R) := Finset.mem_sdiff.mpr
        ⟨hpT, fun h => (Finset.mem_union.mp h).elim hpU hpR⟩
      have hpLarge : L < p := lt_of_not_ge fun hpSmall =>
        hpW (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpOut, hpSmall⟩))
      exact fun hpDiv => hNone ⟨p, hpOut, hpDiv, hpLarge⟩
  have hYDiv : Y ∣ ∏ p ∈ W, p := by
    apply hCoprime.dvd_of_dvd_mul_left
    rw [Finset.prod_sdiff hW]
    exact hY
  have hWPos : 0 < ∏ p ∈ W, p := Finset.prod_pos fun p hp => (hT p (hW hp)).pos
  have hYLe := Nat.le_of_dvd hWPos hYDiv
  rw [show W = U ∪ V from rfl, Finset.prod_union hDisjoint] at hYLe
  have hVProd : (∏ p ∈ V, p) ≤ L ^ k :=
    (Finset.prod_le_pow_card V id L fun _ hp => (Finset.mem_filter.mp hp).2).trans
      (Nat.pow_le_pow_right hL ((Finset.card_le_card hV).trans hTail))
  exact hGap.not_ge (hYLe.trans (Nat.mul_le_mul_left _ hVProd))

/-- After a prefix of nine and four excluded primes, a divisor above
`10^381` requires another prime above `10^39`. -/
theorem exists_large_prime_after_four_exclusions {T U R : Finset ℕ} {Y : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : U ⊆ T)
    (hUCard : U.card = 9) (hUProd : (∏ p ∈ U, p) ≤ 10 ^ 264)
    (hR : R ⊆ T \ U) (hRCard : R.card = 4) (hExclude : ∀ p ∈ R, ¬ p ∣ Y)
    (hTCard : T.card ≤ 16) (hY : Y ∣ ∏ p ∈ T, p) (hLarge : 10 ^ 381 < Y) :
    ∃ q ∈ T \ (U ∪ R), q ∣ Y ∧ 10 ^ 39 < q := by
  have hDisjoint : Disjoint U R := Finset.disjoint_left.mpr fun _ hpU hpR =>
    (Finset.mem_sdiff.mp (hR hpR)).2 hpU
  have hUnion : U ∪ R ⊆ T := Finset.union_subset hU (hR.trans Finset.sdiff_subset)
  have hTail : (T \ (U ∪ R)).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hUnion, Finset.card_union_of_disjoint hDisjoint, hUCard, hRCard]
    omega
  have hGap : (∏ p ∈ U, p) * ((10 : ℕ) ^ 39) ^ 3 < Y := calc
    _ ≤ 10 ^ 264 * ((10 : ℕ) ^ 39) ^ 3 := Nat.mul_le_mul_right _ hUProd
    _ = 10 ^ 381 := by rw [← pow_mul, ← pow_add]
    _ < Y := hLarge
  exact exists_large_prime_of_prefix_product hT hU hExclude hTail hY (by decide) hGap

end OMA.Erdos1052Z11LargeSeedAfterExclusions
