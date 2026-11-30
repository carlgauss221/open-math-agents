import Erdos1052Z11SaturatedBlockOutsideFactors

namespace OMA.Erdos1052Z11TwoNonseedSeedPartition

open scoped BigOperators
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors
  (saturated_block_outside_factor saturated_two_large_binary_factors)

/-- The saturated tail contains two large binary primes, one eleven prime, and the two nonseed primes. -/
theorem saturated_two_binary_two_nonseed_partition {T U N : Finset ℕ} {A : List ℕ} {X Y L : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : U ⊆ T) (hUCard : U.card = 11)
    (hN : N ⊆ T \ U) (hNCard : N.card = 2) (hCount : T.card ≤ 16)
    (hAProd : A.prod = X) (hALen : A.length = 2) (hCoprime : X.Coprime Y)
    (hDvd : X * Y ∣ ∏ p ∈ T, p) (hNoN : ∀ r ∈ N, ¬ r ∣ X ∧ ¬ r ∣ Y)
    (hL : 0 < L) (hALarge : ∀ a ∈ A, L * (∏ p ∈ U, p) < a)
    (hYLarge : (∏ p ∈ U, p) < Y) :
    ∃ (B : Finset ℕ) (q : ℕ),
      B ⊆ T \ (U ∪ N) ∧ B.card = 2 ∧ q ∈ T \ (U ∪ N) ∧ q ∉ B ∧ q ∣ Y ∧
      (∀ p ∈ B, p ∣ X ∧ L < p) ∧ T \ U = insert q (B ∪ N) := by
  let S := T \ N
  have hNT : N ⊆ T := hN.trans Finset.sdiff_subset
  have hUS : U ⊆ S := fun p hp => Finset.mem_sdiff.mpr
    ⟨hU hp, fun hpN => (Finset.mem_sdiff.mp (hN hpN)).2 hp⟩
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hT p (Finset.mem_sdiff.mp hp).1
  have hExclude : (X * Y).Coprime (∏ r ∈ N, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hrPrime := hT r (hNT hr)
    exact (hrPrime.coprime_iff_not_dvd.mpr fun hrDvd =>
      (hrPrime.dvd_mul.mp hrDvd).elim (hNoN r hr).1 (hNoN r hr).2).symm
  have hSeedDvd : X * Y ∣ ∏ p ∈ S, p := by
    apply hExclude.dvd_of_dvd_mul_right
    rwa [Finset.prod_sdiff hNT]
  have hListDvd : (A ++ [Y]).prod ∣ ∏ p ∈ S, p := by
    simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, hAProd] using hSeedDvd
  have hLarge (d : ℕ) (hd : d ∈ A ++ [Y]) : (∏ p ∈ U, p) < d := by
    rcases List.mem_append.mp hd with hdA | hdY
    · exact (Nat.le_mul_of_pos_left _ hL).trans_lt (hALarge d hdA)
    · rwa [List.mem_singleton.mp hdY]
  have hLen : (A ++ [Y]).length = 3 := by simp [hALen]
  obtain ⟨V, hV, hVCard, _⟩ := separate_list_factors_outside_prefix hUS hSPrime hListDvd hLarge
  have hFits := Finset.card_le_card hV
  rw [hVCard] at hFits
  have hShiftN : S.card + N.card = T.card := Finset.card_sdiff_add_card_eq_card hNT
  have hShiftU := Finset.card_sdiff_add_card_eq_card hUS
  have hCard : (S \ U).card = (A ++ [Y]).length := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hpNe, hp₁Dvd, hp₂Dvd, hp₁Large, hp₂Large⟩ :=
    saturated_two_large_binary_factors (A := A) (B := [Y]) hUS hSPrime hCard hListDvd
      hLarge hALarge hALen.ge
  obtain ⟨q, hq, hqY, _, _⟩ := saturated_block_outside_factor hUS hSPrime hCard hListDvd hLarge
    (show Y ∈ A ++ [Y] by simp)
  let B : Finset ℕ := {p₁, p₂}
  have hB : B ⊆ S \ U := Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
  have hBCard : B.card = 2 := Finset.card_pair hpNe
  rw [hAProd] at hp₁Dvd hp₂Dvd
  have hBFact (p : ℕ) (hp : p ∈ B) : p ∣ X ∧ L < p := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨hp₁Dvd, hp₁Large⟩
    · exact ⟨hp₂Dvd, hp₂Large⟩
  have hqNotB : q ∉ B := by
    intro hqB
    have hqPrime := hSPrime q (Finset.mem_sdiff.mp hq).1
    exact (hqPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left (hBFact q hqB).1)) hqY
  have hRest : S \ U = insert q B := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hq hB)
    rw [hCard, hLen, Finset.card_insert_of_notMem hqNotB, hBCard]
  have hReorder : (T \ U) \ N = S \ U := by
    ext p
    simp only [S, Finset.mem_sdiff, and_assoc, and_left_comm, and_comm]
  have hCover : T \ U = insert q (B ∪ N) := calc
    _ = ((T \ U) \ N) ∪ N := (Finset.sdiff_union_of_subset hN).symm
    _ = (S \ U) ∪ N := by rw [hReorder]
    _ = _ := by rw [hRest, Finset.insert_union]
  have hAllowed : S \ U = T \ (U ∪ N) := by
    ext p
    simp only [S, Finset.mem_sdiff, Finset.mem_union, not_or, and_left_comm, and_comm]
  rw [hAllowed] at hB hq
  exact ⟨B, q, hB, hBCard, hq, hqNotB, hqY, hBFact, hCover⟩

end OMA.Erdos1052Z11TwoNonseedSeedPartition
