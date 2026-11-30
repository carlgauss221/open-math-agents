import Erdos1052Z11SaturatedBlockOutsideFactors

namespace OMA.Erdos1052Z11ThreeSeedBlockTail

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors (saturated_block_outside_factor)

/-- Three blocks above the prefix product occupy one exterior prime each,
and the product of their cofactors divides the prefix product. -/
theorem three_seed_blocks_and_nonseed_partition_with_cofactor_product {T U : Finset ℕ} {r a b y : ℕ}
    (hU : U ⊆ T) (hPrime : ∀ p ∈ T, p.Prime) (hTail : (T \ U).card ≤ 4)
    (hr : r ∈ T \ U) (hrNo : ¬ r ∣ a * b * y) (hDvd : a * b * y ∣ ∏ p ∈ T, p)
    (ha : (∏ p ∈ U, p) < a) (hb : (∏ p ∈ U, p) < b) (hy : (∏ p ∈ U, p) < y) :
    ∃ u ∈ T \ U, ∃ v ∈ T \ U, ∃ c ∈ T \ U, ∃ da db dy : ℕ,
      a = u * da ∧ b = v * db ∧ y = c * dy ∧
      da ∣ (∏ p ∈ U, p) ∧ db ∣ (∏ p ∈ U, p) ∧ dy ∣ (∏ p ∈ U, p) ∧
      T \ U = {r, u, v, c} ∧
      (∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w c) ∧
      da * db * dy ∣ ∏ p ∈ U, p := by
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hr
  let S := T.erase r
  have hUS : U ⊆ S := Finset.subset_erase.mpr ⟨hU, hrU⟩
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hDivS : a * b * y ∣ ∏ p ∈ S, p := by
    apply ((hPrime r hrT).coprime_iff_not_dvd.mpr hrNo).symm.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT]
    exact hDvd
  have hListDiv : [a, b, y].prod ∣ ∏ p ∈ S, p := by
    simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hDivS
  have hLarge (d : ℕ) (hd : d ∈ [a, b, y]) : (∏ p ∈ U, p) < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hy
  have hErase : S \ U = (T \ U).erase r := by
    ext p
    simp only [S, Finset.mem_sdiff, Finset.mem_erase]
    tauto
  have hSize : (S \ U).card + 1 = (T \ U).card := by
    rw [hErase, Finset.card_erase_add_one hr]
  have hSCard : (S \ U).card = [a, b, y].length := by
    obtain ⟨V, hV, hVCard, _⟩ :=
      separate_list_factors_outside_prefix hUS hSPrime hListDiv hLarge
    have hVLe := Finset.card_le_card hV
    change V.card = 3 at hVCard
    change (S \ U).card = 3
    omega
  obtain ⟨u, hu, hua, haSupport, _⟩ :=
    saturated_block_outside_factor hUS hSPrime hSCard hListDiv hLarge (by simp : a ∈ [a, b, y])
  obtain ⟨v, hv, hvb, hbSupport, _⟩ :=
    saturated_block_outside_factor hUS hSPrime hSCard hListDiv hLarge (by simp : b ∈ [a, b, y])
  obtain ⟨c, hc, hcy, hySupport, _⟩ :=
    saturated_block_outside_factor hUS hSPrime hSCard hListDiv hLarge (by simp : y ∈ [a, b, y])
  have distinct {p q A B : ℕ} (hp : p ∈ S \ U) (hpA : p ∣ A) (hqB : q ∣ B)
      (hAB : A * B ∣ ∏ p ∈ S, p) : p ≠ q := by
    intro hpq
    have hCoprime := coprime_of_mul_dvd_prime_product hSPrime hAB
    exact ((hSPrime p (Finset.mem_sdiff.mp hp).1).coprime_iff_not_dvd.mp
      (hCoprime.coprime_dvd_left hpA)) (hpq.symm ▸ hqB)
  have hAB : a * b ∣ ∏ p ∈ S, p := (dvd_mul_right (a * b) y).trans hDivS
  have huv : u ≠ v := distinct hu hua hvb hAB
  have huc : u ≠ c := distinct hu hua hcy ((show a * y ∣ a * b * y from ⟨b, by ac_rfl⟩).trans hDivS)
  have hvc : v ≠ c := distinct hv hvb hcy ((show b * y ∣ a * b * y from ⟨a, by ac_rfl⟩).trans hDivS)
  have tail_mem {p : ℕ} (hp : p ∈ S \ U) : p ∈ T \ U :=
    (Finset.mem_erase.mp (hErase ▸ hp)).2
  have r_ne {p : ℕ} (hp : p ∈ S \ U) : r ≠ p :=
    (Finset.mem_erase.mp (hErase ▸ hp)).1.symm
  have hRNotMem : r ∉ ({u, v, c} : Finset ℕ) := by simp [r_ne hu, r_ne hv, r_ne hc]
  have hUNotMem : u ∉ ({v, c} : Finset ℕ) := by simp [huv, huc]
  have hVNotMem : v ∉ ({c} : Finset ℕ) := by simp [hvc]
  have hCover : T \ U = {r, u, v, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hr
        (Finset.insert_subset (tail_mem hu)
          (Finset.insert_subset (tail_mem hv) (Finset.singleton_subset_iff.mpr (tail_mem hc))))
    · rw [Finset.card_insert_of_notMem hRNotMem, Finset.card_insert_of_notMem hUNotMem,
        Finset.card_insert_of_notMem hVNotMem, Finset.card_singleton]
      exact hTail
  have cofactor {p d : ℕ} (hp : p ∈ S \ U) (hpd : p ∣ d)
      (hSupport : d ∣ p * (∏ q ∈ U, q)) : ∃ f, d = p * f ∧ f ∣ ∏ q ∈ U, q := by
    obtain ⟨f, hf⟩ := hpd
    have hpPos := (hSPrime p (Finset.mem_sdiff.mp hp).1).pos
    refine ⟨f, hf, Nat.dvd_of_mul_dvd_mul_left hpPos ?_⟩
    rwa [← hf]
  obtain ⟨da, hAEq, hda⟩ := cofactor hu hua haSupport
  obtain ⟨db, hBEq, hdb⟩ := cofactor hv hvb hbSupport
  obtain ⟨dy, hYEq, hdy⟩ := cofactor hc hcy hySupport
  have hdaA : da ∣ a := hAEq.symm ▸ dvd_mul_left da u
  have hdbB : db ∣ b := hBEq.symm ▸ dvd_mul_left db v
  have hdyY : dy ∣ y := hYEq.symm ▸ dvd_mul_left dy c
  have hCoprimeAB : da.Coprime db :=
    ((coprime_of_mul_dvd_prime_product hSPrime hAB).coprime_dvd_left hdaA).coprime_dvd_right hdbB
  have hCoprimeABY : (da * db).Coprime dy :=
    ((coprime_of_mul_dvd_prime_product hSPrime hDivS).coprime_dvd_left
      (Nat.mul_dvd_mul hdaA hdbB)).coprime_dvd_right hdyY
  refine ⟨u, tail_mem hu, v, tail_mem hv, c, tail_mem hc, da, db, dy,
    hAEq, hBEq, hYEq, hda, hdb, hdy, hCover, ?_,
    hCoprimeABY.mul_dvd_of_dvd_of_dvd (hCoprimeAB.mul_dvd_of_dvd_of_dvd hda hdb) hdy⟩
  intro w
  simp only [hCover, Finset.sum_insert hRNotMem, Finset.sum_insert hUNotMem,
    Finset.sum_insert hVNotMem, Finset.sum_singleton, add_assoc]

/-- Three blocks exceeding the prefix product occupy exactly the three
available exterior primes besides the prime dividing none of the blocks. -/
theorem three_seed_blocks_and_nonseed_partition {T U : Finset ℕ} {r a b y : ℕ}
    (hU : U ⊆ T) (hPrime : ∀ p ∈ T, p.Prime) (hTail : (T \ U).card ≤ 4)
    (hr : r ∈ T \ U) (hrNo : ¬ r ∣ a * b * y) (hDvd : a * b * y ∣ ∏ p ∈ T, p)
    (ha : (∏ p ∈ U, p) < a) (hb : (∏ p ∈ U, p) < b) (hy : (∏ p ∈ U, p) < y) :
    ∃ u ∈ T \ U, ∃ v ∈ T \ U, ∃ c ∈ T \ U, ∃ da db dy : ℕ,
      a = u * da ∧ b = v * db ∧ y = c * dy ∧
      da ∣ (∏ p ∈ U, p) ∧ db ∣ (∏ p ∈ U, p) ∧ dy ∣ (∏ p ∈ U, p) ∧
      T \ U = {r, u, v, c} ∧
      ∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w c := by
  obtain ⟨u, hu, v, hv, c, hc, da, db, dy, hAEq, hBEq, hYEq, hda, hdb, hdy, hCover, hSum, _⟩ :=
    three_seed_blocks_and_nonseed_partition_with_cofactor_product hU hPrime hTail hr hrNo hDvd ha hb hy
  exact ⟨u, hu, v, hv, c, hc, da, db, dy, hAEq, hBEq, hYEq, hda, hdb, hdy, hCover, hSum⟩

#print axioms three_seed_blocks_and_nonseed_partition_with_cofactor_product
#print axioms three_seed_blocks_and_nonseed_partition

end OMA.Erdos1052Z11ThreeSeedBlockTail
