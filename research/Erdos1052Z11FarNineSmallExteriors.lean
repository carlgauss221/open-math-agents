import Erdos1052Z11ShortNinthExterior

namespace OMA.Erdos1052Z11FarNineSmallExteriors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)

/-- In a far profile, nine distinct exterior primes lie below the ninth cutoff. -/
theorem far_nine_small_exteriors {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ U : Finset ℕ, U ⊆ T ∧ U.card = 9 ∧
      ∀ p ∈ U, p < 180000000000000000000000000000 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let limit : ℕ := 180000000000000000000000000000
  let Short (A : Finset ℕ) : Prop := ∀ x ∈ A, x < limit
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
    _, _, _, _, _, _, _, _, _, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    _, _, _, hyHi, _⟩ := far_ninth_short_minimum h hS hm4 he4 hb hCore hAbsent
  have add_small {A : Finset ℕ} {k x : ℕ}
      (hA : A ⊆ T ∧ A.card = k ∧ Short A) (hx : x ∈ P \ (A ∪ C)) (hxHi : x < limit) :
      insert x A ⊆ T ∧ (insert x A).card = k + 1 ∧ Short (insert x A) := by
    obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
    have hxA : x ∉ A := fun hMem => hxOut (Finset.mem_union_left _ hMem)
    have hxT : x ∈ T :=
      Finset.mem_sdiff.mpr ⟨hxP, fun hMem => hxOut (Finset.mem_union_right _ hMem)⟩
    refine ⟨Finset.insert_subset hxT hA.1, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxA, hA.2.1]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hxHi
      · exact hA.2.2 z hz
  have hwHi : w < limit := hwy.trans hyHi
  have hvHi : v < limit := hvw.trans hwHi
  have huHi : u < limit := huv.trans hvHi
  have htHi : t < limit := htu.trans huHi
  have hsHi : s < limit := hst.trans htHi
  have hrHi : r < limit := hrs.trans hsHi
  have hqHi : q < limit := hqr.trans hrHi
  have hpHi : p < limit := hpq.trans hqHi
  have hEmpty : (∅ : Finset ℕ) ⊆ T ∧ (∅ : Finset ℕ).card = 0 ∧ Short ∅ :=
    ⟨Finset.empty_subset _, Finset.card_empty, by simp [Short]⟩
  have hOne := add_small hEmpty (by simpa only [Finset.empty_union] using hp) hpHi
  have hTwo := add_small hOne (by simpa only [Finset.insert_union, Finset.empty_union] using hq) hqHi
  have hThree := add_small hTwo (by simpa only [Finset.insert_union, Finset.empty_union] using hr) hrHi
  have hFour := add_small hThree (by simpa only [Finset.insert_union, Finset.empty_union] using hs) hsHi
  have hFive := add_small hFour (by simpa only [Finset.insert_union, Finset.empty_union] using ht) htHi
  have hSix := add_small hFive (by simpa only [Finset.insert_union, Finset.empty_union] using hu) huHi
  have hSeven := add_small hSix (by simpa only [Finset.insert_union, Finset.empty_union] using hv) hvHi
  have hEight := add_small hSeven (by simpa only [Finset.insert_union, Finset.empty_union] using hw) hwHi
  have hNine := add_small hEight (by simpa only [Finset.insert_union, Finset.empty_union] using hy) hyHi
  exact ⟨_, hNine⟩

end OMA.Erdos1052Z11FarNineSmallExteriors
