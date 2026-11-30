import Erdos1052Z11FarShortElevenFourLarge
import Erdos1052Z11RefinedFarNineWithTailCap
import Erdos1052Z11RefinedFarNineArithmetic
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenNinePrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarShortElevenFourLarge (core45_far_short_eleven_four_large)
open OMA.Erdos1052Z11RefinedFarNineWithTailCap (refined_far_nine_of_tail_cap_with_correction)
open OMA.Erdos1052Z11RefinedFarNineArithmetic (refined_far_nine_product_and_weight)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_four_large_with_correction)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Four large exterior primes give a tail bound with a correction of at most 10⁻³⁸. -/
theorem far_tail_cap_with_four_large {P C H : Finset ℕ}
    (hCP : C ⊆ P) (hCount : (P \ C).card ≤ 16) (hH : H ⊆ P \ C)
    (hHCard : H.card = 4) (hHBig : ∀ p ∈ H, 10 ^ 39 ≤ p)
    (D : Finset ℕ) (j L : ℕ) (hDP : D ⊆ P) (hDC : D.card = C.card + j)
    (hSmall : ∀ p ∈ D \ C, p < 10 ^ 39) (hL : 0 < L) (_hLHi : L ≤ 10 ^ 30)
    (hFloor : ∀ p ∈ P \ D, L ≤ p) :
    (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) * ((1 : ℚ) + 1 / 10 ^ 38) := by
  have hHAfter : H ⊆ P \ D := fun p hp =>
    have ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
    Finset.mem_sdiff.mpr
      ⟨hpP, fun hpD => (hSmall p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge (hHBig p hp)⟩
  have hCard : (P \ D).card ≤ (12 - j) + 4 := by
    have hC := Finset.card_sdiff_add_card_eq_card hCP
    have hD := Finset.card_sdiff_add_card_eq_card hDP
    omega
  exact abundance_tail_le_pow_of_four_large_with_correction hHAfter hHCard hCard hHBig hL hFloor

/-- The refined nine-prime prefix bounds also hold for the short eleven
exponents in the far sixteen-exterior window. -/
theorem core45_far_short_eleven_nine_prefix_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 9 ∧ (∀ p ∈ U, p < 134 * 10 ^ 26) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 708 ∧ (∏ p ∈ U, p) ≤ 7 * 10 ^ 213 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨H, hH, hHCard, hHBig⟩ :=
    core45_far_short_eleven_four_large h hS hm4 he4 hb hCore hAbsent heShort hCount
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTail := far_tail_cap_with_four_large hCP hCount hH hHCard (fun p hp => (hHBig p hp).le)
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
    hPair, _hrList, hsList, _htList, _huList, _hvList, _hwList, _hsFloor, _htFloor, _huFloor,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    htHi, huHi, hvHi, hwHi, hyHi, _⟩ :=
    refined_far_nine_of_tail_cap_with_correction h hS hm4 he4 hb hCore hAbsent hTail
  let U : Finset ℕ := {y, w, v, u, t, s, r, q, p}
  have hD1 : C ⊆ insert p C := Finset.subset_insert p C
  have hD2 := hD1.trans (Finset.subset_insert q (insert p C))
  have hD3 := hD2.trans (Finset.subset_insert r (insert q (insert p C)))
  have hD4 := hD3.trans (Finset.subset_insert s (insert r (insert q (insert p C))))
  have hD5 := hD4.trans (Finset.subset_insert t (insert s (insert r (insert q (insert p C)))))
  have hD6 := hD5.trans (Finset.subset_insert u (insert t (insert s (insert r (insert q (insert p C))))))
  have hD7 := hD6.trans (Finset.subset_insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))))
  have hD8 := hD7.trans (Finset.subset_insert w
    (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))))
  have inExterior {D : Finset ℕ} {x : ℕ} (hCD : C ⊆ D) (hx : x ∈ P \ D) : x ∈ T :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hC => (Finset.mem_sdiff.mp hx).2 (hCD hC)⟩
  have hUSub : U ⊆ T := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inExterior hD8 hy
    · exact inExterior hD7 hw
    · exact inExterior hD6 hv
    · exact inExterior hD5 hu
    · exact inExterior hD4 ht
    · exact inExterior hD3 hs
    · exact inExterior hD2 hr
    · exact inExterior hD1 hq
    · exact hp
  have hUCard : U.card = 9 := by
    let xs := [y, w, v, u, t, s, r, q, p]
    have hDistinct : xs.Nodup := by
      simp [xs]
      omega
    have hSet : xs.toFinset = U := by
      ext x
      simp [xs, U]
    rw [← hSet, List.toFinset_card_of_nodup hDistinct]
    rfl
  have hUSmall (x : ℕ) (hx : x ∈ U) : x < 134 * 10 ^ 26 := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hProducts := refined_far_nine_product_and_weight hPair hsList hpq hqr hrs hst
    htu huv hvw hwy htHi huHi hvHi hwHi hyHi
  exact ⟨U, hUSub, hUCard, hUSmall, hProducts.2, hProducts.1⟩

end OMA.Erdos1052Z11FarShortElevenNinePrefix
