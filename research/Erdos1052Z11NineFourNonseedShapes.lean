import Erdos1052Z11NineFourTwoDirectEleven
import Erdos1052Z11NineFourTwoDirectElevenBounds
import Erdos1052Z11NineFourBinaryOppositeSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourNonseedShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds (core45_nine_one_eleven_remaining_counts)
open OMA.Erdos1052Z11NineFourTwoDirectEleven (core45_nine_four_two_direct_eleven)
open OMA.Erdos1052Z11NineFourTwoDirectElevenBounds (core45_nine_four_two_direct_eleven_bounds)
open OMA.Erdos1052Z11NineFourBinaryOppositeSuppliers (core45_nine_four_binary_opposite_suppliers)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- In the one-eleven, four-nonseed allocation, the eleven factor supplies two terminal
primes. The remaining nonseeds are attached to binary suppliers, and distinct suppliers
lie in opposite two-factor Sophie blocks. -/
theorem core45_nine_four_nonseed_shapes {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      19646 ≤ m ∧ B.card = 4 ∧
      ∃ r s t v p q : ℕ, N = {r, s, t, v} ∧
        r ≠ s ∧ r ≠ t ∧ r ≠ v ∧ s ≠ t ∧ s ≠ v ∧ t ≠ v ∧
        r < Y ∧ s < Y ∧ Y ∈ G ∧ p ∈ B ∧ (q ∈ B ∨ q = t) ∧
        19259 ≤ w r + w s ∧ w t + w v ≤ m - 19643 ∧
        (∀ a ∈ G, C a = ((if a = Y then {r,s} else ∅) ∪
          (if a = p then {t} else ∅)) ∪ (if a = q then {v} else ∅)) ∧
        (q ∈ B → p ≠ q →
          ∃ sign : Bool, p ∈ (Q sign).primeFactors ∧ q ∈ (Q (!sign)).primeFactors ∧
            (Q sign).primeFactors.card = 2 ∧ (Q (!sign)).primeFactors.card = 2) := by
  intro P T G m e X Y B E N C w Q hCount hNine hOne hFour
  obtain ⟨r, s, t, v, p, q, hN, hrs, hrt, hrv, hst, hsv, htv, hrY, hsY, hYG,
      hpB, hqCase, hCY, hCr, hCs, _, _, hMap⟩ :=
    core45_nine_four_two_direct_eleven h hS hm4 he4 hb hCore hCount hNine hOne hFour
  change N = {r,s,t,v} at hN
  change ∀ a ∈ G, C a = ((if a = Y then {r,s} else ∅) ∪
    (if a = p then {t} else ∅)) ∪ (if a = q then {v} else ∅) at hMap
  obtain ⟨hmLo, hWeight, hRemain⟩ :=
    core45_nine_four_two_direct_eleven_bounds h hS hm4 he4 hb hCore
      hCount hNine hOne hFour hrs hCY hCr hCs
  change (∑ a ∈ (N.erase r).erase s, w a) ≤ m - 19643 at hRemain
  have hTail : (N.erase r).erase s = {t,v} := by
    ext a
    simp only [hN, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨has, har, rfl | rfl | ha⟩
      · exact (har rfl).elim
      · exact (has rfl).elim
      · exact ha
    · rintro (rfl | rfl)
      · exact ⟨hst.symm, hrt.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hsv.symm, hrv.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  rw [hTail, Finset.sum_pair htv] at hRemain
  have hBCount : B.card = 4 := by
    rcases core45_nine_one_eleven_remaining_counts h hS hm4 he4 hb hCore
      hCount hNine hOne with ⟨_, hThree⟩ | ⟨hBC, _⟩
    · change N.card = 3 at hThree
      omega
    · exact hBC
  refine ⟨hmLo, hBCount, r, s, t, v, p, q, hN, hrs, hrt, hrv, hst, hsv, htv,
    hrY, hsY, hYG, hpB, hqCase, hWeight, hRemain, hMap, ?_⟩
  intro hqB hpq
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have htN : t ∈ N := by simp [hN]
  have hvN : v ∈ N := by simp [hN]
  have hBneY {a : ℕ} (ha : a ∈ B) : a ≠ Y := by
    intro haY
    have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have haX : a ∣ X := (Finset.mem_filter.mp ha).2
    have hOne : a ∣ 1 := hCoprime.gcd_eq_one ▸ Nat.dvd_gcd haX (haY ▸ dvd_refl a)
    have hLarge : 10 ^ 45 < a := (Finset.mem_filter.mp (hBG ha)).2
    have hEq := Nat.dvd_one.mp hOne
    exact (Nat.not_lt_of_ge (by decide : 1 ≤ (10 : ℕ)^45)) (hEq ▸ hLarge)
  have hNneY {a : ℕ} (ha : a ∈ N) : a ≠ Y := by
    intro haY
    have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
      rw [Nat.add_comm 1]
      exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
        (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
    exact (Finset.mem_filter.mp ha).2.2 (haY ▸ Nat.div_dvd_of_dvd h122)
  have hNnotB {a : ℕ} (ha : a ∈ N) : a ∉ B := by
    intro haB
    exact (Finset.mem_filter.mp ha).2.1
      ((Finset.mem_filter.mp haB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hpC : C p = {t} := by
    rw [hMap p (hBG hpB)]
    simp [hBneY hpB, hpq]
  have hqC : C q = {v} := by
    rw [hMap q (hBG hqB)]
    simp [hBneY hqB, hpq.symm]
  have hTerminal {a : ℕ} (ha : a ∈ N) : C a = ∅ := by
    have hap : a ≠ p := fun heq => hNnotB ha (heq.symm ▸ hpB)
    have haq : a ≠ q := fun heq => hNnotB ha (heq.symm ▸ hqB)
    rw [hMap a (Finset.mem_of_mem_filter _ ha)]
    simp [hNneY ha, hap, haq]
  have hOther (a : ℕ) (ha : a ∈ B) (hap : a ≠ p) (haq : a ≠ q) : C a = ∅ := by
    rw [hMap a (hBG ha)]
    simp [hBneY ha, hap, haq]
  exact core45_nine_four_binary_opposite_suppliers h hS hm4 he4 hb hCore
    hCount hNine hBCount hmLo hpB hqB hpq hpC hqC (hTerminal htN) (hTerminal hvN) hOther

#print axioms core45_nine_four_nonseed_shapes

end OMA.Erdos1052Z11NineFourNonseedShapes
