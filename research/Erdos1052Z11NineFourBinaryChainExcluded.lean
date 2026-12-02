import Erdos1052Z11NineFourBinaryChainWindow
import Erdos1052Z11NineFourNonseedShapes
import Erdos1052Z11NineSophieSingletonChainComposites
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourBinaryChainExcluded

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NineFourBinaryChainWindow (core45_nine_four_binary_chain_window)
open OMA.Erdos1052Z11NineFourNonseedShapes (core45_nine_four_nonseed_shapes)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11NineSophieSingletonChainComposites
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- With four large nonseeds, each of the two outside the eleven component
has a binary seed factor as its immediate supplier. -/
theorem core45_nine_four_nonseed_binary_parents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ a, a.Prime ∧ a ≠ 2 ∧ a ^ 2 ∣ n ↔ a = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun a => 10 ^ 45 < a)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let u := m / 2
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun a => a ∣ X)
    let E := G.filter (fun a => a ∣ Y)
    let N := G.filter (fun a => ¬ a ∣ 2 ^ m + 1 ∧ ¬ a ∣ 1 + 11 ^ e)
    let C (a : ℕ) := G.filter (fun q => q ∣ a + 1)
    let w (a : ℕ) := padicValNat 2 (a + 1)
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      19646 ≤ m ∧ B.card = 4 ∧
      ∃ r s t v p q : ℕ, N = {r,s,t,v} ∧
        r ≠ s ∧ r ≠ t ∧ r ≠ v ∧ s ≠ t ∧ s ≠ v ∧ t ≠ v ∧
        r < Y ∧ s < Y ∧ Y ∈ G ∧ p ∈ B ∧ q ∈ B ∧
        19259 ≤ w r + w s ∧ w t + w v ≤ m - 19643 ∧
        (∀ a ∈ G, C a = ((if a = Y then {r,s} else ∅) ∪
          (if a = p then {t} else ∅)) ∪ (if a = q then {v} else ∅)) ∧
        (p ≠ q → ∃ sign : Bool, p ∈ (Q sign).primeFactors ∧ q ∈ (Q (!sign)).primeFactors ∧
          (Q sign).primeFactors.card = 2 ∧ (Q (!sign)).primeFactors.card = 2) := by
  intro P T G m e u X Y B E N C w Q hCount hNine hOne hFourN
  obtain ⟨hmLo, hFourB, r,s,t,v,p,q,hN,hrs,hrt,hrv,hst,hsv,htv,hrY,hsY,
    hYG,hpB,hqCase,hYWeight,hBWeight,hMap,hBlocks⟩ :=
    core45_nine_four_nonseed_shapes h hS hm4 he4 hb hCore hCount hNine hOne hFourN
  change N = {r,s,t,v} at hN
  change ∀ a ∈ G, C a = ((if a = Y then {r,s} else ∅) ∪
    (if a = p then {t} else ∅)) ∪ (if a = q then {v} else ∅) at hMap
  have hqB : q ∈ B := by
    rcases hqCase with hqB | hEq
    · exact hqB
    subst q
    exfalso
    have hBG : B ⊆ G := Finset.filter_subset _ _
    have hNG : N ⊆ G := Finset.filter_subset _ _
    have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hrN : r ∈ N := by simp [hN]
    have hsN : s ∈ N := by simp [hN]
    have htN : t ∈ N := by simp [hN]
    have hvN : v ∈ N := by simp [hN]
    have hBNe {a d : ℕ} (ha : a ∈ B) (hd : d ∈ N) : a ≠ d := by
      intro hEq
      have hRaw : a ∣ 2 ^ m + 1 := (Finset.mem_filter.mp ha).2.trans
        (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
      exact (Finset.mem_filter.mp hd).2.1 (hEq ▸ hRaw)
    have hNNeY {a : ℕ} (ha : a ∈ N) : a ≠ Y := by
      intro hEq
      have h122 : 122 ∣ 1 + 11 ^ e := by
        rw [Nat.add_comm 1]
        exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
          (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
      exact (Finset.mem_filter.mp ha).2.2 (hEq ▸ Nat.div_dvd_of_dvd h122)
    have hBNeY {a : ℕ} (ha : a ∈ B) : a ≠ Y := by
      intro hEq
      have hX : a ∣ X := (Finset.mem_filter.mp ha).2
      have hY : a ∣ Y := hEq ▸ dvd_refl a
      have hCoprime : X.Coprime Y :=
        (OMA.Erdos1052Z11ExteriorSeedFactors.core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
      have hOne : a ∣ 1 := hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hX hY
      have hLarge : 10 ^ 45 < a := (Finset.mem_filter.mp (hBG ha)).2
      have hEqOne := Nat.dvd_one.mp hOne
      exact (Nat.not_lt_of_ge (by decide : 1 ≤ (10 : ℕ)^45)) (hEqOne ▸ hLarge)
    have hCY : C Y = {r,s} := by
      rw [hMap Y hYG]
      simp [Ne.symm (hBNeY hpB), Ne.symm (hNNeY htN)]
    have hCr : C r = ∅ := by
      rw [hMap r (hNG hrN)]
      simp [hNNeY hrN, Ne.symm (hBNe hpB hrN), hrt]
    have hCs : C s = ∅ := by
      rw [hMap s (hNG hsN)]
      simp [hNNeY hsN, Ne.symm (hBNe hpB hsN), hst]
    have hCp : C p = {t} := by
      rw [hMap p (hBG hpB)]
      simp [hBNeY hpB, hBNe hpB htN]
    have hCt : C t = {v} := by
      rw [hMap t (hNG htN)]
      simp [hNNeY htN, Ne.symm (hBNe hpB htN)]
    have hCv : C v = ∅ := by
      rw [hMap v (hNG hvN)]
      simp [hNNeY hvN, Ne.symm (hBNe hpB hvN), htv.symm]
    have hOthers (a : ℕ) (ha : a ∈ B) (hne : a ≠ p) : C a = ∅ := by
      rw [hMap a (hBG ha)]
      simp [hBNeY ha, hne, hBNe ha htN]
    obtain ⟨huLo,huHi,huIndex,sign,hQ,hPrime⟩ := core45_nine_four_binary_chain_window h hS hm4 he4 hb hCore
      hCount hNine hOne hFourB hFourN hN hrs hrt hrv hst hsv htv hYG hCY hCr hCs hpB hCp hCt hCv hOthers
    change Q sign = p at hQ
    change (Q sign).Prime at hPrime
    have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
    rcases nine_sophie_singleton_chain_block_obstruction sign huPrime huIndex huLo huHi with hComposite | hSmall
    · exact hComposite hPrime
    obtain ⟨d,hdPrime,hdTwo,hdEleven,hdSize,hdDvd⟩ := hSmall
    change d ∣ Q sign + 1 at hdDvd
    rw [hQ] at hdDvd
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_filter _ (hGP (hBG hpB))))
    have hpSeed : p ∣ X * Y := ((Finset.mem_filter.mp hpB).2).trans (dvd_mul_right X Y)
    exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore
      hpPrime hpSeed hdPrime hdTwo hdEleven hdSize hdDvd
  exact ⟨hmLo,hFourB,r,s,t,v,p,q,hN,hrs,hrt,hrv,hst,hsv,htv,hrY,hsY,hYG,hpB,hqB,
    hYWeight,hBWeight,hMap,hBlocks hqB⟩

#print axioms core45_nine_four_nonseed_binary_parents

end OMA.Erdos1052Z11NineFourBinaryChainExcluded
