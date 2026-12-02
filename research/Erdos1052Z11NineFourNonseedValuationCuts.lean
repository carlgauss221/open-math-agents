import Erdos1052Z11NineFourDistinctSupplierJointCuts
import Erdos1052Z11NineFourUniqueSupplierBinaryFloor

namespace OMA.Erdos1052Z11NineFourNonseedValuationCuts

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NineFourBinaryChainExcluded (core45_nine_four_nonseed_binary_parents)
open OMA.Erdos1052Z11NineFourDistinctSupplierJointCuts (core45_nine_four_distinct_supplier_joint_cuts)
open OMA.Erdos1052Z11NineFourUniqueSupplierBinaryFloor (core45_nine_four_unique_supplier_binary_floor)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000

/-- Four large nonseeds force a binary valuation of at least 23870. Below
40002 the two direct binary children have distinct suppliers and the eleven
valuation has the corresponding profile-specific upper bounds. -/
theorem core45_nine_four_nonseed_valuation_cuts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ a, a.Prime ∧ a ≠ 2 ∧ a ^ 2 ∣ n ↔ a = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun a => 10 ^ 45 < a)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun a => a ∣ Y)
    let N := G.filter (fun a => ¬ a ∣ 2 ^ m + 1 ∧ ¬ a ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      23870 ≤ m ∧ (m < 40002 → e ≤ 95390 ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ 91578)) := by
  intro P T G m e Y E N hCount hNine hOne hFourN
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun a => a ∣ X)
  let C (a : ℕ) := G.filter (fun q => q ∣ a + 1)
  obtain ⟨hmLo,hFourB,r,s,t,v,p,q,_,_,_,_,_,_,_,_,_,_,hpB,_,_,_,hMap,_⟩ :=
    core45_nine_four_nonseed_binary_parents h hS hm4 he4 hb hCore hCount hNine hOne hFourN
  change ∀ a ∈ G, C a = ((if a = Y then {r,s} else ∅) ∪
    (if a = p then {t} else ∅)) ∪ (if a = q then {v} else ∅) at hMap
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hBNeY {a : ℕ} (ha : a ∈ B) : a ≠ Y := by
    intro hEq
    have haX : a ∣ X := (Finset.mem_filter.mp ha).2
    have haY : a ∣ Y := hEq ▸ dvd_refl a
    have hDvd : a ∣ 1 := hCoprime.gcd_eq_one ▸ Nat.dvd_gcd haX haY
    have hLarge : 10 ^ 45 < a := (Finset.mem_filter.mp (hBG ha)).2
    have haOne := Nat.dvd_one.mp hDvd
    exact (Nat.not_lt_of_ge (by decide : 1 ≤ (10 : ℕ)^45)) (haOne ▸ hLarge)
  by_cases hpq : p = q
  · subst q
    have hOther (a : ℕ) (ha : a ∈ B) (hne : a ≠ p) : C a = ∅ := by
      rw [hMap a (hBG ha)]
      simp [hBNeY ha,hne]
    have hFloor : 40002 ≤ m := core45_nine_four_unique_supplier_binary_floor h hS hm4 he4 hb hCore
      hCount hNine hFourB hmLo hpB hOther
    exact ⟨(by decide : 23870 ≤ 40002).trans hFloor,fun hm => (Nat.not_lt_of_ge hFloor hm).elim⟩
  · have hSingle (a : ℕ) (ha : a ∈ B) : (C a).card ≤ 1 := by
      rw [hMap a (hBG ha)]
      by_cases hap : a = p
      · subst a
        simp [hBNeY ha,hpq]
      by_cases haq : a = q
      · subst a
        simp [hBNeY ha,hap]
      · simp [hBNeY ha,hap,haq]
    obtain ⟨hFloor,heCap,heFar⟩ := core45_nine_four_distinct_supplier_joint_cuts
      h hS hm4 he4 hb hCore hCount hNine hOne hFourN hSingle
    exact ⟨hFloor,fun _ => ⟨heCap,heFar⟩⟩

#print axioms core45_nine_four_nonseed_valuation_cuts

end OMA.Erdos1052Z11NineFourNonseedValuationCuts
