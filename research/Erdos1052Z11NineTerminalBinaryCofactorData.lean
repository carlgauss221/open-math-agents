import Erdos1052Z11NineJointCofactorData
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11Core45SeedSmallOrders

namespace OMA.Erdos1052Z11NineTerminalBinaryCofactorData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineJointCofactorData (core45_nine_joint_cofactor_data)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- A binary source and its only large child share the ordinary cofactor
budget when the child is terminal. -/
theorem core45_nine_terminal_binary_cofactor_data {n b x s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → x ∈ B → C x = {s} → C s = ∅ →
      ∃ A F : ℕ, 0 < A ∧ 0 < F ∧ A * F ≤ 10 ^ 508 ∧
        x + 1 = 2 * 11 ^ j x * A * s ∧ s + 1 = 2 ^ w s * 11 ^ j s * F := by
  intro P T G m B C w j hCount hNine hxB hCx hCs
  change m % 4 = 2 at hm4
  have hxG : x ∈ G := Finset.mem_of_mem_filter _ hxB
  have hsC : s ∈ C x := hCx.symm ▸ Finset.mem_singleton_self s
  obtain ⟨hsG, hsDvd⟩ := Finset.mem_filter.mp hsC
  have hxBig : (10 : ℕ) ^ 45 < x := (Finset.mem_filter.mp hxG).2
  have hxs : x ≠ s := by
    intro hEq
    have hxDvdOne : x ∣ 1 :=
      (Nat.dvd_add_iff_right (dvd_refl x)).mpr (hEq.symm ▸ hsDvd)
    exact (by decide : ¬ (10 : ℕ) ^ 45 < 1) (Nat.dvd_one.mp hxDvdOne ▸ hxBig)
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hxPrime : x.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hxG)))
  have hxTwo : x ≠ 2 := ((by decide : (2 : ℕ) ≤ 10 ^ 45).trans_lt hxBig).ne'
  have hxRaw : x ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hxB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hwX : w x = 1 := binary_weight_of_even_seed hxPrime hxTwo (by omega) hxRaw
  obtain ⟨cf, hPositive, hJoint, hShape⟩ :=
    core45_nine_joint_cofactor_data h hS hm4 he4 hb hCore hCount hNine
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  have hSub : ({x,s} : Finset ℕ) ⊆ G :=
    Finset.insert_subset hxG (Finset.singleton_subset_iff.mpr hsG)
  have hCap : cf x * cf s ≤ 10 ^ 508 := calc
    _ = ∏ p ∈ ({x,s} : Finset ℕ), cf p := by rw [Finset.prod_pair hxs]
    _ ≤ ∏ p ∈ G, cf p := Finset.prod_le_prod_of_subset_of_one_le' hSub
      (fun p hp _ => Nat.succ_le_of_lt (hPositive p hp))
    _ ≤ _ := hJoint
  have hxShape : x + 1 = 2 * 11 ^ j x * cf x * s := by
    simpa only [hwX, pow_one, hCx, Finset.prod_singleton] using hShape x hxG
  have hsShape : s + 1 = 2 ^ w s * 11 ^ j s * cf s := by
    simpa only [hCs, Finset.prod_empty, mul_one] using hShape s hsG
  exact ⟨cf x, cf s, hPositive x hxG, hPositive s hsG, hCap, hxShape, hsShape⟩

#print axioms core45_nine_terminal_binary_cofactor_data

end OMA.Erdos1052Z11NineTerminalBinaryCofactorData
