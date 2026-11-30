import Erdos1052Z11ThreeSeedBlockTail
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11BinarySuccessorCofactor
import Erdos1052Z11JointElevenCofactorBudget
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourLargeJointSeedCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ThreeSeedBlockTail (three_seed_blocks_and_nonseed_partition_with_cofactor_product)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11BinarySuccessorCofactor (binary_seed_weight_cofactor_bound)
open OMA.Erdos1052Z11JointElevenCofactorBudget (eleven_seed_weight_cofactor_bound)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2700

/-- The three large seed representatives contribute three to the binary weight
and at most 638 to the eleven-adic weight. -/
theorem core45_joint_seed_weights_of_four_large {n b r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHigh : 838 ≤ n.factorization 11)
    (hGrid : let s := padicValNat 2 n / 2
      ∀ j c : ℕ, 1 ≤ j → j ≤ 100 → 0 < c → c ≤ 5 * 10 ^ 630 → c ≤ 5 * 11 ^ (8 * (j - 1)) →
        (¬ 11 ^ (8 * j) ∣ (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) + c) ∧
          (¬ 11 ^ (8 * j) ∣ (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) + c)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T \ S
    let m := padicValNat 2 n
    let e := n.factorization 11
    G.card ≤ 4 → (∏ p ∈ S, p) ≤ 10 ^ 630 → r ∈ G →
      (¬ r ∣ 2 ^ m + 1) → (¬ r ∣ 1 + 11 ^ e) →
      ∃ u ∈ G, ∃ v ∈ G, ∃ y ∈ G, G = {r, u, v, y} ∧
        u ∣ 2 ^ m + 1 ∧ v ∣ 2 ^ m + 1 ∧ y ∣ 1 + 11 ^ e ∧
        (∑ p ∈ G, padicValNat 11 (p + 1)) ≤ padicValNat 11 (r + 1) + 638 ∧
        (∑ p ∈ G, padicValNat 2 (p + 1)) = padicValNat 2 (r + 1) + 3 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T \ S
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change G.card ≤ 4 → (∏ p ∈ S, p) ≤ 10 ^ 630 → r ∈ G → _
  intro hGCount hProduct hr hrNoBinary hrNoEleven
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change 838 ≤ e at heHigh
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSSub : S ⊆ T := Finset.filter_subset _ _
  have hTPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hGInfo {p : ℕ} (hp : p ∈ G) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨A, B, hSplit, hALo, hBLo, _, _, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  rw [hmEq] at hSplit
  change X = A * B at hSplit
  have hBlockFloor : 5 * (∏ p ∈ S, p) < 2 ^ (s - 1) :=
    (Nat.mul_le_mul_left 5 hProduct).trans_lt
      ((by decide +kernel : 5 * 10 ^ 630 < (2 : ℕ) ^ 2502).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  have hALarge : (∏ p ∈ S, p) < A := Nat.lt_of_mul_lt_mul_left (hBlockFloor.trans_le hALo)
  have hBLarge : (∏ p ∈ S, p) < B := Nat.lt_of_mul_lt_mul_left (hBlockFloor.trans_le hBLo)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYMul : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYLarge : (∏ p ∈ S, p) < Y := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    rw [hYMul]
    exact (Nat.mul_le_mul_left 122 hProduct).trans_lt
      (((by decide +kernel : 122 * 10 ^ 630 < (11 : ℕ) ^ 838).trans_le
        (Nat.pow_le_pow_right (by decide) heHigh)).trans_le (Nat.le_add_left _ _))
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYRaw : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hrNo : ¬ r ∣ A * B * Y := by
    intro hDiv
    rcases (hGInfo hr).1.dvd_mul.mp hDiv with hrAB | hrY
    · have hrX : r ∣ X := by simpa only [hSplit] using hrAB
      exact hrNoBinary (hrX.trans hXRaw)
    · exact hrNoEleven (hrY.trans hYRaw)
  have hDiv : A * B * Y ∣ ∏ p ∈ T, p := by
    rw [← hSplit]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨u, hu, v, hv, y, hy, da, db, dc, haEq, hbEq, hyEq, _, _, _, hGSet, hGSums, hCofactors⟩ :=
    three_seed_blocks_and_nonseed_partition_with_cofactor_product hSSub hTPrime hGCount
      hr hrNo hDiv hALarge hBLarge hYLarge
  have huX : u ∣ X := by
    rw [hSplit]
    exact (show u ∣ A from ⟨da, haEq⟩).trans (dvd_mul_right A B)
  have hvX : v ∣ X := by
    rw [hSplit]
    exact (show v ∣ B from ⟨db, hbEq⟩).trans (dvd_mul_left B A)
  have huBinary := huX.trans hXRaw
  have hvBinary := hvX.trans hXRaw
  have hyEleven := (show y ∣ Y from ⟨dc, hyEq⟩).trans hYRaw
  have hu2 := binary_weight_of_even_seed (hGInfo hu).1 (hGInfo hu).2 (by omega : m % 2 = 0) huBinary
  have hv2 := binary_weight_of_even_seed (hGInfo hv).1 (hGInfo hv).2 (by omega : m % 2 = 0) hvBinary
  have hy2 := binary_weight_of_even_seed (hGInfo hy).1 (hGInfo hy).2 (by omega : e % 2 = 0)
    (by simpa only [Nat.add_comm] using hyEleven : y ∣ 11 ^ e + 1)
  have hSPos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hTPrime p (hSSub hp)).pos
  have hCofactorProduct : da * db * dc ≤ 10 ^ 630 :=
    (Nat.le_of_dvd hSPos hCofactors).trans hProduct
  have hPositive {Z p d : ℕ} (hLarge : (∏ t ∈ S, t) < Z) (hEq : Z = p * d) : 0 < d := by
    have hPos := hSPos.trans hLarge
    rw [hEq] at hPos
    exact Nat.pos_of_mul_pos_left hPos
  have hda := hPositive hALarge haEq
  have hdb := hPositive hBLarge hbEq
  have hdc := hPositive hYLarge hyEq
  have hPairCap := (Nat.le_mul_of_pos_right (da * db) hdc).trans hCofactorProduct
  have hdaCap := (Nat.le_mul_of_pos_right da hdb).trans hPairCap
  have hdbCap := (Nat.le_mul_of_pos_left db hda).trans hPairCap
  have hdcCap := (Nat.le_mul_of_pos_left dc (Nat.mul_pos hda hdb)).trans hCofactorProduct
  have hCap : (10 : ℕ) ^ 630 ≤ 10 ^ 806 := Nat.pow_le_pow_right (by decide) (by decide)
  obtain ⟨ca, hcaCap, hcaPos, hFMinus⟩ := hMinus
  obtain ⟨cb, hcbCap, hcbPos, hFPlus⟩ := hPlus
  have huEq : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * (ca * da) := by
    rw [hFMinus, haEq]
    ac_rfl
  have hvEq : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * (cb * db) := by
    rw [hFPlus, hbEq]
    ac_rfl
  have hyRawEq : 1 + 11 ^ e = 122 * y * dc := by
    rw [← hYMul, hyEq, Nat.mul_assoc]
  obtain ⟨ga, hga, hu11⟩ := binary_seed_weight_cofactor_bound
    hda (hdaCap.trans hCap) hcaPos hcaCap huEq (fun j hjLo hjHi hjCap =>
      (hGrid j (ca * da) hjLo hjHi (Nat.mul_pos hcaPos hda)
        (Nat.mul_le_mul hcaCap hdaCap) hjCap).1)
  obtain ⟨gb, hgb, hv11⟩ := binary_seed_weight_cofactor_bound
    hdb (hdbCap.trans hCap) hcbPos hcbCap hvEq (fun j hjLo hjHi hjCap =>
      (hGrid j (cb * db) hjLo hjHi (Nat.mul_pos hcbPos hdb)
        (Nat.mul_le_mul hcbCap hdbCap) hjCap).2)
  obtain ⟨gc, hgc, hy11⟩ := eleven_seed_weight_cofactor_bound heHigh hdc (hdcCap.trans hCap) hyRawEq
  have hPower : (11 : ℕ) ^ (ga + gb + gc) ≤ 10 ^ 630 := by
    rw [pow_add (11 : ℕ) (ga + gb) gc, pow_add (11 : ℕ) ga gb]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hga hgb) hgc).trans hCofactorProduct
  have hExponent : ga + gb + gc < 606 :=
    (Nat.pow_lt_pow_iff_right (by decide)).mp (hPower.trans_lt (by decide +kernel))
  refine ⟨u, hu, v, hv, y, hy, hGSet, huBinary, hvBinary, hyEleven, ?_, ?_⟩
  · rw [hGSums (fun p => padicValNat 11 (p + 1))]
    omega
  · rw [hGSums (fun p => padicValNat 2 (p + 1)), hu2, hv2, hy2]

end OMA.Erdos1052Z11FourLargeJointSeedCofactors
