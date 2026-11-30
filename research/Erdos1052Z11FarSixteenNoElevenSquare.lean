import Erdos1052Z11FarSixteenSquareHalfBounds
import Erdos1052Z11FarFourSeedTail
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11ElevenSquareBlockWeights
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11SophieBinaryElevenResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenNoElevenSquare

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11FarFourSeedTail (core45_far_four_seed_tail)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks eleven_square_seed_blocks)
open OMA.Erdos1052Z11ElevenSquareBlockWeights (low_eleven_square_block_weight high_eleven_square_block_weight)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le eleven_prefix_weight_le_295)
open OMA.Erdos1052Z11FarSixteenSquareHalfBounds (core45_far_sixteen_eleven_square_cutoff)
open OMA.Erdos1052Z11SophieBinaryElevenResidues (sophie_factors_add_not_dvd_eleven)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private W from Erdos1052Z11Without240283
open private den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

private theorem cofactor_of_block {p a N : ℕ} (hp : 0 < p) (hDvd : p ∣ a) (hSupport : a ∣ p * N) :
    ∃ d, a = p * d ∧ d ∣ N := by
  obtain ⟨d, hd⟩ := hDvd
  refine ⟨d, hd, Nat.dvd_of_mul_dvd_mul_left hp ?_⟩
  rw [← hd]
  exact hSupport

private theorem distinct_of_coprime_blocks {p q a b : ℕ} (hp : p.Prime)
    (hpa : p ∣ a) (hqb : q ∣ b) (hAB : a.Coprime b) : p ≠ q := by
  intro hEq
  exact (hp.coprime_iff_not_dvd.mp (hAB.coprime_dvd_left hpa)) (hEq ▸ hqb)

private theorem binary_weight_of_residue {F p d : ℕ} (hEq : F = p * d)
    (hResidue : ¬ 11 ^ 234 ∣ F + d) : padicValNat 11 (p + 1) ≤ 233 := by
  by_contra! hWeight
  have hDvd := (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero p)).2 hWeight
  have hFact : (p + 1) * d = F + d := by rw [hEq]; ring
  exact hResidue (hFact ▸ (dvd_mul_of_dvd_left hDvd d))

/-- The two remaining eleven squares contradict the exact successor balance. -/
theorem core45_far_eleven_square_impossible {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hsPrime : (padicValNat 2 n / 2).Prime) (hq : q = 191 ∨ q = 193)
    (heEq : n.factorization 11 = 2 * q ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  change T.card ≤ 16 → False
  intro hCount
  have hM : m = 2 * s := by dsimp only [s, m]; omega
  have hE : e = 2 * q ^ 2 := heEq
  have hsLo : 2503 ≤ s := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hsPrime (dvd_refl _)
  have hsOdd := hsPrime.odd_of_ne_two (by omega : s ≠ 2)
  obtain ⟨a, a', haProd, haLo, ha'Lo, haHi, ha'Hi, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  obtain ⟨f, f', hfProd, hfEq, hf'Eq, hfLo, hfHi, hf'Lo, hf'Hi⟩ := eleven_square_seed_blocks hq
  let A : List ℕ := [a, a']
  let B : List ℕ := [f, f']
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by
    rw [hM, haProd]
    simp [A]
  have hBProd : B.prod = (1 + 11 ^ e) / 122 := by
    rw [hE, hfProd]
    simp [B]
  have hALe (x : ℕ) (hx : x ∈ A) : 2 ^ (s - 1) ≤ 5 * x := by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact haLo
    · exact ha'Lo
  have hALarge (x : ℕ) (hx : x ∈ A) : 5 * 10 ^ 395 < x := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    exact ((by decide +kernel : 5 * (5 * 10 ^ 395 : ℕ) < 2 ^ 2502).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans_le (hALe x hx)
  have hBLarge (x : ℕ) (hx : x ∈ B) : 5 * 10 ^ 395 < x := by
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hfLo
    · exact (by decide +kernel : (5 : ℕ) * 10 ^ 395 ≤ 10 ^ 1206).trans_lt hf'Lo
  obtain ⟨U, r, hTail⟩ := core45_far_four_seed_tail h hS hm4 he4 hb hCore hAbsent
    hAProd hBProd hALarge hBLarge (by rfl : A.length + B.length = 4) hCount
  let R := T.erase r \ U
  have hrOut : r ∈ T \ U := hTail.nonseed_mem
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hRSub : R ⊆ T \ U := fun p hp => Finset.mem_sdiff.mpr
    ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
  have hOutP : T \ U ⊆ P := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hRPrime (p : ℕ) (hp : p ∈ R) : p.Prime := (hP p (hOutP (hRSub hp))).1
  have hNoR (p : ℕ) (hp : p ∈ R) : p ≠ r := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).1
  have hRpos := fun p hp => (hRPrime p hp).pos
  obtain ⟨u, hu, hua, haSupport, _⟩ := hTail.binary_block_support a (by simp [A])
  obtain ⟨v, hv, hva', ha'Support, _⟩ := hTail.binary_block_support a' (by simp [A])
  obtain ⟨c, hc, hcf, hfSupport, _⟩ := hTail.block_support f (by simp [A, B])
  obtain ⟨d, hd, hdf', hf'Support, _⟩ := hTail.block_support f' (by simp [A, B])
  change u ∈ R at hu
  change v ∈ R at hv
  change c ∈ R at hc
  change d ∈ R at hd
  have hSeedDvd : A.prod * B.prod ∣ ∏ p ∈ T, p := by
    rw [hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hADiv := (dvd_mul_right A.prod B.prod).trans hSeedDvd
  have hBDiv := (dvd_mul_left B.prod A.prod).trans hSeedDvd
  have hAAB : a.Coprime a' := coprime_of_mul_dvd_prime_product hPrime (by simpa [A] using hADiv)
  have hBB : f.Coprime f' := coprime_of_mul_dvd_prime_product hPrime (by simpa [B] using hBDiv)
  have hAB := coprime_of_mul_dvd_prime_product hPrime hSeedDvd
  have hCross {p p'} (hp : p ∈ R) (hpA : p ∣ A.prod) (hpB : p' ∣ B.prod) : p ≠ p' :=
    distinct_of_coprime_blocks (hRPrime p hp) hpA hpB hAB
  have huv := distinct_of_coprime_blocks (hRPrime u hu) hua hva' hAAB
  have hcd := distinct_of_coprime_blocks (hRPrime c hc) hcf hdf' hBB
  have huc := hCross hu (hua.trans (List.dvd_prod (by simp [A]))) (hcf.trans (List.dvd_prod (by simp [B])))
  have hud := hCross hu (hua.trans (List.dvd_prod (by simp [A]))) (hdf'.trans (List.dvd_prod (by simp [B])))
  have hvc := hCross hv (hva'.trans (List.dvd_prod (by simp [A]))) (hcf.trans (List.dvd_prod (by simp [B])))
  have hvd := hCross hv (hva'.trans (List.dvd_prod (by simp [A]))) (hdf'.trans (List.dvd_prod (by simp [B])))
  have hSet : T \ U = ({r, u, v, c, d} : Finset ℕ) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hrOut (Finset.insert_subset (hRSub hu)
        (Finset.insert_subset (hRSub hv) (Finset.insert_subset (hRSub hc) (Finset.singleton_subset_iff.mpr (hRSub hd)))))
    · rw [hTail.tail_card]
      simp [Ne.symm (hNoR u hu), Ne.symm (hNoR v hv),
        Ne.symm (hNoR c hc), Ne.symm (hNoR d hd), huv, huc, hud, hvc, hvd, hcd]
  have huHi : u ≤ 2 ^ (s + 1) := (Nat.le_of_dvd (hALarge a (by simp [A])).pos hua).trans haHi
  have hvHi : v ≤ 2 ^ (s + 1) := (Nat.le_of_dvd (hALarge a' (by simp [A])).pos hva').trans ha'Hi
  have hcHi : c ≤ 10 ^ 400 := (Nat.le_of_dvd hfLo.pos hcf).trans hfHi
  have hdHi : d ≤ 11 ^ (e - 2 * q) := by
    rw [hE]
    exact (Nat.le_of_dvd hf'Lo.pos hdf').trans hf'Hi
  let N := ∏ p ∈ U, p
  let NB := ∏ p ∈ U.filter (· ∣ A.prod), p
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hPrime p (hTail.prefix_subset hp)).pos
  have hNPos : 0 < N := Finset.prod_pos hUPos
  have hNBPos : 0 < NB := Finset.prod_pos fun p hp => hUPos p (Finset.mem_of_mem_filter p hp)
  have hNCap : N ≤ 10 ^ 304 := hTail.prefix_prod
  have hNBCap : NB ≤ 8 * 10 ^ 239 := hTail.prefix_binary_prod
  obtain ⟨du, huEq, hduDiv⟩ := cofactor_of_block (hRpos u hu) hua haSupport
  obtain ⟨dv, hvEq, hdvDiv⟩ := cofactor_of_block (hRpos v hv) hva' ha'Support
  obtain ⟨dc, hcEq, hdcDiv⟩ := cofactor_of_block (hRpos c hc) hcf hfSupport
  obtain ⟨dd, hdEq, hddDiv⟩ := cofactor_of_block (hRpos d hd) hdf' hf'Support
  have hrMem : r ∈ P := hOutP hrOut
  have hrTwoBig : (2 : ℕ) ^ (m - 1387) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) (two_pow_dvd_of_binary_weight hTail.nonseed_weight)
  have hrPower : (2 : ℕ) ^ 3619 ≤ r + 1 :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans hrTwoBig
  have heLo : 72962 ≤ e := by rcases hq with rfl | rfl <;> rw [hE] <;> decide
  have hsHi : s < 3797 := by
    by_contra! hsBig
    let L : ℕ := 10 ^ 902
    let D := C ∪ U
    let D' := insert c D
    have hcRest : c ∈ P \ D := by
      obtain ⟨hcT, hcU⟩ := Finset.mem_sdiff.mp (hRSub hc)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hcT).1, fun hMem =>
        (Finset.mem_union.mp hMem).elim (Finset.mem_sdiff.mp hcT).2 hcU⟩
    have hDP : D ⊆ P := Finset.union_subset hCP (hTail.prefix_subset.trans Finset.sdiff_subset)
    have hDP' : D' ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hcRest).1 hDP
    have hDAfter : P \ D = T \ U := by
      ext p
      simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
    have hCard : (P \ D').card ≤ 7 := calc
      _ ≤ (P \ D).card := Finset.card_le_card (Finset.sdiff_subset_sdiff_right P (Finset.subset_insert _ _))
      _ = 5 := by rw [hDAfter]; exact hTail.tail_card
      _ ≤ 7 := by decide
    have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
      (Finset.mem_sdiff.mp (hTail.prefix_subset hpU)).2 hpC
    have hDden : (∏ p ∈ D, W p).den ≤ 10 ^ 498 :=
      core45_prefix_reduced_den_le hb hDisjoint hUPos hNCap
    have hCdenDvd : (W c).den ∣ c := by
      simpa only [Finset.prod_singleton] using
        (den_weight_product_dvd (U := {c}) (fun p hp => Finset.mem_singleton.mp hp ▸ (hRpos c hc)))
    have hCden := (Nat.le_of_dvd (hRpos c hc) hCdenDvd).trans hcHi
    have hDen : (∏ p ∈ D', W p).den ≤ 10 ^ 898 := by
      rw [show D' = insert c D from rfl, Finset.prod_insert (Finset.mem_sdiff.mp hcRest).2]
      exact (Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)).trans
        ((Nat.mul_le_mul hCden hDden).trans (by decide +kernel))
    have hALo (x : ℕ) (hx : x ∈ A) : L * (8 * 10 ^ 239) < x := by
      apply Nat.lt_of_mul_lt_mul_left (a := 5)
      exact ((by decide +kernel : 5 * (L * (8 * 10 ^ 239)) < (2 : ℕ) ^ 3796).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans_le (hALe x hx)
    have huLo : L < u := Nat.lt_of_mul_lt_mul_right ((hALo a (by simp [A])).trans_le
      ((Nat.le_of_dvd (Nat.mul_pos (hRpos u hu) hNBPos) haSupport).trans (Nat.mul_le_mul_left u hNBCap)))
    have hvLo : L < v := Nat.lt_of_mul_lt_mul_right ((hALo a' (by simp [A])).trans_le
      ((Nat.le_of_dvd (Nat.mul_pos (hRpos v hv) hNBPos) ha'Support).trans (Nat.mul_le_mul_left v hNBCap)))
    have hdLo : L < d := Nat.lt_of_mul_lt_mul_right
      (((Nat.mul_le_mul_left L hNCap).trans (by decide +kernel : L * 10 ^ 304 ≤ 10 ^ 1206)).trans_lt
        (hf'Lo.trans_le (Nat.le_of_dvd (Nat.mul_pos (hRpos d hd) hNPos) hf'Support)))
    have hrLo : L < r := by
      have h := (by decide +kernel : L + 1 < (2 : ℕ) ^ 3619).trans_le hrPower
      omega
    have hBig (p : ℕ) (hp : p ∈ P \ D') : L ≤ p := by
      obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
      have hp' : p ∈ P \ D := Finset.mem_sdiff.mpr ⟨hpP, fun hpD => hpOut (Finset.mem_insert_of_mem hpD)⟩
      rw [hDAfter, hSet] at hp'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      · exact hrLo.le
      · exact huLo.le
      · exact hvLo.le
      · exact (hpOut (Finset.mem_insert_self _ D)).elim
      · exact hdLo.le
    have hmBig : L ≤ 2 ^ m := (by decide +kernel : L ≤ (2 : ℕ) ^ 3619).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have heBig : L ≤ 11 ^ e := (by decide +kernel : L ≤ (11 : ℕ) ^ 900).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact no_abundance_balance_of_large_tail_at_seven_reduced (fun p hp => (hP p hp).1.pos)
      hDP' hDen hCard hBig hmBig heBig (by decide +kernel) (abundance_eq_of_balance hP E)
  obtain ⟨k, hk, _, hFMinus⟩ := hMinus
  obtain ⟨l, hl, _, hFPlus⟩ := hPlus
  have hRawCap (f t : ℕ) (hf : f ≤ 5) (ht : t ∣ NB) : f * t ≤ 40 * 10 ^ 239 :=
    (Nat.mul_le_mul hf ((Nat.le_of_dvd hNBPos ht).trans hNBCap)).trans (by decide +kernel)
  have hu11 := binary_weight_of_residue (p := u) (d := k * du)
    (by rw [hFMinus, huEq]; ac_rfl)
    (sophie_factors_add_not_dvd_eleven hsLo hsHi hsOdd (hRawCap k du hk hduDiv)).1
  have hv11 := binary_weight_of_residue (p := v) (d := l * dv)
    (by rw [hFPlus, hvEq]; ac_rfl)
    (sophie_factors_add_not_dvd_eleven hsLo hsHi hsOdd (hRawCap l dv hl hdvDiv)).2
  have hqLo : 191 ≤ q := by omega
  have hq2 : 2 * q ≤ e := by rcases hq with rfl | rfl <;> rw [hE] <;> decide
  have hc11 := low_eleven_square_block_weight (c := c) (d := dc) hqLo ((Nat.le_of_dvd hNPos hdcDiv).trans hNCap)
    (by rw [hfEq, hcEq]; ac_rfl)
  have hd11 := high_eleven_square_block_weight (c := d) (d := dd) hqLo hq2 ((Nat.le_of_dvd hNPos hddDiv).trans hNCap)
    (by rw [hE, hf'Eq, hdEq]; ac_rfl)
  let w (p : ℕ) := padicValNat 11 (p + 1)
  have hCore11 : (∑ p ∈ C, w p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hPrefix11 : (∑ p ∈ U, w p) ≤ 295 :=
    eleven_prefix_weight_le_295 hTail.prefix_card hUPos hNCap
  have hWeight : e = ∑ p ∈ P, w p := core45_eleven_weight_eq hP E hm4 he4
  rw [← Finset.sum_sdiff hCP] at hWeight
  change e = (∑ p ∈ T, w p) + ∑ p ∈ C, w p at hWeight
  rw [← Finset.sum_sdiff (show U ⊆ T from hTail.prefix_subset), hSet] at hWeight
  have hSum : (∑ p ∈ ({r, u, v, c, d} : Finset ℕ), w p) = w r + w u + w v + w c + w d := by
    simp [Finset.sum_insert, Ne.symm (hNoR u hu), Ne.symm (hNoR v hv), Ne.symm (hNoR c hc),
      Ne.symm (hNoR d hd), huv, huc, hud, hvc, hvd, hcd, Nat.add_assoc]
  rw [hSum] at hWeight
  have hrWeight : e - 1425 ≤ w r := by
    change w u ≤ 233 at hu11
    change w v ≤ 233 at hv11
    change w c ≤ 293 at hc11
    change w d ≤ 291 at hd11
    omega
  have hrDiv11 : 11 ^ (e - 1425) ∣ r + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero r)).2 hrWeight
  have hrDiv2 : (2 : ℕ) ^ 3619 ∣ r + 1 := two_pow_dvd_of_binary_weight
    ((by omega : 3619 ≤ m - 1387).trans hTail.nonseed_weight)
  have hrJoint : (2 : ℕ) ^ 3619 * 11 ^ (e - 1425) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r)
      (((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd hrDiv2 hrDiv11)
  have hDsmall : 11 ^ (e - 2 * q) < r + 1 := calc
    _ < (11 : ℕ) ^ (1046 + (e - 1425)) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ = 11 ^ 1046 * 11 ^ (e - 1425) := pow_add _ _ _
    _ ≤ 2 ^ 3619 * 11 ^ (e - 1425) := Nat.mul_le_mul_right _ (by decide +kernel)
    _ ≤ _ := hrJoint
  have hBinSmall : 2 ^ (s + 1) < r + 1 :=
    (Nat.pow_lt_pow_right (by decide) (by omega)).trans_le hrTwoBig
  have hCsmall : 10 ^ 400 < r + 1 := (by decide +kernel : (10 : ℕ) ^ 400 < 2 ^ 3619).trans_le hrPower
  have hrDivE : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hrMem).mul_left _
  have hrP := (hP r hrMem).1
  have hIntoSuccessors := (hrP.dvd_mul.mp hrDivE).resolve_left fun hrSeeds =>
    (hrP.dvd_mul.mp hrSeeds).elim hTail.nonseed_not_binary hTail.nonseed_not_eleven
  obtain ⟨z, hzP, hSupplier⟩ := (hrP.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hIntoSuccessors
  have hzGe := two_mul_le hrP (hP r hrMem).2 (hP z hzP).1 (hP z hzP).2 hSupplier
  have hzLo : r + 1 ≤ z := by have := hrP.two_le; omega
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 400 := by
    decide +kernel
  have hzT : z ∈ T := Finset.mem_sdiff.mpr ⟨hzP, fun hzC =>
    ((hCoreSmall b hb z hzC).trans hCsmall).not_ge hzLo⟩
  have hzOut : z ∈ T \ U := Finset.mem_sdiff.mpr ⟨hzT, fun hzU =>
    ((hTail.prefix_lt z hzU).trans_le (by decide : (5 : ℕ) * 10 ^ 59 ≤ 10 ^ 400)).trans hCsmall
      |>.not_ge hzLo⟩
  rw [hSet] at hzOut
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzOut
  rcases hzOut with rfl | rfl | rfl | rfl | rfl
  · omega
  · exact hBinSmall.not_ge (hzLo.trans huHi)
  · exact hBinSmall.not_ge (hzLo.trans hvHi)
  · exact hCsmall.not_ge (hzLo.trans hcHi)
  · exact hDsmall.not_ge (hzLo.trans hdHi)

/-- At sixteen exterior primes both half-exponents must be prime. -/
theorem core45_far_sixteen_prime_half_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      (padicValNat 2 n / 2).Prime ∧ (n.factorization 11 / 2).Prime := by
  dsimp only
  intro hCount
  rcases core45_far_sixteen_eleven_square_cutoff h hS hm4 he4 hb hCore hAbsent hCount with
    hPrime | ⟨p, q, hp, _, hSP, hTQ, hq, _⟩
  · exact hPrime
  · exact (core45_far_eleven_square_impossible h hS hm4 he4 hb hCore hAbsent (hSP.symm ▸ hp) hq
      (by omega) hCount).elim

end OMA.Erdos1052Z11FarSixteenNoElevenSquare
