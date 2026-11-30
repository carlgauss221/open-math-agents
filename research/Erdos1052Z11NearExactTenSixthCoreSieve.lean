import Erdos1052Z11NearExactTenSixthCoreData
import Erdos1052Z11Core46SieveTable
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSixthCoreCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open private smallDivisors from Erdos1052Z11Core46SieveTable
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def L : ℕ := 22 * 10 ^ 26
private def H : ℕ := 41 * 10 ^ 27

private def divisor (x : ℕ) : ℕ :=
  (smallDivisors.find? fun d => x % d == 0).getD 1

private def cell (b c x : ℕ) : Bool :=
  let d := divisor x
  decide (2 ≤ d ∧ d < x ∧ d ∣ x) ||
    (decide (x ∈ nearExactTenSixthHighCoreList b c) ||
      decide (squarePower x 2 96 (x - 1) % x ≠ 1 % x))

/-- Check one exponent row, skipping powers outside the stated window. -/
def highCoreRow (b c d j : ℕ) : Bool :=
  let base := 11 ^ j * d
  let lo := (L / base).log2
  let hi := min 95 (H / base).log2
  (List.range (hi - lo)).all fun i =>
    cell b c (2 ^ (i + lo + 1) * base - 1)

private theorem cell_accepts {b c x : ℕ} (hx : x.Prime) (hLo : L ≤ x) (hHi : x < H)
    (hCell : cell b c x = true) : x ∈ nearExactTenSixthHighCoreCandidates b c := by
  unfold cell at hCell
  rcases Bool.or_eq_true_iff.mp hCell with hFactor | hElse
  · obtain ⟨hDLo,hDHi,hDvd⟩ := of_decide_eq_true hFactor
    exact (Nat.not_prime_of_dvd_of_lt hDvd hDLo hDHi hx).elim
  rcases Bool.or_eq_true_iff.mp hElse with hKeep | hFermat
  · exact List.mem_toFinset.mpr (of_decide_eq_true hKeep)
  · exfalso
    have hTwo : 2 < x := (by decide +kernel : 2 < L).trans_le hLo
    have hNo : ¬ x ∣ 2 :=
      fun h => (not_le_of_gt hTwo) (Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h)
    have hCoprime := (hx.coprime_iff_not_dvd.mpr hNo).symm
    have hBits : x - 1 < (2 : ℕ) ^ 96 := (Nat.sub_le x 1).trans_lt
      (hHi.trans (by decide +kernel))
    have hBad : squarePower x 2 96 (x - 1) % x ≠ 1 % x := of_decide_eq_true hFermat
    exact hBad ((squarePower_modEq x 2 96 (x - 1) hBits).trans
      (Nat.ModEq.pow_card_sub_one_eq_one hx hCoprime))

private theorem row_accepts {b c x a j d : ℕ}
    (hx : x.Prime) (hLo : L ≤ x) (hHi : x < H) (ha : 1 ≤ a) (haHi : a ≤ 95)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) (hRow : highCoreRow b c d j = true) :
    x ∈ nearExactTenSixthHighCoreCandidates b c := by
  let base := 11 ^ j * d
  let lo := (L / base).log2
  let hi := min 95 (H / base).log2
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hShape)
  have hBase : 0 < base := Nat.mul_pos (by positivity) hdPos
  have hPower : (2 : ℕ) ^ a * base = x + 1 := by
    simpa only [base, Nat.mul_assoc] using hShape.symm
  have hTooSmall : ¬ (2 : ℕ) ^ a ≤ L / base := by
    intro hBad
    have hMul := (Nat.le_div_iff_mul_le hBase).mp hBad
    rw [hPower] at hMul
    exact (not_le_of_gt (Nat.lt_succ_of_le hLo)) hMul
  have hLower : lo < a := by
    change (L / base).log2 < a
    by_cases hZero : L / base = 0
    · simp only [hZero, Nat.log2_zero]
      omega
    · exact lt_of_not_ge (fun h => hTooSmall ((Nat.le_log2 hZero).mp h))
  have hBound : (2 : ℕ) ^ a ≤ H / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hPower.le.trans (Nat.succ_le_of_lt hHi))
  have hCapPos : 0 < H / base := (by positivity : 0 < (2 : ℕ) ^ a).trans_le hBound
  have hUpper : a ≤ hi := le_min haHi ((Nat.le_log2 hCapPos.ne').mpr hBound)
  change (List.range (hi - lo)).all
    (fun i => cell b c (2 ^ (i + lo + 1) * base - 1)) = true at hRow
  have hAt := List.all_eq_true.mp hRow (a - lo - 1) (List.mem_range.mpr (by omega))
  have hIndex : a - lo - 1 + lo + 1 = a := by omega
  have hCell : cell b c x = true := by
    simpa only [hIndex, hPower, Nat.add_sub_cancel] using hAt
  exact cell_accepts hx hLo hHi hCell

private theorem checked_singletons : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    1 ∈ highMultiplierList b c ∧ ∀ d ∈ availableFactors b c, 2 * d ≤ H →
      d ∈ highMultiplierList b c := by
  decide +kernel

private theorem checked_pairs : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ u ∈ availableFactors b c, ∀ v ∈ availableFactors b c,
      2 * (u * v) ≤ H → u ≠ v → u * v ∈ highMultiplierList b c := by
  decide +kernel

private def smallFactors (b c : ℕ) : Finset ℕ :=
  (availableFactors b c).filter fun u => u ≤ H / (2 * (907039141 : ℕ) ^ 2)

private theorem factor_is_small {b c u v w : ℕ} (hu : u ∈ availableFactors b c)
    (hv : 907039141 ≤ v) (hw : 907039141 ≤ w) (hBound : 2 * (u * (v * w)) ≤ H) :
    u ∈ smallFactors b c := by
  have hLower : (907039141 : ℕ) ^ 2 ≤ v * w := by
    rw [pow_two]
    exact Nat.mul_le_mul hv hw
  refine Finset.mem_filter.mpr ⟨hu, (Nat.le_div_iff_mul_le (by decide +kernel)).mpr ?_⟩
  calc
    u * (2 * (907039141 : ℕ) ^ 2) = 2 * (u * (907039141 : ℕ) ^ 2) := by ring
    _ ≤ 2 * (u * (v * w)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left u hLower)
    _ ≤ H := hBound

private theorem checked_triples : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ u ∈ smallFactors b c, ∀ v ∈ smallFactors b c, ∀ w ∈ smallFactors b c,
      2 * (u * (v * w)) ≤ H → u ≠ v → u ≠ w → v ≠ w →
        u * (v * w) ∈ highMultiplierList b c := by
  decide +kernel

private theorem multiplier_mem {b c : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (hBound : 2 * (∏ d ∈ F, d) ≤ H) :
    (∏ d ∈ F, d) ∈ highMultiplierList b c := by
  have hCases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases hCases with hZero | hOne | hTwo | hThree
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact (checked_singletons b hb c hc).1
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton] at hBound ⊢
    exact (checked_singletons b hb c hc).2 u (hF (by simp)) hBound
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hTwo
    have hu := hF (show u ∈ ({u,v} : Finset ℕ) by simp)
    have hv := hF (show v ∈ ({u,v} : Finset ℕ) by simp)
    have huOut : u ∉ ({v} : Finset ℕ) := by simpa using huv
    rw [Finset.prod_insert huOut, Finset.prod_singleton] at hBound ⊢
    exact checked_pairs b hb c hc u hu v hv hBound huv
  · obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := Finset.card_eq_three.mp hThree
    have hu := hF (show u ∈ ({u,v,w} : Finset ℕ) by simp)
    have hv := hF (show v ∈ ({u,v,w} : Finset ℕ) by simp)
    have hw := hF (show w ∈ ({u,v,w} : Finset ℕ) by simp)
    have huOut : u ∉ ({v,w} : Finset ℕ) := by simp [huv,huw]
    have hvOut : v ∉ ({w} : Finset ℕ) := by simpa using hvw
    rw [Finset.prod_insert huOut, Finset.prod_insert hvOut, Finset.prod_singleton] at hBound ⊢
    have hFloor := (available_factors_data hb hc).2.2.2.2
    have hU := factor_is_small hu (hFloor v hv) (hFloor w hw) hBound
    have hVBound : 2 * (v * (u * w)) ≤ H := by
      calc
        _ = 2 * (u * (v * w)) := by ac_rfl
        _ ≤ H := hBound
    have hWBound : 2 * (w * (u * v)) ≤ H := by
      calc
        _ = 2 * (u * (v * w)) := by ac_rfl
        _ ≤ H := hBound
    have hV := factor_is_small hv (hFloor u hu) (hFloor w hw) hVBound
    have hW := factor_is_small hw (hFloor u hu) (hFloor v hv) hWBound
    exact checked_triples b hb c hc u hU v hV w hW hBound huv huw hvw

/-- The arithmetic checks cover every product admitted by a support of at most three factors. -/
theorem near_exact_ten_sixth_high_core_of_rows {b c x a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hRows : ∀ i : Fin (highMultiplierList b c).length, ∀ k : Fin 28,
      highCoreRow b c ((highMultiplierList b c).get i) k = true)
    (hx : x.Prime) (hLo : 22 * 10 ^ 26 ≤ x) (hHi : x < 41 * 10 ^ 27)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (haHi : a ≤ 95) (hj : j ≤ 27)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ nearExactTenSixthHighCoreCandidates b c := by
  let d := ∏ d ∈ F, d
  change x + 1 = 2 ^ a * 11 ^ j * d at hShape
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * d ≤ H := by
    calc
      2 * d ≤ 2 ^ a * d := Nat.mul_le_mul_right d hTwo
      _ ≤ 2 ^ a * 11 ^ j * d := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right _ (by positivity))
      _ ≤ H := hShape ▸ Nat.succ_le_of_lt hHi
  have hd : d ∈ highMultiplierList b c := multiplier_mem hb hc hF hCard hTwice
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
  have hRow := hRows i ⟨j, Nat.lt_succ_of_le hj⟩
  rw [hi] at hRow
  exact row_accepts hx hLo hHi ha haHi hShape hRow

end OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
