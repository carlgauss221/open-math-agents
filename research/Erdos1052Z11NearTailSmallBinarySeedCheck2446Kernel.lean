import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open private squarePower from Erdos1052PrimeIndexCertificates

def nearBinaryCap2446 : ℕ := 10 ^ 45 / 2

def nearTailFloor2446 : ℕ := 25364273089539473407

def nearTailOddPartCap2446 : ℕ := 29103830456733703613281250000000000

/-- Check a bounded geometric progression, including its starting value. -/
def checkNearTailPowers2446 (bound step : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, x =>
      if x ≤ bound then
        test x && checkNearTailPowers2446 bound step test fuel (step * x)
      else true

theorem check_near_tail_powers_sound2446 {bound step fuel i x : ℕ} {test : ℕ → Bool}
    (hStep : 1 ≤ step) (hChecked : checkNearTailPowers2446 bound step test fuel x = true)
    (hi : i < fuel) (hBound : step ^ i * x ≤ bound) : test (step ^ i * x) = true := by
  induction fuel generalizing i x with
  | zero => omega
  | succ fuel ih =>
      have hPow : 1 ≤ step ^ i := Nat.one_le_pow _ _ hStep
      have hStart : x ≤ bound := by
        simpa only [Nat.one_mul] using (Nat.mul_le_mul_right x hPow).trans hBound
      rw [checkNearTailPowers2446, if_pos hStart, Bool.and_eq_true] at hChecked
      cases i with
      | zero => simpa only [pow_zero, Nat.one_mul] using hChecked.1
      | succ i =>
          simp only [pow_succ, Nat.mul_assoc] at hBound ⊢
          exact ih hChecked.2 (by omega) hBound

/-- A small residue lookup for the admissible cofactors of a tail divisor. -/
inductive NearCofactorBuckets where
  | leaf (rows : List (ℕ × List ℕ))
  | branch (pivot : ℕ) (left right : NearCofactorBuckets)

def NearCofactorBuckets.lookup : NearCofactorBuckets → ℕ → List ℕ
  | .leaf rows, key => ((rows.find? fun row => row.1 == key).map Prod.snd).getD []
  | .branch pivot left right, key =>
      if key < pivot then left.lookup key else right.lookup key

def nearCofactorIndex2446 (t u : ℕ) : ℕ := squarePower t (u % t) 12 (t - 2)

def checkNearCofactorIndex2446 (t : ℕ) (buckets : NearCofactorBuckets) (u : ℕ) : Bool :=
  let key := nearCofactorIndex2446 t u
  decide (key < t ∧ (u * key) % t = 1) && (buckets.lookup key).contains u

/-- A certified index puts every relevant cofactor in the bucket of the tail divisor. -/
theorem near_cofactor_mem_lookup2446 {t d u : ℕ} {buckets : NearCofactorBuckets}
    (hIndex : checkNearCofactorIndex2446 t buckets u = true)
    (hOrder : (d * u) % t = 1) : u ∈ buckets.lookup (d % t) := by
  let key := nearCofactorIndex2446 t u
  change (decide (key < t ∧ (u * key) % t = 1) && (buckets.lookup key).contains u) =
    true at hIndex
  rw [Bool.and_eq_true] at hIndex
  obtain ⟨hInverse, hMember⟩ := hIndex
  obtain ⟨hSmall, hUnit⟩ := of_decide_eq_true hInverse
  have hLeft : (d * (u * key)) % t = d % t := by
    rw [Nat.mul_mod, hUnit, Nat.mul_one, Nat.mod_mod]
  have hRight : ((d * u) * key) % t = key := by
    rw [Nat.mul_mod]
    simp only [hOrder, Nat.mod_eq_of_lt hSmall, Nat.one_mul]
  rw [Nat.mul_assoc] at hRight
  rw [hLeft.symm.trans hRight]
  exact List.contains_iff_mem.mp hMember

def checkNearTailDivisor2446 (t : ℕ) (buckets : NearCofactorBuckets) (d : ℕ) : Bool :=
  (buckets.lookup (d % t)).all fun u =>
    if d * u ≤ nearBinaryCap2446 then
      decide ((1 + (2 : ℕ) ^ (2 * t)) % (2 * d * u - 1) ≠ 0)
    else true

def checkNearTailBothDivisors2446 (first second : NearCofactorBuckets) (d : ℕ) : Bool :=
  if nearTailFloor2446 ≤ d ∧ d % 3 = 1 then
    checkNearTailDivisor2446 2657 first d && checkNearTailDivisor2446 2659 second d
  else true

def checkNearTailBase2446 (first second : NearCofactorBuckets) (A : ℕ) : Bool :=
  if A ≤ nearTailOddPartCap2446 then
    checkNearTailPowers2446 (nearBinaryCap2446 + 1) 2
      (checkNearTailPowers2446 (nearBinaryCap2446 + 1) 11
        (fun q => checkNearTailBothDivisors2446 first second (q - 1)) 34) 115 (2 ^ 34 * A)
  else true

/-- Join separately checked slices of a base list. -/
theorem check_near_tail_segments_join2446 {xs : List ℕ} {offset len : ℕ} {test : ℕ → Bool}
    (hHead : (((xs.drop offset).take len).all test) = true)
    (hTail : ((xs.drop (offset + len)).all test) = true) :
    ((xs.drop offset).all test) = true := by
  rw [← List.take_append_drop len (xs.drop offset), List.all_append,
    List.drop_drop, hHead, hTail]
  rfl

/-- A checked block excludes the binary seed at every covered tail successor. -/
theorem near_tail_small_binary_seed_not_dvd_of_checked_block2446
    {bases : List ℕ} {first second : NearCofactorBuckets} {t a k A d u : ℕ}
    (hChecked : (bases.all (checkNearTailBase2446 first second)) = true)
    (hHalf : t = 2657 ∨ t = 2659)
    (h34 : 34 ≤ a) (h148 : a ≤ 148) (hk : k ≤ 33) (hA : A ∈ bases)
    (hPart : 11 ^ k * A ≤ nearTailOddPartCap2446)
    (hD : d = 2 ^ a * (11 ^ k * A) - 1) (hFloor : nearTailFloor2446 ≤ d)
    (hMod : d % 3 = 1)
    (hIndex : checkNearCofactorIndex2446 t (if t = 2657 then first else second) u = true)
    (hBound : d * u ≤ nearBinaryCap2446) (hOrder : (d * u) % t = 1) :
    ¬ (2 * d * u - 1) ∣ (1 + 2 ^ (2 * t)) := by
  have hUpos : 1 ≤ u := by
    by_contra! h
    have hZero : u = 0 := by omega
    simp only [hZero, Nat.mul_zero, Nat.zero_mod, Nat.zero_ne_one] at hOrder
  have hdBound : d ≤ nearBinaryCap2446 := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left d hUpos).trans hBound
  have hEleven : 1 ≤ (11 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  have hACap : A ≤ nearTailOddPartCap2446 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans hPart
  have hBlock := List.all_eq_true.mp hChecked A hA
  rw [checkNearTailBase2446, if_pos hACap] at hBlock
  let q := 2 ^ (a - 34) * (2 ^ 34 * A)
  have hq : q = 2 ^ a * A := by
    dsimp only [q]
    rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel h34]
  have hFull : 11 ^ k * q = 2 ^ a * (11 ^ k * A) := by
    rw [hq]
    ac_rfl
  have hFullBound : 11 ^ k * q ≤ nearBinaryCap2446 + 1 := by
    rw [hFull]
    omega
  have hqBound : q ≤ nearBinaryCap2446 + 1 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right q hEleven).trans hFullBound
  have hTwo := check_near_tail_powers_sound2446 (by decide) hBlock
    (show a - 34 < 115 by omega) hqBound
  have hBoth := check_near_tail_powers_sound2446 (by decide) hTwo
    (show k < 34 by omega) hFullBound
  change checkNearTailBothDivisors2446 first second (11 ^ k * q - 1) = true at hBoth
  rw [hFull, ← hD, checkNearTailBothDivisors2446, if_pos ⟨hFloor, hMod⟩,
    Bool.and_eq_true] at hBoth
  have hSpecific : checkNearTailDivisor2446 t (if t = 2657 then first else second) d =
      true := by
    rcases hHalf with rfl | rfl
    · change checkNearTailDivisor2446 2657 first d = true
      exact hBoth.1
    · change checkNearTailDivisor2446 2659 second d = true
      exact hBoth.2
  have hMem := near_cofactor_mem_lookup2446 hIndex hOrder
  have hRow := List.all_eq_true.mp hSpecific u hMem
  rw [if_pos hBound] at hRow
  have hNonzero := of_decide_eq_true hRow
  exact fun hDiv => hNonzero (Nat.mod_eq_zero_of_dvd hDiv)

#print axioms near_tail_small_binary_seed_not_dvd_of_checked_block2446

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
