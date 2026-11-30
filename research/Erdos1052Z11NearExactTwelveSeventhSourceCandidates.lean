import Erdos1052Z11NearExactTwelveSixthSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates

open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawGcdSourceWindow)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open private gcdWindowCandidate mem_raw_gcd_source_window from Erdos1052Z11NearExactTenSeedRawSourceWindow
open private free freeList from Erdos1052Z11Core45FarSieveData
open private smallPrimeProduct from Erdos1052Z11NearFifthSourceCandidates
open private squarePower from Erdos1052PrimeIndexCertificates
open private fermat_check_of_prime prime_coprime_small_prime_product from Erdos1052Z11NearExactTenSixthSourceCandidates

set_option exponentiation.threshold 512

def seventhSourceFloor : ℕ := 41000000000000000000

def seventhSourceCap : ℕ := 851 * 10 ^ 27

private def passesSeventhSourceSieve (x : ℕ) : Prop :=
  x.gcd smallPrimeProduct = 1 ∧
    squarePower x 2 100 (x - 1) % x = 1 % x ∧
    squarePower x 3 100 (x - 1) % x = 1 % x

private instance (x : ℕ) : Decidable (passesSeventhSourceSieve x) := by
  unfold passesSeventhSourceSieve
  infer_instance

private theorem passes_seventh_source_sieve_of_prime {x : ℕ} (hxPrime : x.Prime)
    (hxLo : seventhSourceFloor < x) (hxHi : x < seventhSourceCap) :
    passesSeventhSourceSieve x := by
  have hBits : x - 1 < 2 ^ 100 := (Nat.sub_le x 1).trans_lt (hxHi.trans (by decide +kernel))
  exact ⟨prime_coprime_small_prime_product hxPrime hxLo,
    fermat_check_of_prime hxPrime (by decide) (by unfold seventhSourceFloor at hxLo; omega) hBits,
    fermat_check_of_prime hxPrime (by decide) (by unfold seventhSourceFloor at hxLo; omega) hBits⟩

private def mixedSourceFactors (b c : ℕ) : List ℕ :=
  (c :: freeList b).filter fun f => decide (f ≠ excludedFactor c ∧ f ≤ 3429742051)

private theorem mem_mixed_source_factors {b c f : ℕ} :
    f ∈ mixedSourceFactors b c ↔ f ∈ availableFactors b c ∧ f ≤ 3429742051 := by
  simp only [mixedSourceFactors, availableFactors, free, List.mem_filter, List.mem_cons,
    Finset.mem_erase, Finset.mem_insert, List.mem_toFinset, decide_eq_true_eq]
  tauto

/-- Enumerate both source shapes in (lo, hi] and apply the small-prime test. -/
def nearExactTwelveSeventhRawSourceWindow (b c d lo hi : ℕ) : List ℕ :=
  rawGcdSourceWindow 34 10 seventhSourceCap d lo hi ++
    (mixedSourceFactors b c).flatMap fun f => rawGcdSourceWindow 4 2 seventhSourceCap (d * f) lo hi

/-- Add the two Fermat tests to the bounded enumeration. -/
def nearExactTwelveSeventhSourceWindow (b c d lo hi : ℕ) : List ℕ :=
  (nearExactTwelveSeventhRawSourceWindow b c d lo hi).filter fun x => decide (passesSeventhSourceSieve x)

/-- The seventh source catalog for an earlier exterior prime. -/
def nearExactTwelveSeventhSourceCandidates (b c d : ℕ) : Finset ℕ :=
  (nearExactTwelveSeventhSourceWindow b c d seventhSourceFloor (seventhSourceCap - 1)).toFinset

private theorem mem_raw_window_of_shape {aMax jCount d x a j lo hi : ℕ}
    (hxLo : seventhSourceFloor < x) (hxHi : x < seventhSourceCap)
    (ha : 1 ≤ a) (hA : a ≤ aMax) (hJ : j < jCount)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) (hSieve : passesSeventhSourceSieve x)
    (hLo : lo < x) (hHi : x ≤ hi) :
    x ∈ rawGcdSourceWindow aMax jCount seventhSourceCap d lo hi := by
  have hForm : 2 ^ (a - 1 + 1) * 11 ^ j * d - 1 = x := by
    rw [Nat.sub_add_cancel ha, ← hShape, Nat.add_sub_cancel]
  have hAt : gcdWindowCandidate seventhSourceCap d (a - 1 + 1) j = some x := by
    unfold gcdWindowCandidate
    dsimp only
    rw [hForm]
    exact if_pos ⟨hxLo, hxHi, hSieve.1⟩
  exact mem_raw_gcd_source_window (List.mem_range.mpr (by omega))
    (List.mem_range.mpr hJ) hAt hForm hLo hHi

/-- Every prime with an admissible single-source successor appears in its catalog. -/
theorem near_exact_twelve_seventh_source_cases {b c d x a j : ℕ} (hxPrime : x.Prime)
    (hxLo : seventhSourceFloor < x) (hxHi : x < seventhSourceCap)
    (ha : 1 ≤ a) (hA : a ≤ 34) (hJ : j ≤ 9)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) :
    x ∈ nearExactTwelveSeventhSourceCandidates b c d := by
  have hSieve := passes_seventh_source_sieve_of_prime hxPrime hxLo hxHi
  have hRaw := mem_raw_window_of_shape hxLo hxHi ha hA (Nat.lt_succ_of_le hJ) hShape hSieve
    hxLo (show x ≤ seventhSourceCap - 1 by omega)
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_append_left _ hRaw, decide_eq_true hSieve⟩)

/-- Every prime with an admissible mixed-source successor appears in its catalog. -/
theorem near_exact_twelve_seventh_mixed_source_cases {b c d f x a j : ℕ} (hxPrime : x.Prime)
    (hxLo : seventhSourceFloor < x) (hxHi : x < seventhSourceCap)
    (ha : 1 ≤ a) (hA : a ≤ 4) (hJ : j ≤ 1)
    (hf : f ∈ availableFactors b c) (hfSize : f ≤ 3429742051)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d * f) :
    x ∈ nearExactTwelveSeventhSourceCandidates b c d := by
  have hSieve := passes_seventh_source_sieve_of_prime hxPrime hxLo hxHi
  have hGrouped : x + 1 = 2 ^ a * 11 ^ j * (d * f) := by simpa only [Nat.mul_assoc] using hShape
  have hRaw := mem_raw_window_of_shape hxLo hxHi ha hA (Nat.lt_succ_of_le hJ) hGrouped hSieve
    hxLo (show x ≤ seventhSourceCap - 1 by omega)
  have hMixed : x ∈ (mixedSourceFactors b c).flatMap fun f =>
      rawGcdSourceWindow 4 2 seventhSourceCap (d * f) seventhSourceFloor (seventhSourceCap - 1) :=
    List.mem_flatMap.mpr ⟨f, mem_mixed_source_factors.mpr ⟨hf, hfSize⟩, hRaw⟩
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_append_right _ hMixed, decide_eq_true hSieve⟩)

private theorem move_raw_source_window {aMax jCount cap d x lo hi lo' hi' : ℕ}
    (hx : x ∈ rawGcdSourceWindow aMax jCount cap d lo hi)
    (hlo : lo' < x) (hhi : x ≤ hi') :
    x ∈ rawGcdSourceWindow aMax jCount cap d lo' hi' := by
  unfold rawGcdSourceWindow at hx
  obtain ⟨j, hJ, hRow⟩ := List.mem_flatMap.mp hx
  let base := 11 ^ j * d
  let low := ((lo + 1) / base).log2
  let high := min aMax ((hi + 1) / base).log2
  change x ∈ (List.range (high - low)).filterMap (fun i => gcdWindowCandidate cap d (i + low + 1) j) at hRow
  obtain ⟨i, hiRange, hAt⟩ := List.mem_filterMap.mp hRow
  have hiLt := List.mem_range.mp hiRange
  have hHigh : high ≤ aMax := min_le_left _ _
  have hiExtended : i + low ∈ List.range aMax := List.mem_range.mpr (by omega)
  have hForm : 2 ^ (i + low + 1) * 11 ^ j * d - 1 = x := by
    have hValue := hAt
    simp only [gcdWindowCandidate] at hValue
    split at hValue
    · exact Option.some.inj hValue
    · contradiction
  exact mem_raw_gcd_source_window hiExtended hJ hAt hForm hlo hhi

/-- Test a narrower source window using just the small-prime check. -/
theorem seventh_source_mem_raw_window {b c d x lo hi : ℕ}
    (hx : x ∈ nearExactTwelveSeventhSourceCandidates b c d) (hlo : lo < x) (hhi : x ≤ hi) :
    x ∈ nearExactTwelveSeventhRawSourceWindow b c d lo hi := by
  have hxList : x ∈ nearExactTwelveSeventhSourceWindow b c d seventhSourceFloor (seventhSourceCap - 1) :=
    List.mem_toFinset.mp hx
  have hRaw := (List.mem_filter.mp hxList).1
  unfold nearExactTwelveSeventhRawSourceWindow at hRaw ⊢
  rcases List.mem_append.mp hRaw with hSingle | hMixed
  · exact List.mem_append_left _ (move_raw_source_window hSingle hlo hhi)
  · obtain ⟨f, hf, hFactor⟩ := List.mem_flatMap.mp hMixed
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, move_raw_source_window hFactor hlo hhi⟩)

/-- A catalog entry in an interval survives the windowed enumeration and Fermat tests. -/
theorem seventh_source_mem_window {b c d x lo hi : ℕ}
    (hx : x ∈ nearExactTwelveSeventhSourceCandidates b c d) (hlo : lo < x) (hhi : x ≤ hi) :
    x ∈ nearExactTwelveSeventhSourceWindow b c d lo hi := by
  have hxList : x ∈ nearExactTwelveSeventhSourceWindow b c d seventhSourceFloor (seventhSourceCap - 1) :=
    List.mem_toFinset.mp hx
  exact List.mem_filter.mpr ⟨seventh_source_mem_raw_window hx hlo hhi, (List.mem_filter.mp hxList).2⟩

end OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates
