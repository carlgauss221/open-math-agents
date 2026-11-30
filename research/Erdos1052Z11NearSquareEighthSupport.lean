import Erdos1052Z11NearSquareLateTraversal
import Erdos1052Z11NearExactTwelveEighthSuccessorShapes
import Erdos1052Z11NearExactTwelveSeedPrimesSupport
import Erdos1052Z11SeedGcdCancellation
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSquareEighthSupport

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearExactTwelveEighthSuccessorShapes (near_exact_twelve_eighth_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport (EighthSuccessorSupport)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (seventhUsedFactors)
open OMA.Erdos1052Z11NearSquareLateTraversal (squareEighthChoices)
open OMA.Erdos1052Z11SeedGcdCancellation (div_gcd_dvd_of_dvd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117

open scoped BigOperators

/-- All core factors and bounded powers that can occur in the eighth successor. -/
def squareEighthCoreMultiple (b c : ℕ) : ℕ :=
  2 ^ 103 * 11 ^ 29 * ∏ d ∈ availableFactors b c, d

/-- The remaining part of an eighth successor after removing the core contribution. -/
def squareEighthOwner (coreMultiple w : ℕ) : ℕ :=
  (w + 1) / Nat.gcd (w + 1) coreMultiple

def squareEighthUsedProduct (b c : ℕ) (earlier : Finset ℕ) : ℕ :=
  ∏ d ∈ seventhUsedFactors b c earlier, d

/-- The non-core factor must come from the prefix, and no used prime may recur. -/
def squareEighthCompatible (coreMultiple : ℕ) (earlier : Finset ℕ) (usedProduct w : ℕ) : Bool :=
  let d := squareEighthOwner coreMultiple w
  decide (d = 1 ∨ d ∈ earlier) && decide ((w + 1).Coprime usedProduct)

private theorem core_part_dvd {b c a j : ℕ} {F : Finset ℕ}
    (ha : a ≤ 103) (hj : j ≤ 29) (hF : F ⊆ availableFactors b c) :
    2 ^ a * 11 ^ j * (∏ d ∈ F, d) ∣ squareEighthCoreMultiple b c :=
  mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 11 hj))
    (Finset.prod_dvd_prod_of_subset F _ id hF)

theorem square_eighth_owner_of_shape {b c w : ℕ} {earlier : Finset ℕ}
    (hPrime : ∀ d ∈ earlier, d.Prime) (hShape : EighthSuccessorSupport b c w earlier) :
    squareEighthOwner (squareEighthCoreMultiple b c) w = 1 ∨
      squareEighthOwner (squareEighthCoreMultiple b c) w ∈ earlier := by
  have hOwner {d : ℕ} (hd : w + 1 ∣ squareEighthCoreMultiple b c * d) :
      squareEighthOwner (squareEighthCoreMultiple b c) w ∣ d :=
    div_gcd_dvd_of_dvd_mul (Nat.succ_pos w) hd
  have hPrior {d : ℕ} (hd : d ∈ earlier) (hdvd : w + 1 ∣ squareEighthCoreMultiple b c * d) :
      squareEighthOwner (squareEighthCoreMultiple b c) w = 1 ∨
        squareEighthOwner (squareEighthCoreMultiple b c) w ∈ earlier := by
    rcases (Nat.dvd_prime (hPrime d hd)).mp (hOwner hdvd) with hOne | hEq
    · exact Or.inl hOne
    · exact Or.inr (hEq.symm ▸ hd)
  rcases hShape with ⟨a,j,F,_,ha,hj,hF,_,hEq⟩ |
    ⟨a,j,d,_,ha,hj,hd,hEq⟩ | ⟨a,j,d,f,_,ha,hj,hd,hf,_,hEq⟩
  · apply Or.inl (Nat.dvd_one.mp (hOwner (d := 1) ?_))
    rw [hEq, mul_one]
    exact core_part_dvd ha hj hF
  · have hPart : 2 ^ a * 11 ^ j ∣ squareEighthCoreMultiple b c := by
      simpa using
        (core_part_dvd (b := b) (c := c) (F := ∅) (a := a) (j := j)
          (ha.trans (by decide)) (hj.trans (by decide)) (Finset.empty_subset _))
    apply hPrior hd
    rw [hEq]
    exact mul_dvd_mul_right hPart d
  · have hPart : 2 ^ a * 11 ^ j * f ∣ squareEighthCoreMultiple b c := by
      simpa using
        (core_part_dvd (b := b) (c := c) (F := {f}) (a := a) (j := j)
          (ha.trans (by decide)) (hj.trans (by decide)) (Finset.singleton_subset_iff.mpr hf))
    apply hPrior hd
    rw [hEq, mul_right_comm]
    exact mul_dvd_mul_right hPart d

/-- The actual balance implies the predecessor and factor-reuse filter. -/
theorem square_eighth_compatible {m e b c w : ℕ} {P earlier : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hNo11 : 11 ∉ P) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCP : insert c (coreWith2179742219647188991 b) ⊆ P) (hEarlier : earlier ⊆ P)
    (hwP : w ∈ P) (hwOut : w ∉ earlier) (hShape : EighthSuccessorSupport b c w earlier) :
    squareEighthCompatible (squareEighthCoreMultiple b c) earlier
      (squareEighthUsedProduct b c earlier) w = true := by
  have hOwner := square_eighth_owner_of_shape (fun d hd => (hP d (hEarlier hd)).1) hShape
  have hAvailable := (available_factors_data hb hc).2.1.trans hCP
  have hNoReuse : (w + 1).Coprime (squareEighthUsedProduct b c earlier) := by
    unfold squareEighthUsedProduct
    apply Nat.Coprime.prod_right
    intro d hd
    obtain ⟨hSet, x, hx, hxDvd⟩ := Finset.mem_filter.mp hd
    have hdP := (Finset.union_subset hAvailable hEarlier) hSet
    obtain ⟨hdPrime, hdTwo⟩ := hP d hdP
    have hdEleven : d ≠ 11 := fun h => hNo11 (h ▸ hdP)
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hdPrime).mpr
    intro hwDvd
    have hEq := (facts hP (supported_eleven (e := e)) E).2.2.1
      d hdPrime hdTwo (by simpa using hdEleven) w hwP x (hEarlier hx) hwDvd hxDvd
    exact hwOut (hEq.symm ▸ hx)
  simp only [squareEighthCompatible, decide_eq_true hOwner, decide_eq_true hNoReuse, Bool.true_and]

theorem square_eighth_compatible_of_minimum {m e b c w : ℕ} {P earlier : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hNo11 : 11 ∉ P) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCP : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hEarlier : earlier ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hFloor : ∀ d ∈ earlier, 41000000000000000000 ≤ d)
    (hw : w ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ earlier))
    (hwMin : ∀ x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ earlier), w ≤ x)
    (hwHi : w < 201 * 10 ^ 29) :
    squareEighthCompatible (squareEighthCoreMultiple b c) earlier
      (squareEighthUsedProduct b c earlier) w = true := by
  have hShape : EighthSuccessorSupport b c w earlier :=
    near_exact_twelve_eighth_successor_shape hP E hm4 he4 hb hc hCP hEarlier hFloor hw hwMin hwHi
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  exact square_eighth_compatible hP E hNo11 hb hc hCP
    (fun _ hd => (Finset.mem_sdiff.mp (hEarlier hd)).1) hwP
    (fun hd => hwOut (Finset.mem_union_right _ hd)) hShape

def squareFilteredEighthChoices (b c v : ℕ) (earlier : Finset ℕ) (R7 : ℕ × ℕ) : List ℕ :=
  let M := squareEighthCoreMultiple b c
  let used := squareEighthUsedProduct b c earlier
  (squareEighthChoices b c v R7).filter (squareEighthCompatible M earlier used)

theorem square_filtered_eighth_mem {b c v w : ℕ} {earlier : Finset ℕ} {R7 : ℕ × ℕ}
    (hw : w ∈ squareEighthChoices b c v R7)
    (hCheck : squareEighthCompatible (squareEighthCoreMultiple b c) earlier
      (squareEighthUsedProduct b c earlier) w = true) :
    w ∈ squareFilteredEighthChoices b c v earlier R7 :=
  List.mem_filter.mpr ⟨hw, hCheck⟩

end OMA.Erdos1052Z11NearSquareEighthSupport
