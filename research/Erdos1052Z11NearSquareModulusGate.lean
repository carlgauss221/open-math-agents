import Erdos1052Z11NearSquareEighthSupport

namespace OMA.Erdos1052Z11NearSquareModulusGate

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearExactTwelveEighthSuccessorShapes (near_exact_twelve_eighth_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveSeventhSuccessorShapes (near_exact_twelve_seventh_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport (EighthSuccessorSupport)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117

open scoped BigOperators

def squareEighthCoreOddProduct (b c : ℕ) : ℕ :=
  ∏ d ∈ availableFactors b c, d

/-- Remove from the odd factor pool every prime used by a preceding successor. -/
def squareEighthModulusFromProducts (coreMass earlierMass earlierSuccessors : ℕ) : ℕ :=
  let pool := coreMass * earlierMass
  2 ^ 103 * 11 ^ 29 * (pool / pool.gcd earlierSuccessors)

def squareEighthModulus (b c : ℕ) (earlier : Finset ℕ) : ℕ :=
  squareEighthModulusFromProducts (squareEighthCoreOddProduct b c)
    (∏ d ∈ earlier, d) (∏ d ∈ earlier, (d + 1))

/-- Test the successor with one remainder after the prefix data are prepared. -/
def squareEighthModuloCheck (modulus w : ℕ) : Bool :=
  decide (modulus % (w + 1) = 0)

theorem square_eighth_modulus_list_eq {b c : ℕ} {earlier : List ℕ} (h : earlier.Nodup) :
    squareEighthModulusFromProducts (squareEighthCoreOddProduct b c) earlier.prod
      ((earlier.map (· + 1)).prod) = squareEighthModulus b c earlier.toFinset := by
  rw [squareEighthModulus, List.prod_toFinset (fun d : ℕ => d) h,
    List.prod_toFinset (· + 1) h, List.map_id']

theorem square_eighth_dvd_modulus {m e b c w : ℕ} {P earlier : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hNo11 : 11 ∉ P) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCP : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hEarlier : earlier ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hwP : w ∈ P) (hwOut : w ∉ earlier) (hShape : EighthSuccessorSupport b c w earlier) :
    w + 1 ∣ squareEighthModulus b c earlier := by
  let available := availableFactors b c
  let pool := squareEighthCoreOddProduct b c * ∏ d ∈ earlier, d
  let assigned := ∏ d ∈ earlier, (d + 1)
  let unused := pool / pool.gcd assigned
  have hCore : available ⊆ insert c (coreWith2179742219647188991 b) :=
    (available_factors_data hb hc).2.1
  have hPriorP : earlier ⊆ P := fun _ hd => (Finset.mem_sdiff.mp (hEarlier hd)).1
  have hPoolP : available ∪ earlier ⊆ P := Finset.union_subset (hCore.trans hCP) hPriorP
  have hDisjoint : Disjoint available earlier := Finset.disjoint_left.mpr fun _ hAvail hPrior =>
    (Finset.mem_sdiff.mp (hEarlier hPrior)).2 (hCore hAvail)
  have hDvdUnused {F : Finset ℕ} (hF : F ⊆ available ∪ earlier)
      (hSucc : ∀ d ∈ F, d ∣ w + 1) : (∏ d ∈ F, d) ∣ unused := by
    have hKPool : (∏ d ∈ F, d) ∣ pool := by
      have hDvd := Finset.prod_dvd_prod_of_subset F _ id hF
      rw [Finset.prod_union hDisjoint] at hDvd
      exact hDvd
    have hKAssigned : (∏ d ∈ F, d).Coprime assigned := by
      apply Nat.Coprime.prod_left
      intro d hd
      apply Nat.Coprime.prod_right
      intro x hx
      have hdP := hPoolP (hF hd)
      obtain ⟨hdPrime, hdTwo⟩ := hP d hdP
      have hdEleven : d ≠ 11 := fun h => hNo11 (h ▸ hdP)
      apply (Nat.Prime.coprime_iff_not_dvd hdPrime).mpr
      intro hxDvd
      have hEq := (facts hP (supported_eleven (e := e)) E).2.2.1
        d hdPrime hdTwo (by simpa using hdEleven) w hwP x (hPriorP hx) (hSucc d hd) hxDvd
      exact hwOut (hEq.symm ▸ hx)
    have hKGcd := hKAssigned.coprime_dvd_right (Nat.gcd_dvd_right pool assigned)
    apply hKGcd.dvd_of_dvd_mul_left
    simpa only [unused, Nat.mul_div_cancel' (Nat.gcd_dvd_left pool assigned)] using hKPool
  have hShapeDvd {a j : ℕ} {F : Finset ℕ} (ha : a ≤ 103) (hj : j ≤ 29)
      (hF : F ⊆ available ∪ earlier) (hEq : w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
      w + 1 ∣ squareEighthModulus b c earlier := by
    have hK : (∏ d ∈ F, d) ∣ w + 1 := by rw [hEq]; exact dvd_mul_left _ _
    have hKUnused := hDvdUnused hF fun d hd => (Finset.dvd_prod_of_mem id hd).trans hK
    rw [hEq]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 11 hj)) hKUnused
  rcases hShape with ⟨a,j,F,_,ha,hj,hF,_,hEq⟩ |
    ⟨a,j,d,_,ha,hj,hd,hEq⟩ | ⟨a,j,d,f,_,ha,hj,hd,hf,_,hEq⟩
  · exact hShapeDvd ha hj (hF.trans Finset.subset_union_left) hEq
  · apply hShapeDvd (ha.trans (by decide)) (hj.trans (by decide))
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_right available hd)) (F := {d})
    simpa only [Finset.prod_singleton] using hEq
  · have hDF : d ≠ f := fun h => (Finset.disjoint_left.mp hDisjoint) hf (h ▸ hd)
    have hPair : ({d,f} : Finset ℕ) ⊆ available ∪ earlier := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_right _ hd
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_union_left _ hf
    apply hShapeDvd (ha.trans (by decide)) (hj.trans (by decide)) hPair
    have hOut : d ∉ ({f} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hDF
    simpa only [Finset.prod_insert hOut, Finset.prod_singleton, Nat.mul_assoc] using hEq

theorem square_eighth_modulo_of_minimum {m e b c w : ℕ} {P earlier : Finset ℕ}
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
    squareEighthModuloCheck (squareEighthModulus b c earlier) w = true := by
  have hShape : EighthSuccessorSupport b c w earlier :=
    near_exact_twelve_eighth_successor_shape hP E hm4 he4 hb hc hCP hEarlier hFloor hw hwMin hwHi
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  have hDvd := square_eighth_dvd_modulus hP E hNo11 hb hc hCP hEarlier hwP
    (fun hd => hwOut (Finset.mem_union_right _ hd)) hShape
  exact decide_eq_true (Nat.dvd_iff_mod_eq_zero.mp hDvd)

/-- The stricter seventh-successor shapes also satisfy the modulus test. -/
theorem square_seventh_modulo_of_minimum {m e b c v : ℕ} {P earlier : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hNo11 : 11 ∉ P) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCP : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hEarlier : earlier ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hFloor : ∀ d ∈ earlier, 41000000000000000000 ≤ d)
    (hv : v ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ earlier))
    (hvMin : ∀ x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ earlier), v ≤ x)
    (hvHi : v < 851 * 10 ^ 27) :
    squareEighthModuloCheck (squareEighthModulus b c earlier) v = true := by
  have hShape : EighthSuccessorSupport b c v earlier := by
    rcases near_exact_twelve_seventh_successor_shape hP E hm4 he4 hb hc hCP hEarlier hFloor hv hvMin hvHi with
      ⟨a,j,F,hPos,ha,hj,hF,hCard,hEq⟩ | ⟨a,j,d,hPos,ha,hj,hd,hEq⟩ |
      ⟨a,j,d,f,hPos,ha,hj,hd,hf,hfHi,hEq⟩
    · exact Or.inl ⟨a,j,F,hPos,ha.trans (by decide),hj.trans (by decide),hF,hCard,hEq⟩
    · exact Or.inr (Or.inl ⟨a,j,d,hPos,ha.trans (by decide),hj.trans (by decide),hd,hEq⟩)
    · exact Or.inr (Or.inr ⟨a,j,d,f,hPos,ha.trans (by decide),hj.trans (by decide),hd,hf,
        hfHi.trans (by decide),hEq⟩)
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  have hDvd := square_eighth_dvd_modulus hP E hNo11 hb hc hCP hEarlier hvP
    (fun hd => hvOut (Finset.mem_union_right _ hd)) hShape
  exact decide_eq_true (Nat.dvd_iff_mod_eq_zero.mp hDvd)

end OMA.Erdos1052Z11NearSquareModulusGate
