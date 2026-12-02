import Erdos1052Z11NineTwoElevenChainData
import Erdos1052Z11NineTwoElevenChainPrefix
import Erdos1052Z11NineTwoElevenChainSmallLeaf
import Erdos1052Z11NineElevenSideLargeFactors

namespace OMA.Erdos1052Z11NineTwoElevenChainClose

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoElevenChainData (core45_nine_two_eleven_chain_data)
open OMA.Erdos1052Z11NineTwoElevenChainPrefix (two_eleven_chain_prefix)
open OMA.Erdos1052Z11NineTwoElevenChainSmallLeaf (nine_two_eleven_chain_small_leaf_impossible)
open OMA.Erdos1052Z11NineElevenSideLargeFactors (nine_eleven_side_large_factors_impossible)
open OMA.Erdos1052Z11NineTerminalBinaryShort (core45_nine_four_two_three_short_topology)
open OMA.Erdos1052Z11NineBinaryExponentCases (core45_nine_binary_exponent_cases_at_twenty)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 21000000

/-- With two large eleven factors, the first cannot supply a two-step
chain while the second has no large children. -/
theorem core45_nine_two_eleven_chain_impossible {n b x y z r s t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → x ∈ B → E = {y,z} → y ≠ z →
    N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = r then {t} else ∅)) → False := by
  intro P T G m e B E N C hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hEdges
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  obtain ⟨hWLo, hWHi, hJLe, heHi, hrPos, htPos, hRaw, A, D, F, H, hA, hD, hF, hH,
      hCap, hy, hz, hR, hT⟩ := core45_nine_two_eleven_chain_data h hS hm4 he4 hb hCore
        hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hEdges
  change 2743 ≤ w r + w t at hWLo
  change w r + w t ≤ 4933 at hWHi
  change j y + j z + j r + j t ≤ e at hJLe
  change e ≤ 379078 at heHi
  change e % 4 = 2 at he4
  change 122 * (y * z) = 1 + 11 ^ e at hRaw
  change y + 1 = 2 * 11 ^ j y * A * r at hy
  change z + 1 = 2 * 11 ^ j z * D at hz
  change r + 1 = 2 ^ w r * 11 ^ j r * F * t at hR
  change t + 1 = 2 ^ w t * 11 ^ j t * H at hT
  obtain ⟨hk, _, hEll, hDvd, hSmall⟩ := two_eleven_chain_prefix hA hD hF hH hrPos hCap
    heHi he4 hJLe rfl hWLo hRaw hy hz hR hT
  by_cases htCut : t + 1 ≤ (2 : ℕ) ^ 260
  · obtain ⟨hAlpha, hkSmall⟩ := hSmall htCut
    have hAF : A * F ≤ (2 : ℕ) ^ 203 := calc
      _ ≤ (A * F) * (D * H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hH)
      _ = A * D * F * H := by ac_rfl
      _ ≤ _ := hCap
    exact nine_two_eleven_chain_small_leaf_impossible hAlpha (by omega) hkSmall hEll hA hF
      htPos hAF htCut hR hDvd
  have htBig : (2 : ℕ) ^ 260 ≤ t := by omega
  have hrBig : (2 : ℕ) ^ 260 ≤ r + 1 := calc
    _ ≤ t := htBig
    _ ≤ r + 1 := by
      rw [hR]
      exact Nat.le_mul_of_pos_left _ (by positivity)
  have hyBig : (2 : ℕ) ^ 260 ≤ y + 1 := calc
    _ ≤ r + 1 := hrBig
    _ ≤ 2 * r := by omega
    _ = (2 * 1) * r := by simp
    _ ≤ (2 * (11 ^ j y * A)) * r := Nat.mul_le_mul_right r
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (by positivity)))
    _ = y + 1 := by rw [hy]; ac_rfl
  have hzBig : (2 : ℕ) ^ 260 ≤ z + 1 := calc
    _ ≤ 2 * 11 ^ (75 : ℕ) := by decide +kernel
    _ ≤ 2 * 11 ^ j z := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hk)
    _ ≤ z + 1 := by rw [hz]; exact Nat.le_mul_of_pos_right _ hD
  have hSuccProd : (y + 1) * (z + 1) * (r + 1) * (t + 1) =
      r * t * (4 * 2 ^ (w r + w t) * 11 ^ (j y + j z + j r + j t) * (A * D * F * H)) := by
    rw [hy, hz, hR, hT]
    simp only [pow_add]
    ring
  exact nine_eleven_side_large_factors_impossible hyBig hzBig hrBig (by omega) hSuccProd
    hWLo hWHi hJLe hCap hRaw

#print axioms core45_nine_two_eleven_chain_impossible

/-- All three large nonseed children are supplied directly by seed factors
in the nine-large profile. -/
theorem core45_nine_four_two_three_direct_seed_edges {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 →
      (m = 5314 ∨ m = 5318 ∨ m = 7522) ∧
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ a ≠ x ∧
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a ∈ E) ∧
        ∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨_, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
      haG, htBefore, hKind, hEdges, _⟩ :=
    core45_nine_four_two_three_short_topology h hS hm4 he4 hb hCore hCount hNine
  have hDirect : a ∈ B ∨ a ∈ E := by
    rcases hKind with haB | haE | rfl
    · exact Or.inl haB
    · exact Or.inr haE
    · exact False.elim (core45_nine_two_eleven_chain_impossible h hS hm4 he4 hb hCore hCount hNine
        hFourB hxB hESet hyz hNSet hrs hrt hst hEdges)
  exact ⟨core45_nine_binary_exponent_cases_at_twenty h hS hm4 he4 hb hCore hCount hNine,
    x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax, haG, htBefore,
    hDirect, hEdges⟩

#print axioms core45_nine_four_two_three_direct_seed_edges

end OMA.Erdos1052Z11NineTwoElevenChainClose
