import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedSuccessorInjection

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- If every seed divisor in `R` has a successor divisor in `R`, these
successor divisors give an injection into the complement of the seed divisors. -/
theorem seed_tail_count_le_complement {m e : ℕ} {P R : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hRP : R ⊆ P) (hR11 : 11 ∉ R) (h5 : 5 ∣ 2 ^ m + 1) (h122 : 122 ∣ 1 + 11 ^ e) :
    let K := R.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    (∀ p ∈ K, ∃ r ∈ R, r ∣ p + 1) → 2 * K.card ≤ R.card := by
  let K := R.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
  change (∀ p ∈ K, ∃ r ∈ R, r ∣ p + 1) → 2 * K.card ≤ R.card
  intro hSupply
  classical
  have hKR : K ⊆ R := Finset.filter_subset _ _
  have hOutsideEleven {r : ℕ} (hr : r ∈ R) : r ∉ ({11} : Finset ℕ) :=
    fun h => hR11 ((Finset.mem_singleton.mp h) ▸ hr)
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) E
  have hOutsideSeed {p r : ℕ} (hp : p ∈ K) (hr : r ∈ R) (hDiv : r ∣ p + 1) : r ∉ K := by
    intro hrK
    have hrPrime := hP r (hRP hr)
    have hpP := hRP (hKR hp)
    rcases (Finset.mem_filter.mp hrK).2 with hBinary | hEleven
    · exact hNoBinary r hrPrime.1 hrPrime.2 (hOutsideEleven hr)
        (hBinary.trans (Nat.div_dvd_of_dvd h5)) p hpP hDiv
    · exact hNoEleven r hrPrime.1 hrPrime.2 (hOutsideEleven hr)
        (hEleven.trans (Nat.div_dvd_of_dvd h122)) p hpP hDiv
  let f : K → (R \ K : Finset ℕ) := fun p =>
    let hr := Classical.choose_spec (hSupply p p.property)
    ⟨Classical.choose (hSupply p p.property), Finset.mem_sdiff.mpr
      ⟨hr.1, hOutsideSeed p.property hr.1 hr.2⟩⟩
  have hfDvd (p : K) : (f p : ℕ) ∣ (p : ℕ) + 1 :=
    (Classical.choose_spec (hSupply p p.property)).2
  have hCard : K.card ≤ (R \ K).card := by
    apply Finset.card_le_card_of_injective (f := f)
    intro p q hEq
    apply Subtype.ext
    have hrR : (f p : ℕ) ∈ R := (Finset.mem_sdiff.mp (f p).property).1
    have hrPrime := hP (f p) (hRP hrR)
    have hSame : (f p : ℕ) = (f q : ℕ) := congrArg Subtype.val hEq
    exact hUnique (f p) hrPrime.1 hrPrime.2 (hOutsideEleven hrR)
      p (hRP (hKR p.property)) q (hRP (hKR q.property)) (hfDvd p) (hSame.symm ▸ hfDvd q)
  have hSplit := Finset.card_sdiff_add_card_eq_card hKR
  omega

end OMA.Erdos1052Z11SeedSuccessorInjection
