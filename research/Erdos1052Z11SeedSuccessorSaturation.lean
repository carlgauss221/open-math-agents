import Erdos1052Z11SeedSuccessorInjection
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedSuccessorSaturation

open scoped BigOperators
open OMA.Erdos1052Z11SeedSuccessorInjection (seed_tail_count_le_complement)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- When the seed divisors and their suppliers fill the tail, each seed
divisor has a unique successor divisor in that tail. -/
theorem seed_tail_successor_unique_of_saturation {m e : ℕ} {P R : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hRP : R ⊆ P) (hR11 : 11 ∉ R) (h5 : 5 ∣ 2 ^ m + 1) (h122 : 122 ∣ 1 + 11 ^ e) :
    let K := R.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    (∀ p ∈ K, ∃ r ∈ R, r ∣ p + 1) → R.card = 2 * K.card →
      ∀ p ∈ K, ∃! r : ℕ, r ∈ R ∧ r ∣ p + 1 := by
  intro K hSupply hSat p hp
  have hKSub : K ⊆ R := Finset.filter_subset _ _
  obtain ⟨d, hd, hdDvd⟩ := hSupply p hp
  refine ⟨d, ⟨hd, hdDvd⟩, ?_⟩
  intro z hz
  by_contra hzNe
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) E
  have hdP := hP d (hRP hd)
  have hd11 : d ∉ ({11} : Finset ℕ) :=
    fun h => hR11 (Finset.mem_singleton.mp h ▸ hd)
  have hpP := hRP (hKSub hp)
  have hdK : d ∉ K := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with hBinary | hEleven
    · exact hNoBinary d hdP.1 hdP.2 hd11 (hBinary.trans (Nat.div_dvd_of_dvd h5)) p hpP hdDvd
    · exact hNoEleven d hdP.1 hdP.2 hd11 (hEleven.trans (Nat.div_dvd_of_dvd h122)) p hpP hdDvd
  let R' := R.erase d
  have hK' : R'.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122) = K := by
    ext q
    simp only [K, R', Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · intro h
      refine ⟨⟨fun heq => hdK (Finset.mem_filter.mpr (heq ▸ h)), h.1⟩, h.2⟩
  have hSupply' (q : ℕ) (hq : q ∈ K) : ∃ r ∈ R', r ∣ q + 1 := by
    by_cases hEq : q = p
    · exact ⟨z, Finset.mem_erase.mpr ⟨hzNe, hz.1⟩, hEq.symm ▸ hz.2⟩
    · obtain ⟨r, hr, hrDvd⟩ := hSupply q hq
      have hrNe : r ≠ d := by
        intro heq
        exact hEq (hUnique d hdP.1 hdP.2 hd11 q (hRP (hKSub hq)) p hpP
          (heq ▸ hrDvd) hdDvd)
      exact ⟨r, Finset.mem_erase.mpr ⟨hrNe, hr⟩, hrDvd⟩
  have hCount := seed_tail_count_le_complement hP E ((Finset.erase_subset d R).trans hRP)
    (fun h => hR11 (Finset.mem_of_mem_erase h)) h5 h122
    (fun q hq => hSupply' q (hK' ▸ hq))
  change 2 * (R'.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)).card ≤ R'.card
    at hCount
  rw [hK', show R'.card = R.card - 1 from Finset.card_erase_of_mem hd, hSat] at hCount
  have hKPos : 0 < K.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

#print axioms seed_tail_successor_unique_of_saturation

end OMA.Erdos1052Z11SeedSuccessorSaturation
