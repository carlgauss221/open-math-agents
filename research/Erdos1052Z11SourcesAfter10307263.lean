import Erdos1052Z11CompatibilityAfter10307263
import Erdos1052Z11SourcesAt46137211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourcesAfter10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithThree further_ge_of_three)
open private cell source_cases unique_simple_source from Erdos1052Z11SourcesAt46137211
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- The five smallest surviving candidates whose simple sources are screened here. -/
def targets : Finset ℕ := {77948683, 87093247, 119002003, 252706303, 253755391}

private def exceptionalCofactors : ℕ → Finset ℕ
  | 77948683 => {22}
  | 87093247 => {22, 121}
  | 253755391 => {484}
  | _ => ∅

def smallSources (q : ℕ) : Finset ℕ :=
  (exceptionalCofactors q).image (fun k => 2 * q * k - 1)

def largeSourceBound (q : ℕ) : ℕ := 2 * q * 1024 - 1

theorem source_values :
    smallSources 77948683 = {3429742051} ∧ largeSourceBound 77948683 = 159638902783 ∧
    smallSources 87093247 = {3832102867, 21076565773} ∧ largeSourceBound 87093247 = 178366969855 ∧
    smallSources 119002003 = ∅ ∧ largeSourceBound 119002003 = 243716102143 := by decide +kernel

theorem other_source_values :
    smallSources 252706303 = ∅ ∧ largeSourceBound 252706303 = 517542508543 ∧
    smallSources 253755391 = {245635218487} ∧ largeSourceBound 253755391 = 519691040767 := by
  decide +kernel

private def witness77948683 : ℕ → ℕ
  | 2 | 8 | 11 | 32 | 44 | 128 | 176 | 242 | 512 | 704 | 968 => 3
  | 1 | 16 | 121 | 256 => 5
  | 4 | 88 => 7
  | 352 => 13
  | 64 => 149
  | 484 => 33893
  | _ => 0

private def witness87093247 : ℕ → ℕ
  | 2 | 8 | 11 | 32 | 44 | 128 | 176 | 242 | 512 | 704 | 968 => 3
  | 4 | 64 | 484 => 5
  | 16 => 11
  | 1 | 352 => 13
  | 88 => 17
  | 256 => 1693
  | _ => 0

private def witness119002003 : ℕ → ℕ
  | 2 | 8 | 11 | 32 | 44 | 128 | 176 | 242 | 512 | 704 | 968 => 3
  | 1 | 16 | 121 | 256 => 5
  | 4 | 88 => 7
  | 484 => 31
  | 64 => 59
  | 22 => 179
  | 352 => 653
  | _ => 0

private def witness252706303 : ℕ → ℕ
  | 2 | 8 | 11 | 32 | 44 | 128 | 176 | 242 | 512 | 704 | 968 => 3
  | 1 | 16 | 121 | 256 => 5
  | 4 => 13
  | 64 => 137
  | 22 => 971
  | 88 => 1427
  | 352 => 9901
  | 484 => 23981
  | _ => 0

private def witness253755391 : ℕ → ℕ
  | 2 | 8 | 11 | 32 | 44 | 128 | 176 | 242 | 512 | 704 | 968 => 3
  | 88 => 5
  | 4 | 256 => 7
  | 16 => 11
  | 64 => 13
  | 22 => 17
  | 121 => 23
  | 352 => 31
  | 1 => 1031
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 77948683 => witness77948683
  | 87093247 => witness87093247
  | 252706303 => witness252706303
  | 253755391 => witness253755391
  | _ => witness119002003

private theorem checked (q : ℕ) (hq : q ∈ targets) :
    (List.range 1024).all (cell q (exceptionalCofactors q) (witness q)) = true := by
  simp only [targets, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Each target has a unique simple source since both seed exponents are even.
Every source below the stated bound is in the certified finite list. -/
theorem unique_source_cases_of_balance {m e c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : coreWith103 ⊆ P) (hc : c ∈ P) (hTarget : c ∈ targets) :
    ∃! p, p ∈ P ∧ c ∣ p + 1 ∧ (p ∈ smallSources c ∨ largeSourceBound c ≤ p) := by
  have hTargetFacts : ∀ q ∈ targets, 2704592 < q ∧ q % 4 = 3 ∧ q ≠ 11 := by decide
  obtain ⟨hcLarge, hc4, hc11⟩ := hTargetFacts c hTarget
  have hPrime := (hP c hc).1
  have h2 : ¬ c ∣ 2 ^ m + 1 :=
    no_even_seed_of_mod_four hPrime hc4 (by omega)
  have h11 : ¬ c ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_even_seed_of_mod_four hPrime hc4 (by omega)
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := unique_simple_source hP E hc hc11 h2 h11
  obtain ⟨k, hEq, hk⟩ := source_cases hP E hm4 he4 hC hp hcLarge hPrime hd
    (by decide) (checked c hTarget)
  refine ⟨p, ⟨hp, hd, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
  rcases hk with hSmall | hLarge
  · left
    exact Finset.mem_image.mpr ⟨k, hSmall, by rw [← hEq, Nat.add_sub_cancel]⟩
  · right
    unfold largeSourceBound
    have hle := Nat.mul_le_mul_left (2 * c) hLarge
    rw [← hEq] at hle
    omega

/-- The small sources ruled out by the abundance cutoff when all three targets coexist. -/
theorem sources_of_three {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWithThree ⊆ P) :
    (∃! p, p ∈ P ∧ 77948683 ∣ p + 1 ∧ 159638902783 ≤ p) ∧
    (∃! p, p ∈ P ∧ 87093247 ∣ p + 1 ∧ (p = 21076565773 ∨ 178366969855 ≤ p)) ∧
    (∃! p, p ∈ P ∧ 119002003 ∣ p + 1 ∧ 243716102143 ≤ p) := by
  have hC103 : coreWith103 ⊆ P := fun q hq =>
    hC (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)))
  have h77 := unique_source_cases_of_balance hP E hm4 he4 hC103
    (hC (by decide : 77948683 ∈ coreWithThree)) (by decide : 77948683 ∈ targets)
  have h87 := unique_source_cases_of_balance hP E hm4 he4 hC103
    (hC (by decide : 87093247 ∈ coreWithThree)) (by decide : 87093247 ∈ targets)
  have h119 := unique_source_cases_of_balance hP E hm4 he4 hC103
    (hC (by decide : 119002003 ∈ coreWithThree)) (by decide : 119002003 ∈ targets)
  have hNo77 : 3429742051 ∉ P := fun hp =>
    (by decide : ¬ 20985925723 ≤ 3429742051) (further_ge_of_three hP E hC _ hp (by decide))
  have hNo87 : 3832102867 ∉ P := fun hp =>
    (by decide : ¬ 20985925723 ≤ 3832102867) (further_ge_of_three hP E hC _ hp (by decide))
  rcases source_values with ⟨ha, hA, hb, hB, hc, hCbound⟩
  rw [ha, hA] at h77
  rw [hb, hB] at h87
  rw [hc, hCbound] at h119
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, ⟨hp, hd, h⟩, hu⟩ := h77
    refine ⟨p, ⟨hp, hd, h.resolve_left (fun ht => hNo77 (Finset.mem_singleton.mp ht ▸ hp))⟩, ?_⟩
    intro r hr
    exact hu r ⟨hr.1, hr.2.1, Or.inr hr.2.2⟩
  · obtain ⟨p, ⟨hp, hd, h⟩, hu⟩ := h87
    refine ⟨p, ⟨hp, hd, ?_⟩, ?_⟩
    · rcases h with hSmall | hLarge
      · rcases Finset.mem_insert.mp hSmall with rfl | heq
        · exact (hNo87 hp).elim
        · exact Or.inl (Finset.mem_singleton.mp heq)
      · exact Or.inr hLarge
    · intro r hr
      refine hu r ⟨hr.1, hr.2.1, hr.2.2.imp (fun heq => ?_) id⟩
      rw [heq]
      decide
  · simpa only [Finset.notMem_empty, false_or] using h119

end OMA.Erdos1052Z11SourcesAfter10307263
