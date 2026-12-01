import Erdos1052Z11SeedIndexDataThrough1294
import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeSeedBlocksThrough1294

open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11EarlyBinarySophieComposites (early_binary_sophie_composite_blocks)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

private def FermatCheck (x a bits : ℕ) : Prop :=
  x - 1 < 2 ^ bits ∧ squarePower x a bits (x - 1) % x ≠ 1 % x

private theorem not_prime_of_fermat_check {x a bits : ℕ} (ha : 0 < a) (hax : a < x)
    (hCheck : FermatCheck x a bits) : ¬ x.Prime := by
  intro hPrime
  let hPrimeFact : Fact x.Prime := ⟨hPrime⟩
  have haNonzero : (a : ZMod x) ≠ 0 := fun hZero =>
    hax.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a x).mp hZero))
  exact (squarePower_ne_one hCheck.1 hCheck.2) (ZMod.pow_card_sub_one_eq_one haNonzero)

private def additionalBinaryHalves : List ℕ :=
  [3373, 3389, 3533, 3613, 3677, 3733, 3761, 3823, 3917, 3989, 4019, 4021]

private def AdditionalBinaryRow (s : ℕ) : Prop :=
  let A := plusBlock s
  let B := minusBlock s
  A * B = (2 ^ (2 * s) + 1) / 5 ∧
    (10 ^ 361 < A ∧ FermatCheck A 3 (s + 2)) ∧ (10 ^ 361 < B ∧ FermatCheck B 3 (s + 2))

private instance (s : ℕ) : Decidable (AdditionalBinaryRow s) := by
  unfold AdditionalBinaryRow FermatCheck
  infer_instance

private theorem additional_binary_rows {s : ℕ} (hs : s ∈ additionalBinaryHalves) :
    AdditionalBinaryRow s := by
  simp only [additionalBinaryHalves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- Each allowed binary half-index in this window has two composite
normalized Sophie Germain blocks, both above the small exterior product. -/
theorem binary_sophie_composite_blocks_through_1294 {s : ℕ} (hs : s ∈ binaryHalvesThrough1294) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧
      10 ^ 361 < A ∧ 10 ^ 361 < B ∧ ¬ A.Prime ∧ ¬ B.Prime := by
  have hCases := (by decide +kernel : ∀ k ∈ binaryHalvesThrough1294,
    k ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) ∨
      k ∈ additionalBinaryHalves) s hs
  rcases hCases with hOld | hNew
  · apply early_binary_sophie_composite_blocks hOld
    intro hEq
    exact (by decide +kernel : 3041 ∉ binaryHalvesThrough1294) (hEq ▸ hs)
  · obtain ⟨hProd, hPlus, hMinus⟩ := additional_binary_rows hNew
    have hBase : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
    exact ⟨plusBlock s, minusBlock s, hProd, hPlus.1, hMinus.1,
      not_prime_of_fermat_check (by decide) (hBase.trans_lt hPlus.1) hPlus.2,
      not_prime_of_fermat_check (by decide) (hBase.trans_lt hMinus.1) hMinus.2⟩

private def ElevenRow (e : ℕ) : Prop :=
  let Y := (1 + 11 ^ e) / 122
  2 < Y ∧ FermatCheck Y 2 4480

private instance (e : ℕ) : Decidable (ElevenRow e) := by
  unfold ElevenRow FermatCheck
  infer_instance

/-- At the three surviving eleven exponents, the normalized seed is
composite by its base-two Fermat witness. -/
theorem eleven_seed_composite_through_1294 {e : ℕ} (he : e = 1138 ∨ e = 1214 ∨ e = 1294) :
    let Y := (1 + 11 ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let Y := (1 + 11 ^ e) / 122
  change 1 < Y ∧ ¬ Y.Prime
  have hRow : ElevenRow e := by
    rcases he with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hY, hCheck⟩ : 2 < Y ∧ FermatCheck Y 2 4480 := hRow
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hY, not_prime_of_fermat_check (by decide) hY hCheck⟩

#print axioms binary_sophie_composite_blocks_through_1294
#print axioms eleven_seed_composite_through_1294

end OMA.Erdos1052Z11CompositeSeedBlocksThrough1294
