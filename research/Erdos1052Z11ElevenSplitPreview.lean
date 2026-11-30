import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1
import Erdos1052ElevenExponent382

-- This dependency is provided by the public snapshot eb0bde43b0321b0ede8caf776a3489119f22c305.
-- The source and build instructions are recorded in H1 desk note #632774.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → 1933 ∣ n →
    n.factorization 11 = 382 → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → 1933 ∣ n →
    n.factorization 11 = 386 → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → 1933 ∣ n →
    838 ≤ n.factorization 11 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n h hS he6 he4 hm4 hm20 hm28 h7 h13 hm14 h127 h223 h241 h967 h127Src h241Src h1933
  rcases Erdos1052ElevenExponentExclusions.eleven_exponent_382_or_386_or_ge_838
    ⟨prod_eq_two_mul h,h.2⟩ hS he4 hm4 he6 h13 with h382 | h386 | h838
  · exact (hA n h hS he6 he4 hm4 hm20 hm28 h7 h13 hm14 h127 h223 h241 h967
      h127Src h241Src h1933 h382).trans (le_max_left _ _)
  · exact (hB n h hS he6 he4 hm4 hm20 hm28 h7 h13 hm14 h127 h223 h241 h967
      h127Src h241Src h1933 h386).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC n h hS he6 he4 hm4 hm20 hm28 h7 h13 hm14 h127 h223 h241 h967
      h127Src h241Src h1933 h838).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H1_R2

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H1_R2.main
