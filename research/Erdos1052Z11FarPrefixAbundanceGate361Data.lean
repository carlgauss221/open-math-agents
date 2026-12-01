import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11FarPrefixAbundanceGate361

def farPrefixAlpha361 (R : ℕ × ℕ) : ℕ :=
  2 * R.2 * (10 ^ 45) ^ 8

def farPrefixBeta361 (R : ℕ × ℕ) : ℕ :=
  R.1 * (10 ^ 45 + 1) ^ 8

/-- Integer abundance comparisons for a candidate extending the prefix. -/
def farPrefixGate361 (R : ℕ × ℕ) (rest x : ℕ) : Prop :=
  R.1 * (x + 1) < 2 * R.2 * x ∧
    (farPrefixAlpha361 R - farPrefixBeta361 R) * (x + 1) ≤ rest * farPrefixAlpha361 R

instance (R : ℕ × ℕ) (rest x : ℕ) : Decidable (farPrefixGate361 R rest x) := by
  unfold farPrefixGate361
  infer_instance

end OMA.Erdos1052Z11FarPrefixAbundanceGate361
