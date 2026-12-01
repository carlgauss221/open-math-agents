import Mathlib.Data.Nat.ModEq
import Erdos1052Z11NestedSophieDivisibility

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)

/-- The eleven exponents and a binary successor cutoff for each. -/
def elevenCutoffRows : List (ℕ × ℕ) := [
  (2894, 5004), (2918, 5046), (2942, 5088), (2974, 5142), (2998, 5185),
  (3022, 5226), (3118, 5392), (3166, 5474), (3194, 5523), (3202, 5537),
  (3214, 5558), (3226, 5578), (3242, 5606), (3338, 5772), (3398, 5877),
  (3418, 5910), (3466, 5994), (3494, 6043), (3602, 6230), (3722, 6436),
  (3734, 6458), (3746, 6478), (3778, 6534), (3802, 6575), (3862, 6679),
  (3898, 6742), (3902, 6748), (3994, 6907), (4078, 7052), (4106, 7102),
  (4178, 7228), (4274, 7392), (4282, 7405), (4322, 7474), (4358, 7538),
  (4406, 7620), (4414, 7634), (4474, 7737), (4538, 7849), (4594, 7945),
  (4666, 8069), (4742, 8200), (4778, 8263), (4834, 8360), (4946, 8556),
  (4954, 8567), (5006, 8658), (5042, 8719), (5078, 8782), (5098, 8816),
  (5114, 8844)]

/-- The candidate binary half-indices in the checked range. -/
def sophieBinaryIndices : List ℕ := [
  2521, 2531, 2539, 2579, 2593, 2609, 2617, 2633, 2657, 2659, 2683, 2689,
  2699, 2707, 2713, 2729, 2731, 2753, 2777, 2801, 2803, 2819, 2833, 2843,
  2851, 2857, 2897, 2939, 2953, 2963, 2969, 2971, 3001, 3011, 3019, 3041,
  3049, 3067, 3083, 3089, 3121, 3137, 3163, 3169, 3187, 3203, 3209, 3217,
  3251, 3257, 3259, 3299, 3307, 3313, 3323, 3329, 3331, 3347, 3361, 3371,
  3433, 3449, 3457, 3467, 3491, 3499, 3529, 3539, 3547, 3571, 3593, 3617,
  3643, 3659, 3673, 3691, 3697, 3739, 3761, 3769, 3779, 3793, 3803, 3833,
  3851, 3881, 3889, 3907, 3923, 3929, 3931, 3947, 4001, 4003, 4019, 4027,
  4049, 4051, 4057, 4073, 4091, 4099, 4129, 4139, 4153, 4177, 4201, 4211,
  4217, 4219, 4241, 4243, 4259, 4273, 4283, 4289, 4297, 4337, 4339, 4363,
  4409, 4441, 4451, 4457, 4481, 4483, 4507, 4513, 4523, 4547, 4561, 4603,
  4643, 4649, 4651, 4657, 4673, 4691, 4721, 4723, 4729, 4787, 4793, 4801,
  4817, 4889, 4931, 4937, 4969, 4987, 4993, 5003, 5009, 5011, 5051, 5059,
  5081, 5099, 5107, 5113]

def singleNonseedBinaryCutoff (e : ℕ) : ℕ :=
  ((elevenCutoffRows.find? (fun row => row.1 == e)).map Prod.snd).getD 0

def sophieWeightCap (s : ℕ) : ℕ := 29 * s / 200

def singleNonseedJointModulus (e s : ℕ) : ℕ :=
  2 ^ (2 * s - 1408) * 11 ^ (e - 80 - 350 - 348 - 4 * sophieWeightCap s)

def singleNonseedElevenSeed (e : ℕ) : ℕ := (1 + 11 ^ e) / 122

/-- The bound on the correction to the terminal residue. -/
def singleNonseedTerminalBound (Y M : ℕ) : ℕ := (Y + M - 5) / (M - 4)

def SingleNonseedTerminalResidue (Y M : ℕ) : Prop :=
  let B := singleNonseedTerminalBound Y M
  5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M

instance (Y M : ℕ) : Decidable (SingleNonseedTerminalResidue Y M) := by
  unfold SingleNonseedTerminalResidue
  infer_instance

def SingleNonseedSophieResidues (s : ℕ) : Prop :=
  let M := (11 : ℕ) ^ (sophieWeightCap s + 1)
  (sophieMinus s % M + sophieMinus s / (M - 1) < M) ∧
    (sophiePlus s % M + sophiePlus s / (M - 1) < M)

instance (s : ℕ) : Decidable (SingleNonseedSophieResidues s) := by
  unfold SingleNonseedSophieResidues
  infer_instance

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
