import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenChainSmallLeaf

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (Row)
open private checkRow no_congruence_of_checked_row from Erdos1052Z11NineTwoElevenAsymCongruenceSupport

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

-- Negative Euclidean convergents for 2^2483 and 2^3801 modulo 11^578.
private def lowerRow : Row := ⟨2483, 3800,
    7601043828381301259452797403683476028555511712101387337012492795968321232408294010005313047628728568261052790943376803688097469653830483578460307440577942673125682905168453139561535779967311305252350436835879174137284508566607534019578986980767740982542343532667668330899339635649403324034213217829317097709056015559977748854319218787323218166778199180498277029251995974894660438239147995473318100828423571170055947431166642223977741399388852478541601698326408939484863472295648163486957642176638475849129576791311581912901157359551591301,
    2726664177589735104176136296822344335162999040907859291357941835⟩

private def upperRow : Row := ⟨3801, 4933,
    1851490955429245550968953922171729665732799951774757195678295325217976785276543874014871800343851672073852627198325068787471313036437822585362367090554514696336272214817088162245128038979017048511711742557455738590131105422358106458528747321713546761432894215691935517154324866323655613559585066080212727649375129834315594370136475883682063975666290611060846520462263946450383808098599988870786663125245065047971612874063996098851685387986146043085572683482427215335894516974828327731831868497070099889093529208595747349713651761850471885,
    6952038604698834867721322269781958657162572381368544944968738891⟩

private theorem lower_row_checked : checkRow (2 ^ 471) (2 ^ 211) (11 ^ 578) lowerRow = true := by
  decide +kernel

private theorem upper_row_checked : checkRow (2 ^ 471) (2 ^ 211) (11 ^ 578) upperRow = true := by
  decide +kernel

private theorem no_small_leaf_congruence {alpha x v : ℕ}
    (hAlphaLo : 2483 ≤ alpha) (hAlphaHi : alpha ≤ 4933)
    (hxPos : 0 < x) (hxCap : x ≤ 2 ^ 471)
    (hvPos : 0 < v) (hvCap : v ≤ 2 ^ 211)
    (hMod : x * (2 : ℕ) ^ alpha ≡ v [MOD 11 ^ 578]) : False := by
  by_cases hLower : alpha ≤ 3800
  · exact no_congruence_of_checked_row lower_row_checked hAlphaLo hLower
      hxPos hxCap hvPos hvCap hMod
  · have hUpper : 3801 ≤ alpha := by omega
    exact no_congruence_of_checked_row upper_row_checked hUpper hAlphaHi
      hxPos hxCap hvPos hvCap hMod

/-- The joint cofactor bound rules out the two-step chain when its leaf is small. -/
theorem nine_two_eleven_chain_small_leaf_impossible {alpha k ell A F t r : ℕ}
    (hAlphaLo : 2483 ≤ alpha) (hAlphaHi : alpha ≤ 4933) (hk : 641 ≤ k) (hEll : ell ≤ 61)
    (hA : 0 < A) (hF : 0 < F) (ht : 0 < t)
    (hAF : A * F ≤ 2 ^ 203) (htCap : t + 1 ≤ 2 ^ 260)
    (hr : r + 1 = 2 ^ alpha * 11 ^ ell * F * t)
    (hDvd : (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1) : False := by
  let x := 244 * A * F * t
  let c := 244 * A * r - 1
  let d := 244 * A + 1
  have hPowPos : 0 < (11 : ℕ) ^ ell := Nat.pow_pos (by decide)
  have hTwo : 2 ≤ (2 : ℕ) ^ alpha :=
    (show 2 = (2 : ℕ) ^ 1 by rfl).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hPowLe : (2 : ℕ) ^ alpha ≤ r + 1 := by
    rw [hr]
    exact (Nat.le_mul_of_pos_right _ hPowPos).trans
      ((Nat.le_mul_of_pos_right _ hF).trans (Nat.le_mul_of_pos_right _ ht))
  have hrPos : 0 < r := by omega
  have hIdentity : 11 ^ ell * (x * 2 ^ alpha) = c + d := calc
    _ = 244 * A * (r + 1) := by rw [hr]; dsimp only [x]; ac_rfl
    _ = _ := by
      rw [Nat.mul_add, Nat.mul_one]
      dsimp only [c, d]
      have hrOne : 1 ≤ 244 * A * r := Nat.mul_pos (Nat.mul_pos (by decide) hA) hrPos
      omega
  have hcDvd : (11 : ℕ) ^ ell ∣ c :=
    (pow_dvd_pow 11 (show ell ≤ k - 2 by omega)).trans hDvd
  have hSumDvd : (11 : ℕ) ^ ell ∣ c + d := hIdentity ▸ dvd_mul_right _ _
  have hdDvd : (11 : ℕ) ^ ell ∣ d := (Nat.dvd_add_iff_right hcDvd).mpr hSumDvd
  let v := d / 11 ^ ell
  have hvEq : 11 ^ ell * v = d := Nat.mul_div_cancel' hdDvd
  have hvPos : 0 < v := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdDvd) hPowPos
  have hvCap : v ≤ 2 ^ 211 := calc
    _ ≤ d := Nat.div_le_self _ _
    _ ≤ 244 * 2 ^ 203 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 244 ((Nat.le_mul_of_pos_right A hF).trans hAF)) 1
    _ ≤ _ := by decide +kernel
  have hxPos : 0 < x := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hF) ht
  have hxCap : x ≤ 2 ^ 471 := calc
    _ = 244 * (A * F) * t := by dsimp only [x]; rw [Nat.mul_assoc 244 A F]
    _ ≤ 244 * 2 ^ 203 * 2 ^ 260 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 244 hAF) ((Nat.le_succ t).trans htCap)
    _ ≤ _ := by decide +kernel
  have hcLarge : (11 : ℕ) ^ (ell + 578) ∣ c :=
    (pow_dvd_pow 11 (show ell + 578 ≤ k - 2 by omega)).trans hDvd
  have hScaled : (11 : ℕ) ^ ell * (x * 2 ^ alpha) ≡ 11 ^ ell * v [MOD 11 ^ ell * 11 ^ 578] := by
    rw [← pow_add (11 : ℕ) ell 578, hIdentity, hvEq]
    simpa only [Nat.zero_add] using hcLarge.modEq_zero_nat.add_right d
  exact no_small_leaf_congruence hAlphaLo hAlphaHi hxPos hxCap hvPos hvCap
    (Nat.ModEq.mul_left_cancel' hPowPos.ne' hScaled)

#print axioms nine_two_eleven_chain_small_leaf_impossible

end OMA.Erdos1052Z11NineTwoElevenChainSmallLeaf
