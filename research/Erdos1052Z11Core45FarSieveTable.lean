import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11ExteriorCore45Certificates
import Erdos1052Z11Core46SieveTable
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FarSieveTable

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11Core45FarSieveData (multiplierList)
open OMA.Erdos1052Z11ExteriorCore45Certificates (outerLimit)
open private witness from Erdos1052Z11Core46SieveTable

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

private def candidateList (b : ℕ) : List ℕ :=
  if b = 57541523965341613 then
    [58922351164924629223, 62331255119565671263, 70243201813508792023,
      81018465710462545231, 104485412229994807747, 111400390403704158943,
      117845041088275939327, 177917354031751407391, 202913604079687311403,
      222800780807521697791, 314422407899058274303, 342821937246779184127,
      383634630657928331263, 421232720687428272127, 487300670404803166207,
      498650091216252698623, 527497616439822516223, 574669824898593973831,
      648147725985517666303, 842465452428012702013, 921302829984080986111,
      935394667426513682431, 942757631008264484863, 1197513616878056488663,
      1360574061077725959937, 1371287748987116736511, 1534538522631621049663,
      1545350439897193424527, 1684930904856882839551, 1729323243444820508671,
      1994594657339799240703, 2190080839788595206463, 2450808588881491496767,
      2721148123422585257983, 3011361496229313396223]
  else
    [58922351164924629223, 62331255119565671263, 70243201813508792023,
      81018465710462545231, 104485412229994807747, 117845041088275939327,
      177917354031751407391, 202913604079687311403, 222800780807521697791,
      314422407899058274303, 342821937246779184127, 383634630657928331263,
      421232720687428272127, 487300670404803166207, 527497616439822516223,
      574669824898593973831, 648147725985517666303, 891203123142730227457,
      921302829984080986111, 935394667426513682431, 942757631008264484863,
      1197513616878056488663, 1360574061077725959937, 1371287748987116736511,
      1534538522631621049663, 1545350439897193424527, 1684930904856882839551,
      1729323243444820508671, 1994594657339799240703, 2190080839788595206463,
      2721148123422585257983, 3011361496229313396223]

/-- Surviving prime candidates for the far window of each 45-prime core. -/
def farCandidates (b : ℕ) : Finset ℕ := (candidateList b).toFinset

private def extraWitness : ℕ → ℕ
  | 49774569534354317311 => 113
  | 55700194471064895487 => 25913
  | 94105045525888631167 => 1291
  | 99549129081299782111 => 353
  | 324073858589832559867 => 149
  | _ => 1

private def farWitness (p : ℕ) : ℕ :=
  let d := witness p
  if d = 1 then extraWitness p else d

private def cell (b p : ℕ) : Bool :=
  if 40937834332561810275 ≤ p ∧ p < outerLimit ∧ p ∉ candidateList b then
    let d := farWitness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (b a : ℕ) : Bool :=
  if 0 < a then
    let powTwo := 2 ^ a
    (List.range 21).all fun j =>
      let base := powTwo * 11 ^ j
      (multiplierList b).all fun d => cell b (base * d - 1)
  else true

private theorem checkedFirst (a : Fin 72) : row 57541523965341613 a = true := by
  fin_cases a <;> decide +kernel

private theorem checkedSecond (a : Fin 72) : row 57541523968855453 a = true := by
  fin_cases a <;> decide +kernel

private theorem checked {b : ℕ} (hb : b ∈ partners) (a : Fin 72) : row b a = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact checkedFirst a
  · exact checkedSecond a

/-- A prime in the far window with a supported successor form is in `farCandidates`. -/
theorem shape_cases {b p a j d : ℕ} (hb : b ∈ partners)
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ (multiplierList b).toFinset)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * d) (hLo : 40937834332561810275 ≤ p) (hHi : p < outerLimit) :
    p ∈ farCandidates b := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hEq)
  have hCap : p + 1 ≤ 4240000000000000000000 := Nat.succ_le_of_lt hHi
  have ha72 : a < 72 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hEq, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 72 ≤ 4240000000000000000000)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hj21 : j < 21 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hJ : 2 * 11 ^ j ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ j) hTwo).trans
        (hEq ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ j) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 21 ≤ 4240000000000000000000)
      ((Nat.mul_le_mul_left 2 hPow).trans (hJ.trans hCap))
  have hrow := checked hb ⟨a, ha72⟩
  change row b a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow j (List.mem_range.mpr hj21)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  change cell b (2 ^ a * 11 ^ j * d - 1) = true at hcell
  rw [← hEq, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hAbsent : p ∉ candidateList b := fun h => hbad (List.mem_toFinset.mpr h)
  have hcond : 40937834332561810275 ≤ p ∧ p < outerLimit ∧ p ∉ candidateList b := ⟨hLo, hHi, hAbsent⟩
  have hD : 2 ≤ farWitness p ∧ farWitness p < p ∧ farWitness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

end OMA.Erdos1052Z11Core45FarSieveTable
