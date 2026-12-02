import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11ExcludeEleven2558AtTwenty

namespace OMA.Erdos1052Z11SmallElevenDivisorsAfter2766

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ExcludeEleven2558AtTwenty
  (core45_single_large_nonseed_eleven_ge_2766_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(1399, 67153), (1409, 11273), (1423, 5693),
   (1427, 237915149), (1429, 5717), (1433, 28661),
   (1439, 755072081), (1447, 1603949028641), (1451, 382396541),
   (1453, 4359001), (1459, 19987811635320421), (1471, 17714197741267411061),
   (1481, 317366453), (1483, 82828517), (1489, 220373),
   (1493, 6046339457)]

private def validDivisorRow (row : ℕ × ℕ) : Prop :=
  1 < row.2 ∧ row.2 < 25364273089539473407 ∧ row.2 ∣ (1 + 11 ^ (2 * row.1)) / 122

private instance (row : ℕ × ℕ) : Decidable (validDivisorRow row) := by
  unfold validDivisorRow
  infer_instance

private theorem eleven_divisor_rows_checked :
    elevenDivisorRows.all (fun row => decide (validDivisorRow row)) = true := by
  decide +kernel

private def coveredHalfIndex (t : ℕ) : Bool :=
  decide (t = 1487 ∨ t ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 37).any (fun d => t % d == 0)

private theorem eleven_divisor_rows_cover₀ :
    (List.range' 1383 29).all coveredHalfIndex = true := by decide +kernel

private theorem eleven_divisor_rows_cover₁ :
    (List.range' 1412 29).all coveredHalfIndex = true := by decide +kernel

private theorem eleven_divisor_rows_cover₂ :
    (List.range' 1441 29).all coveredHalfIndex = true := by decide +kernel

private theorem eleven_divisor_rows_cover₃ :
    (List.range' 1470 29).all coveredHalfIndex = true := by decide +kernel

private theorem eleven_divisor_rows_cover :
    (List.range' 1383 116).all coveredHalfIndex = true := by
  have hRange : List.range' 1383 116 =
      List.range' 1383 29 ++ List.range' 1412 29 ++ List.range' 1441 29 ++
        List.range' 1470 29 := by decide +kernel
  simp only [hRange, List.all_append, eleven_divisor_rows_cover₀,
    eleven_divisor_rows_cover₁, eleven_divisor_rows_cover₂,
    eleven_divisor_rows_cover₃, Bool.and_self]

/-- The small-divisor check from exponent 2766 to 2997 leaves the single half-index 1487. -/
theorem core45_eleven_eq_2974_or_ge_2998_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e = 2974 ∨ 2998 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_cases heHi : e < 2998
  · have heLo : 2766 ≤ e :=
      core45_single_large_nonseed_eleven_ge_2766_at_twenty h hS hm4 he4 hb hCore hCount hG hOne
    have hCases := (core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore
      (show e < 122779 by omega)).2
    change (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at hCases
    have htPrime : (e / 2).Prime := by
      rcases hCases with ht | ht | ht | ht
      · exact ht
      · omega
      · omega
      · omega
    have htMem : e / 2 ∈ List.range' 1383 116 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have htCheck := List.all_eq_true.mp eleven_divisor_rows_cover (e / 2) htMem
    have htChoice : e / 2 = 1487 ∨ e / 2 ∈ elevenDivisorRows.map Prod.fst := by
      rcases Bool.or_eq_true_iff.mp htCheck with hKept | hComposite
      · exact of_decide_eq_true hKept
      · obtain ⟨d, hd, hMod⟩ := List.any_eq_true.mp hComposite
        obtain ⟨hdLo, hdHi⟩ := List.mem_range'_1.mp hd
        have hDiv : d ∣ e / 2 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hMod)
        rcases (Nat.dvd_prime htPrime).mp hDiv with hdOne | hdSelf <;> omega
    change e % 4 = 2 at he4
    have heEq : 2 * (e / 2) = e := by omega
    rcases htChoice with ht | ht
    · exact Or.inl (by omega)
    obtain ⟨row, hRow, hHalf⟩ := List.mem_map.mp ht
    obtain ⟨hd, hdHi, hDvd⟩ : validDivisorRow row :=
      of_decide_eq_true (List.all_eq_true.mp eleven_divisor_rows_checked row hRow)
    rw [hHalf, heEq] at hDvd
    exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hdHi).2 hDvd).elim
  · exact Or.inr (by omega)

#print axioms core45_eleven_eq_2974_or_ge_2998_at_twenty

end OMA.Erdos1052Z11SmallElevenDivisorsAfter2766
