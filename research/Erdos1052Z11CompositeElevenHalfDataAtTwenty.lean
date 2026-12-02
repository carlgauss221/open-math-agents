import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052ElevenResidueData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty

open Erdos1052ElevenResidueData (extraExclusions)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- Candidate prime factors for a composite eleven half-index at most 245817. -/
private def possibleFactorList : List ℕ :=
  [191, 193, 419, 421, 449, 457, 503, 569,
   607, 647, 787, 823, 829, 953, 977, 1181,
   1223, 1229, 1279]

def possibleFactors : Finset ℕ := possibleFactorList.toFinset

def chainExclusions : Finset ℕ := {521, 613, 641, 827}

/-- The remaining composite eleven half-indices in the bounded range. -/
def compositeElevenHalfIndicesAtTwenty : Finset ℕ :=
  {80029, 96073, 115937, 150317, 157193, 182023, 225571, 233593,
   80867, 81253, 86657, 124871, 151891, 183929, 237197, 175561,
   188131, 191483, 177241, 189029, 211763, 239549, 205193, 208849,
   229871}

private def divisorRows : List (ℕ × ℕ) :=
  [(557, 3728045495389), (571, 97945799801), (587, 381977981701),
   (593, 323377133), (599, 431754409), (673, 11284704883957),
   (677, 460242258869), (719, 6416729881), (727, 118675481),
   (797, 30945917), (811, 15834834077266290601), (821, 146233237),
   (839, 2135942234969), (863, 242163989601697), (877, 25511448797117),
   (881, 628311581), (911, 235945357), (983, 49621841),
   (1031, 2643327289), (1061, 5866332730802653), (1069, 1217537361857),
   (1097, 875601332753586493), (1171, 737847101), (1193, 7138057813),
   (1201, 224654257), (1213, 43669), (1217, 2434001),
   (1231, 34469), (1237, 49481), (1249, 674461),
   (1259, 57949253), (1277, 25541), (1283, 1406093395607933),
   (36481, 10068757), (36863, 336927821), (37249, 148997),
   (80411, 964933), (85759, 343037), (87287, 1745741),
   (88201, 44806109), (97079, 1240282468949), (108679, 434717),
   (109817, 6589021), (117151, 1405813), (123577, 1977233),
   (158339, 4763470477), (158839, 45675742841), (159997, 806384881),
   (176399, 12281603977), (186607, 746429), (188561, 628285253),
   (192397, 769589), (201601, 5291623049), (210757, 418167178841),
   (225847, 10840657), (227933, 4558661), (234739, 1136136761),
   (236039, 11329873), (238411, 9358260201397), (244289, 1954313)]

def divisorExclusions : Finset ℕ := (divisorRows.map Prod.fst).toFinset

private def divisorRowValid (row : ℕ × ℕ) : Bool :=
  decide (Odd row.1 ∧ 2 * row.1 < 2 ^ 19 ∧ 1 < row.2 ∧ row.2 < 25364273089539473407 ∧
    squarePower (122 * row.2) 11 19 (2 * row.1) + 1 = 122 * row.2)

private theorem divisor_rows_checked : divisorRows.all divisorRowValid = true := by
  decide +kernel

theorem odd_index_divisor_witness {t : ℕ} (ht : t ∈ divisorExclusions) :
    Odd t ∧ ∃ d, 1 < d ∧ d < 25364273089539473407 ∧ 122 * d ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨⟨s,d⟩,hRow,hs⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  change s = t at hs
  subst t
  obtain ⟨hsOdd,hsBound,hd,hdBound,hResidue⟩ :
      Odd s ∧ 2 * s < 2 ^ 19 ∧ 1 < d ∧ d < 25364273089539473407 ∧
        squarePower (122 * d) 11 19 (2 * s) + 1 = 122 * d :=
    of_decide_eq_true (List.all_eq_true.mp divisor_rows_checked (s,d) hRow)
  refine ⟨hsOdd,d,hd,hdBound,Nat.modEq_zero_iff_dvd.mp ?_⟩
  have hPower := squarePower_modEq (122 * d) 11 19 (2 * s) hsBound
  have hSum := (Nat.ModEq.refl (1 : ℕ)).add hPower.symm
  rw [(Nat.add_comm _ _).trans hResidue] at hSum
  exact hSum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

#print axioms odd_index_divisor_witness

private def coveredFactor (p : ℕ) : Prop :=
  p ∈ possibleFactors ∨ p ∈ extraExclusions ∨ p ∈ chainExclusions ∨ p ∈ divisorExclusions

private instance (p : ℕ) : Decidable (coveredFactor p) := by unfold coveredFactor; infer_instance

private def smallDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

private def coversInteger (p : ℕ) : Bool :=
  smallDivisors.any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0)) ||
    decide (coveredFactor p)

private theorem checked_primes_191 : (List.range' 191 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_291 : (List.range' 291 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_391 : (List.range' 391 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_491 : (List.range' 491 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_591 : (List.range' 591 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_691 : (List.range' 691 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_791 : (List.range' 791 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_891 : (List.range' 891 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_991 : (List.range' 991 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_1091 : (List.range' 1091 100).all coversInteger = true := by
  decide +kernel

private theorem checked_primes_1191 : (List.range' 1191 97).all coversInteger = true := by
  decide +kernel

private theorem checked_primes : (List.range' 191 1097).all coversInteger = true := by
  have hSplit : List.range' 191 1097 =
      List.range' 191 100 ++
      List.range' 291 100 ++
      List.range' 391 100 ++
      List.range' 491 100 ++
      List.range' 591 100 ++
      List.range' 691 100 ++
      List.range' 791 100 ++
      List.range' 891 100 ++
      List.range' 991 100 ++
      List.range' 1091 100 ++
      List.range' 1191 97 := by decide +kernel
  rw [hSplit]
  simp only [List.all_append, checked_primes_191, checked_primes_291, checked_primes_391, checked_primes_491, checked_primes_591, checked_primes_691, checked_primes_791, checked_primes_891, checked_primes_991, checked_primes_1091, checked_primes_1191, Bool.and_self]

theorem bounded_prime_factor_cases (p : Fin 1288) (hp : p.val.Prime) (hLo : 191 ≤ p.val) :
    p.val ∈ possibleFactors ∨ p.val ∈ extraExclusions ∨ p.val ∈ chainExclusions ∨
      p.val ∈ divisorExclusions := by
  have hMem : p.val ∈ List.range' 191 1097 := List.mem_range'_1.mpr ⟨hLo,p.isLt⟩
  have h := List.all_eq_true.mp checked_primes p.val hMem
  rcases Bool.or_eq_true_iff.mp h with hComposite | hCase
  · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp hComposite
    obtain ⟨hdLo,hdHi,hdMod⟩ : 1 < d ∧ d < p.val ∧ p.val % d = 0 := of_decide_eq_true hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdMod) with hOne | hEq
    · exact (hdLo.ne' hOne).elim
    · exact (hdHi.ne hEq).elim
  · exact of_decide_eq_true hCase

private def coversProduct (p q : ℕ) : Bool :=
  decide (p * q ≤ 245817 → p * q ∈ compositeElevenHalfIndicesAtTwenty ∨ p * q ∈ divisorExclusions)

private theorem checked_products :
    possibleFactorList.all (fun p => possibleFactorList.all (coversProduct p)) = true := by
  decide +kernel

theorem bounded_product_cases (p : ℕ) (hp : p ∈ possibleFactors)
    (q : ℕ) (hq : q ∈ possibleFactors) (hHi : p * q ≤ 245817) :
    p * q ∈ compositeElevenHalfIndicesAtTwenty ∨ p * q ∈ divisorExclusions := by
  have hRow := List.all_eq_true.mp checked_products p (List.mem_toFinset.mp hp)
  have h := List.all_eq_true.mp hRow q (List.mem_toFinset.mp hq)
  exact (of_decide_eq_true h : p * q ≤ 245817 → _) hHi

theorem composite_eleven_half_indices_at_twenty_card :
    compositeElevenHalfIndicesAtTwenty.card = 25 := by
  decide +kernel

theorem composite_eleven_half_indices_at_twenty_range :
    ∀ t ∈ compositeElevenHalfIndicesAtTwenty, 80029 ≤ t ∧ t ≤ 239549 := by
  decide +kernel

#print axioms bounded_prime_factor_cases
#print axioms bounded_product_cases
#print axioms composite_eleven_half_indices_at_twenty_card
#print axioms composite_eleven_half_indices_at_twenty_range

end OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
