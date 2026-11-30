import Erdos1052Z11NearThirdCandidates

namespace OMA.Erdos1052Z11NearThreeValuationCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)

private def firstTwoCatalogs (b c : ℕ) : Finset (ℕ × ℕ) :=
  ((nearMinimumCandidates b c).filter fun p => p % 4 = 1).biUnion fun p =>
    ((nearSecondCandidates b c p).filter fun q => q % 4 = 1).image fun q => (p, q)

private def pairsOneModFour (b c : ℕ) : Finset (ℕ × ℕ) :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then
      {(842465452428012702013, 10884592478940280645777),
       (842465452428012702013, 17383762203182467708417)}
    else
      {(842465452428012702013, 1360574061077725959937)}
  else
    if c = 25364273089539473407 then
      {(891203123142730227457, 10884592478940280645777)}
    else
      {(891203123142730227457, 1360574061077725959937)}

private theorem mod_four_filter_first {s : Finset ℕ} {P : ℕ → Prop}
    [DecidablePred P] :
    (s.filter P).filter (fun n => n % 4 = 1) =
    (s.filter (fun n => n % 4 = 1)).filter P := by
  ext n
  simp only [Finset.mem_filter]
  tauto

set_option maxRecDepth 23000 in
set_option maxHeartbeats 12000000 in
private theorem checked_first_two {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    firstTwoCatalogs b c = pairsOneModFour b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals
    unfold firstTwoCatalogs nearSecondCandidates
    simp only [mod_four_filter_first]
    decide +kernel

set_option maxRecDepth 23000 in
set_option maxHeartbeats 12000000 in
private theorem checked_third {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∀ pair ∈ pairsOneModFour b c,
      (nearThirdCandidates b c pair.1 pair.2).filter (fun r => r % 4 = 1) = ∅ := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals
    unfold nearThirdCandidates
    simp only [mod_four_filter_first]
    decide +kernel

/-- The first three minima in a near profile cannot all be congruent to one modulo four. -/
theorem near_first_three_not_all_one_mod_four {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) :
    ¬ (p % 4 = 1 ∧ q % 4 = 1 ∧ r % 4 = 1) := by
  rintro ⟨hp4, hq4, hr4⟩
  have hPair : (p, q) ∈ firstTwoCatalogs b c :=
    Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, hp4⟩,
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq4⟩, rfl⟩⟩
  rw [checked_first_two hb hc] at hPair
  have hEmpty := checked_third hb hc (p, q) hPair
  have hMember : r ∈ (nearThirdCandidates b c p q).filter (fun x => x % 4 = 1) :=
    Finset.mem_filter.mpr ⟨hr, hr4⟩
  rw [hEmpty] at hMember
  exact Finset.notMem_empty r hMember

end OMA.Erdos1052Z11NearThreeValuationCatalog
