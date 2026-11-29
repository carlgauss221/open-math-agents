import Erdos1052Z11SingleExteriorGapData
import Erdos1052Z11FarRootsAfterFirst

namespace OMA.Erdos1052Z11SingleExteriorGapSecond

open OMA.Erdos1052Z11SingleExteriorGapData (tripleGap)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private theorem first_values_eq :
    farFirsts 57541523968855453 =
      {58922351164924629223, 62331255119565671263, 70243201813508792023,
        81018465710462545231, 104485412229994807747, 117845041088275939327,
        177917354031751407391, 202913604079687311403, 222800780807521697791,
        314422407899058274303, 342821937246779184127, 383634630657928331263,
        421232720687428272127, 487300670404803166207, 527497616439822516223,
        574669824898593973831} := by
  decide +kernel

private theorem checked_rows {p : ℕ} (hp : p ∈ farFirsts 57541523968855453) :
    ∀ q ∈ secondCandidates 57541523968855453,
      ∀ r ∈ secondCandidates 57541523968855453,
      p < q → q < r → q < 900000000000000000000 → r < 4000000000000000000000 →
        tripleGap 57541523968855453 p q r := by
  rw [first_values_eq] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- The second core has a strict abundance gap for every ordered triple in the candidate windows. -/
theorem second_gap_checks {p q r : ℕ}
    (hp : p ∈ farFirsts 57541523968855453) (hq : q ∈ secondCandidates 57541523968855453)
    (hr : r ∈ secondCandidates 57541523968855453) (hpq : p < q) (hqr : q < r)
    (hqHi : q < 900000000000000000000) (hrHi : r < 4000000000000000000000) :
    tripleGap 57541523968855453 p q r :=
  checked_rows hp q hq r hr hpq hqr hqHi hrHi

end OMA.Erdos1052Z11SingleExteriorGapSecond
