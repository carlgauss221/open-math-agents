import Erdos1052Z11SpecialFourthFloorData
import Erdos1052Z11SpecialFourthPrefixes
import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialFourthWeightedCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SpecialFourthPrefixes (specialFourthPrefixes prefix_components)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound)
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 512

/-- The first two primes for the prefixes left by the weighted comparison. -/
def remainingPairs (b : ℕ) : Finset (ℕ × ℕ) :=
  if b = 57541523965341613 then
    {(58922351164924629223, 62331255119565671263), (58922351164924629223, 70243201813508792023),
    (58922351164924629223, 81018465710462545231), (58922351164924629223, 111400390403704158943),
    (58922351164924629223, 117845041088275939327), (58922351164924629223, 177917354031751407391),
    (62331255119565671263, 70243201813508792023), (62331255119565671263, 111400390403704158943),
    (62331255119565671263, 117845041088275939327), (70243201813508792023, 81018465710462545231),
    (70243201813508792023, 111400390403704158943), (70243201813508792023, 117845041088275939327)}
  else
    {(58922351164924629223, 62331255119565671263), (58922351164924629223, 70243201813508792023),
    (58922351164924629223, 81018465710462545231), (58922351164924629223, 117845041088275939327),
    (62331255119565671263, 70243201813508792023), (62331255119565671263, 117845041088275939327),
    (70243201813508792023, 81018465710462545231), (70243201813508792023, 117845041088275939327)}

private def eligible (b p q r : ℕ) : Prop :=
  p < q ∧ q < r ∧ q < 900000000000000000000 ∧ r < 1149339649797187947661 ∧
    (¬ p ∣ q + 1) ∧
    (p = 574669824898593973831 ∨ q = 574669824898593973831 ∨ r = 574669824898593973831) ∧
    (∀ c ∈ free b, ¬ (c ∣ p + 1 ∧ c ∣ q + 1) ∧ ¬ (c ∣ p + 1 ∧ c ∣ r + 1) ∧
      ¬ (c ∣ q + 1 ∧ c ∣ r + 1))

private instance (b p q r : ℕ) : Decidable (eligible b p q r) := by
  unfold eligible
  infer_instance

private def rowCheck (b p : ℕ) : Prop :=
  ∀ q ∈ secondCandidates b, ∀ r ∈ secondCandidates b, eligible b p q r →
    seedRatio 382 78 * (∏ x ∈ insert 1149339649797187947661
        (insert r (insert q (insert p (coreWith2179742219647188991 b)))), W x) *
      ((∏ v ∈ availableAfterSpecialFourth b p q r, B (rootFloorAfterSpecialFourth b p q r v)) *
        pureTailBound 1149339649797187947662) < 2 ∨
    (r = 574669824898593973831 ∧ (p, q) ∈ remainingPairs b)

private theorem checked_first {p : ℕ} (hp : p ∈ farFirsts 57541523965341613) :
    rowCheck 57541523965341613 p := by
  have values_eq : farFirsts 57541523965341613 = {58922351164924629223, 62331255119565671263, 70243201813508792023,
    81018465710462545231, 104485412229994807747, 111400390403704158943,
    117845041088275939327, 177917354031751407391, 202913604079687311403,
    222800780807521697791, 314422407899058274303, 342821937246779184127,
    383634630657928331263, 421232720687428272127, 487300670404803166207,
    498650091216252698623, 527497616439822516223, 574669824898593973831} := by decide +kernel
  rw [values_eq] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals unfold rowCheck
  all_goals decide +kernel

private theorem checked_second {p : ℕ} (hp : p ∈ farFirsts 57541523968855453) :
    rowCheck 57541523968855453 p := by
  have values_eq : farFirsts 57541523968855453 = {58922351164924629223, 62331255119565671263, 70243201813508792023,
    81018465710462545231, 104485412229994807747, 117845041088275939327,
    177917354031751407391, 202913604079687311403, 222800780807521697791,
    314422407899058274303, 342821937246779184127, 383634630657928331263,
    421232720687428272127, 487300670404803166207, 527497616439822516223,
    574669824898593973831} := by decide +kernel
  rw [values_eq] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold rowCheck
  all_goals decide +kernel

/-- The weighted cap closes every listed prefix except the explicit pairs with the distinguished
prime in the third position. -/
theorem weighted_cap_cases {b p q r : ℕ} (hb : b ∈ partners)
    (hPrefix : (p, q, r) ∈ specialFourthPrefixes b) :
    seedRatio 382 78 * (∏ x ∈ insert 1149339649797187947661
        (insert r (insert q (insert p (coreWith2179742219647188991 b)))), W x) *
      ((∏ v ∈ availableAfterSpecialFourth b p q r, B (rootFloorAfterSpecialFourth b p q r v)) *
        pureTailBound 1149339649797187947662) < 2 ∨
    (r = 574669824898593973831 ∧ (p, q) ∈ remainingPairs b) := by
  obtain ⟨hPair, hr, hqr, hrHi, hA, hFree⟩ := prefix_components hPrefix
  obtain ⟨hIndependent, hpHi, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProd, hCompatible⟩ := Finset.mem_filter.mp hIndependent
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hProd
  have hpFirst : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hp, hpHi⟩
  change compatible b p q at hCompatible
  obtain ⟨hpq, hNoSupply, _⟩ := hCompatible
  have hRow : rowCheck b p := by
    simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact checked_first hpFirst
    · exact checked_second hpFirst
  exact hRow q hq r hr ⟨hpq, hqr, hqHi, hrHi, hNoSupply, hA, hFree⟩

end OMA.Erdos1052Z11SpecialFourthWeightedCaps
