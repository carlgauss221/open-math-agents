import Erdos1052Z11WeightedSecondExteriorAfterCore45
import Erdos1052Z11FourthExteriorCaps
import Erdos1052Z11ThirdExteriorCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialFourthPrefixes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11FourthExteriorCaps (third_data)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

private def prefixCondition (b p q r : ℕ) : Prop :=
  q < r ∧ r < 1149339649797187947661 ∧
    (p = 574669824898593973831 ∨ q = 574669824898593973831 ∨ r = 574669824898593973831) ∧
    ∀ c ∈ free b, ¬ (c ∣ p + 1 ∧ c ∣ q + 1) ∧ ¬ (c ∣ p + 1 ∧ c ∣ r + 1) ∧
      ¬ (c ∣ q + 1 ∧ c ∣ r + 1)

private instance (b p q r : ℕ) : Decidable (prefixCondition b p q r) := by
  unfold prefixCondition
  infer_instance

/-- Ordered earlier exterior triples compatible with the distinguished fourth prime. -/
def specialFourthPrefixes (b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (weightedSecondPairs b).biUnion fun pq =>
    ((secondCandidates b).filter fun r => prefixCondition b pq.1 pq.2 r).image
      fun r => (pq.1, pq.2, r)

theorem prefix_components {b p q r : ℕ} (hPrefix : (p, q, r) ∈ specialFourthPrefixes b) :
    (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ q < r ∧ r < 1149339649797187947661 ∧
      (p = 574669824898593973831 ∨ q = 574669824898593973831 ∨ r = 574669824898593973831) ∧
      ∀ c ∈ free b, ¬ (c ∣ p + 1 ∧ c ∣ q + 1) ∧ ¬ (c ∣ p + 1 ∧ c ∣ r + 1) ∧
        ¬ (c ∣ q + 1 ∧ c ∣ r + 1) := by
  obtain ⟨⟨p', q'⟩, hPair, hImage⟩ := Finset.mem_biUnion.mp hPrefix
  obtain ⟨r', hMem, hEq⟩ := Finset.mem_image.mp hImage
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl⟩ := hEq
  exact ⟨hPair, Finset.mem_filter.mp hMem⟩

/-- Uniqueness of a successor source puts a balanced triple in the finite table. -/
theorem special_fourth_prefix_of_balance {m e b p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P)
    (hpP : p ∈ P) (hqP : q ∈ P) (hrP : r ∈ P) (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hqr : q < r) (hrHi : r < 1149339649797187947661)
    (hA : p = 574669824898593973831 ∨ q = 574669824898593973831 ∨ r = 574669824898593973831) :
    (p, q, r) ∈ specialFourthPrefixes b := by
  have hIndependent := (Finset.mem_filter.mp hPair).1
  have hCompatible : compatible b p q := (Finset.mem_filter.mp hIndependent).2
  obtain ⟨hpq, _, hpqDisjoint⟩ := hCompatible
  obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
  obtain ⟨_, _, hUnique, _⟩ := facts hP (supported_eleven (e := e)) E
  apply Finset.mem_biUnion.mpr
  refine ⟨(p, q), hPair, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrList, hqr, hrHi, hA, ?_⟩, rfl⟩⟩
  intro c hc
  obtain ⟨hcPrime, hcTwo⟩ := hP c (hCore (hFree hc))
  have hcEleven : c ≠ 11 := fun h => hNoEleven (h ▸ hc)
  have hSource := hUnique c hcPrime hcTwo (by simpa using hcEleven)
  exact ⟨hpqDisjoint c hc, fun h => (hpq.trans hqr).ne (hSource p hpP r hrP h.1 h.2),
    fun h => hqr.ne (hSource q hqP r hrP h.1 h.2)⟩

/-- Each member of a compatible prefix lies in the far sieve for its core. -/
theorem prefix_data {b p q r : ℕ} (hb : b ∈ partners)
    (hPrefix : (p, q, r) ∈ specialFourthPrefixes b) :
    p ∈ farCandidates b ∧ q ∈ farCandidates b ∧ r ∈ farCandidates b := by
  obtain ⟨hPair, hrList, hqr, hrHi, _, _⟩ := prefix_components hPrefix
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpList, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨hqLo, hqFar⟩ := second_data hb hqList hqHi
  exact ⟨hpList, hqFar, (third_data hb hrList (hrHi.trans (by decide)) (hqLo.trans_lt hqr)).1⟩

theorem special_prefix_counts :
    (specialFourthPrefixes 57541523965341613).card = 176 ∧
      (specialFourthPrefixes 57541523968855453).card = 125 := by
  constructor <;> decide +kernel

end OMA.Erdos1052Z11SpecialFourthPrefixes
