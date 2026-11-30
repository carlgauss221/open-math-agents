import Erdos1052Z11SingleSophieBinaryPairNumerics

namespace OMA.Erdos1052Z11SingleSophieBinaryPairCounts

open OMA.Erdos1052Z11SingleSophieBinaryCatalogs
open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

set_option maxRecDepth 14000
set_option maxHeartbeats 400000

private theorem filter_supported_pairs_eq (B E : Finset ℕ) (cut offset cap : ℕ)
    (lower : ℕ → ℕ) :
    (restrictHalfIndexPairs ((B ×ˢ E).filter fun st =>
      15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧ 104139 * st.2 < 180618 * st.1 + offset)
      cap lower).filter (fun st => st.1 ≤ cut) =
    restrictHalfIndexPairs (((B.filter (fun s => s ≤ cut)) ×ˢ E).filter fun st =>
      15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧ 104139 * st.2 < 180618 * st.1 + offset)
      cap lower := by
  ext st
  simp only [restrictHalfIndexPairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨⟨hB,hE⟩,hOld⟩,hExtra⟩,hCut⟩
    exact ⟨⟨⟨⟨hB,hCut⟩,hE⟩,hOld⟩,hExtra⟩
  · rintro ⟨⟨⟨⟨hB,hCut⟩,hE⟩,hOld⟩,hExtra⟩
    exact ⟨⟨⟨⟨hB,hE⟩,hOld⟩,hExtra⟩,hCut⟩

theorem filtered_supported_card_eq_count {B E : Finset ℕ} {binary eleven : List ℕ}
    {cut offset cap : ℕ} {lower : ℕ → ℕ}
    (hB : binary.toFinset = B.filter (fun s => s ≤ cut)) (hE : eleven.toFinset = E)
    (hBNodup : binary.Nodup) (hENodup : eleven.Nodup) :
    ((restrictHalfIndexPairs ((B ×ˢ E).filter fun st =>
      15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧ 104139 * st.2 < 180618 * st.1 + offset)
      cap lower).filter (fun st => st.1 ≤ cut)).card =
      countPairRows binary eleven offset cap lower :=
  (congrArg Finset.card (filter_supported_pairs_eq B E cut offset cap lower)).trans
    (restricted_pair_card_eq_count hB hE hBNodup hENodup offset cap lower)

theorem filtered_supported_count_of_formula {pairs : Finset (ℕ × ℕ)} {B E : Finset ℕ}
    {binary eleven : List ℕ} {cut offset cap : ℕ} {lower : ℕ → ℕ}
    (hFormula : pairs = (B ×ˢ E).filter (fun st =>
      15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧ 104139 * st.2 < 180618 * st.1 + offset))
    (hB : binary.toFinset = B.filter (fun s => s ≤ cut)) (hE : eleven.toFinset = E)
    (hBNodup : binary.Nodup) (hENodup : eleven.Nodup) :
    ((restrictHalfIndexPairs pairs cap lower).filter (fun st => st.1 ≤ cut)).card =
      countPairRows binary eleven offset cap lower := by
  cases hFormula
  exact filtered_supported_card_eq_count hB hE hBNodup hENodup

end OMA.Erdos1052Z11SingleSophieBinaryPairCounts
