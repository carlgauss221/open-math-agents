import Erdos1052Z11SixLargeNonseedBudget
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11ThreeNonseedSupplierArithmetic
import Erdos1052Z11GeneralSupplierObstructions

namespace OMA.Erdos1052Z11SixLargeElevenSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11ThreeNonseedSupplierArithmetic
  (three_nonseed_chain_exceeds_bounds three_nonseed_fork_exceeds_bounds)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_high_m)

set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024

/-- Increasing chains of at most three simple successor suppliers. -/
def ShortSuccessorChain (r y : ℕ) : Prop :=
  (r < y ∧ r ∣ y + 1) ∨
    (∃ q : ℕ, r < q ∧ q < y ∧ r ∣ q + 1 ∧ q ∣ y + 1) ∨
    (∃ q s : ℕ, r < q ∧ q < s ∧ s < y ∧ r ∣ q + 1 ∧ q ∣ s + 1 ∧ s ∣ y + 1)

private theorem ShortSuccessorChain.lt {r y : ℕ} (h : ShortSuccessorChain r y) : r < y := by
  rcases h with h | ⟨q, hrq, hqy, _⟩ | ⟨q, s, hrq, hqs, hsy, _⟩
  · exact h.1
  · exact hrq.trans hqy
  · exact hrq.trans (hqs.trans hsy)

private theorem large_eleven_supplier_path_of_weight_budget {m e loss : ℕ} {G : Finset ℕ}
    (hm : 12 * (loss + 6) ≤ m) :
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let w : ℕ → ℕ := fun p => padicValNat 2 (p + 1)
    let L := m / 3 - loss
    N.Nonempty → N.card ≤ 3 → m ≤ 3 * loss + ∑ p ∈ N, w p →
    (∀ p ∈ G, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) →
    (∀ r ∈ N, L ≤ w r → ∀ p ∈ G, r ∣ p + 1 → ¬ p ∣ 2 ^ m + 1) →
    (∀ p ∈ G, p ∣ 2 ^ m + 1 → p ≤ 2 ^ (m / 2 + 1)) →
    ∃ r ∈ N, ∃ y ∈ G, y ∣ 1 + 11 ^ e ∧ ShortSuccessorChain r y ∧ L ≤ w r := by
  classical
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let w : ℕ → ℕ := fun p => padicValNat 2 (p + 1)
  let L := m / 3 - loss
  change N.Nonempty → N.card ≤ 3 → m ≤ 3 * loss + ∑ p ∈ N, w p → _
  intro hNonempty hCount hBudget hPrime hNext hNoBinary hBinaryBound
  have hPrimeN (p : ℕ) (hp : p ∈ N) : p.Prime ∧ p ≠ 2 :=
    hPrime p (Finset.mem_filter.mp hp).1
  have hTriple {r q s : ℕ} (hr : r ∈ N) (hq : q ∈ N) (hs : s ∈ N)
      (hrq : r ≠ q) (hrs : r ≠ s) (hqs : q ≠ s) :
      N = {r, q, s} ∧ m ≤ 3 * loss + (w r + w q + w s) := by
    have hSub : ({r, q, s} : Finset ℕ) ⊆ N :=
      Finset.insert_subset hr (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hs))
    have hCard : ({r, q, s} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hrq, hrs]), Finset.card_pair hqs]
    have hEq := (Finset.eq_of_subset_of_card_le hSub (hCount.trans hCard.ge)).symm
    refine ⟨hEq, ?_⟩
    simpa only [hEq, Finset.sum_insert (by simp [hrq, hrs] : r ∉ ({q, s} : Finset ℕ)),
      Finset.sum_pair hqs, add_assoc] using hBudget
  obtain ⟨r, hr, hMax⟩ := N.exists_max_image w hNonempty
  have hSumMax : (∑ p ∈ N, w p) ≤ 3 * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hMax
    _ = N.card * w r := by simp
    _ ≤ _ := Nat.mul_le_mul_right (w r) hCount
  have hrL : L ≤ w r := by
    dsimp only [L]
    omega
  obtain ⟨q, hqG, hrq, hrDvd⟩ := hNext r hr
  by_cases hqE : q ∣ 1 + 11 ^ e
  · exact ⟨r, hr, q, hqG, hqE, Or.inl ⟨by omega, hrDvd⟩, hrL⟩
  have hqB : ¬ q ∣ 2 ^ m + 1 := hNoBinary r hr hrL q hqG hrDvd
  have hq : q ∈ N := Finset.mem_filter.mpr ⟨hqG, hqB, hqE⟩
  have hrqNe : r ≠ q := by omega
  obtain ⟨s, hsG, hqs, hqDvd⟩ := hNext q hq
  by_cases hsE : s ∣ 1 + 11 ^ e
  · exact ⟨r, hr, s, hsG, hsE, Or.inr (Or.inl ⟨q, by omega, by omega, hrDvd, hqDvd⟩), hrL⟩
  by_cases hsB : s ∣ 2 ^ m + 1
  · have hPairBound : w r + w q ≤ m / 2 + 2 := by
      by_contra! hTooHigh
      exact (hBinaryBound s hsG hsB).not_gt
        (two_nonseed_chain_exceeds_bounds (hPrimeN r hr).1 (hPrimeN r hr).2 hrDvd hqs hTooHigh)
    obtain ⟨a, ha, har, haq⟩ : ∃ a ∈ N, a ≠ r ∧ a ≠ q := by
      by_contra hMissing
      have hSub : N ⊆ ({r, q} : Finset ℕ) := by
        intro a ha
        by_cases har : a = r
        · exact Finset.mem_insert.mpr (Or.inl har)
        · have haq : a = q := Classical.byContradiction fun haq =>
            hMissing ⟨a, ha, har, haq⟩
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr haq))
      have hEq : N = ({r, q} : Finset ℕ) := Finset.Subset.antisymm hSub
        (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hq))
      have hBound : m ≤ 3 * loss + (w r + w q) := by
        simpa only [hEq, Finset.sum_pair hrqNe] using hBudget
      omega
    obtain ⟨hAll, hSum⟩ := hTriple hr hq ha hrqNe har.symm haq.symm
    have haL : L ≤ w a := by
      dsimp only [L]
      omega
    obtain ⟨b, hbG, hab, haDvd⟩ := hNext a ha
    by_cases hbE : b ∣ 1 + 11 ^ e
    · exact ⟨a, ha, b, hbG, hbE, Or.inl ⟨by omega, haDvd⟩, haL⟩
    have hbB : ¬ b ∣ 2 ^ m + 1 := hNoBinary a ha haL b hbG haDvd
    have hb : b ∈ N := Finset.mem_filter.mpr ⟨hbG, hbB, hbE⟩
    rw [hAll] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hbr | hbq | hba
    · subst b
      exact False.elim ((hBinaryBound s hsG hsB).not_gt
        (three_nonseed_chain_exceeds_bounds (hPrimeN a ha).1 (hPrimeN a ha).2
          (hPrimeN r hr).1 (hPrimeN r hr).2 haDvd hrDvd hqs (by dsimp only [w] at hSum; omega)))
    · subst b
      exact False.elim ((hBinaryBound s hsG hsB).not_gt
        (three_nonseed_fork_exceeds_bounds (hPrimeN r hr).1 (hPrimeN r hr).2
          (hPrimeN a ha).1 (hPrimeN a ha).2 har.symm hrDvd haDvd hqs
          (by dsimp only [w] at hSum; omega)))
    · omega
  have hs : s ∈ N := Finset.mem_filter.mpr ⟨hsG, hsB, hsE⟩
  obtain ⟨hAll, hSum⟩ := hTriple hr hq hs hrqNe (by omega) (by omega)
  obtain ⟨t, htG, hst, hsDvd⟩ := hNext s hs
  by_cases htE : t ∣ 1 + 11 ^ e
  · refine ⟨r, hr, t, htG, htE, ?_, hrL⟩
    exact Or.inr (Or.inr ⟨q, s, by omega, by omega, by omega, hrDvd, hqDvd, hsDvd⟩)
  have htB : t ∣ 2 ^ m + 1 := by
    by_contra hNotBin
    have ht : t ∈ N := Finset.mem_filter.mpr ⟨htG, hNotBin, htE⟩
    rw [hAll] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  exact False.elim ((hBinaryBound t htG htB).not_gt
    (three_nonseed_chain_exceeds_bounds (hPrimeN r hr).1 (hPrimeN r hr).2
      (hPrimeN q hq).1 (hPrimeN q hq).2 hrDvd hqDvd hst (by dsimp only [w] at hSum; omega)))

private theorem large_eleven_supplier_of_weight_budget_for {m e loss : ℕ} {G : Finset ℕ}
    (hm : 12 * (loss + 6) ≤ m) :
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let w : ℕ → ℕ := fun p => padicValNat 2 (p + 1)
    let L := m / 3 - loss
    N.Nonempty → N.card ≤ 3 → m ≤ 3 * loss + ∑ p ∈ N, w p →
    (∀ p ∈ G, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) →
    (∀ r ∈ N, L ≤ w r → ∀ p ∈ G, r ∣ p + 1 → ¬ p ∣ 2 ^ m + 1) →
    (∀ p ∈ G, p ∣ 2 ^ m + 1 → p ≤ 2 ^ (m / 2 + 1)) →
    ∃ r ∈ N, ∃ y ∈ G, y ∣ 1 + 11 ^ e ∧ r < y ∧ L ≤ w r := by
  dsimp only
  intro hNonempty hCount hBudget hPrime hNext hNoBinary hBinaryBound
  obtain ⟨r, hr, y, hy, hyE, hChain, hWeight⟩ :=
    large_eleven_supplier_path_of_weight_budget hm hNonempty hCount hBudget
      hPrime hNext hNoBinary hBinaryBound
  exact ⟨r, hr, y, hy, hyE, hChain.lt, hWeight⟩

private theorem large_eleven_supplier_of_weight_budget {m e : ℕ} {G : Finset ℕ}
    (hm : 10000 ≤ m) :
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let w : ℕ → ℕ := fun p => padicValNat 2 (p + 1)
    let L := m / 3 - 724
    N.Nonempty → N.card ≤ 3 → m ≤ 2172 + ∑ p ∈ N, w p →
    (∀ p ∈ G, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) →
    (∀ r ∈ N, L ≤ w r → ∀ p ∈ G, r ∣ p + 1 → ¬ p ∣ 2 ^ m + 1) →
    (∀ p ∈ G, p ∣ 2 ^ m + 1 → p ≤ 2 ^ (m / 2 + 1)) →
    ∃ r ∈ N, ∃ y ∈ G, y ∣ 1 + 11 ^ e ∧ r < y ∧ L ≤ w r := by
  exact large_eleven_supplier_of_weight_budget_for (m := m) (e := e) (G := G)
    (loss := 724) (by omega)

/-- With high eleven exponent and at most six large exteriors, a high-weight
nonseed has an eleven-seed prime above it. -/
theorem core45_eleven_supplier_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHigh : 10000 ≤ padicValNat 2 n) (heHigh : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ r ∈ G, ∃ y ∈ G, (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e) ∧
        y ∣ 1 + 11 ^ e ∧ r < y ∧ 2 ^ (m / 3 - 724) ∣ r + 1 := by
  dsimp only
  intro hCount hG
  obtain ⟨hNonempty, hN, hBudget⟩ :=
    core45_six_large_nonseed_budget h hS hm4 he4 hb hCore heHigh hCount hG
  obtain ⟨hPrime, hNext, hNoBinary, hBinaryBound⟩ :=
    core45_nonseed_supplier_facts_of_high_m h hS hm4 he4 hb hCore hmHigh
  obtain ⟨r, hr, y, hy, hyE, hry, hWeight⟩ :=
    large_eleven_supplier_of_weight_budget hmHigh hNonempty hN hBudget
      hPrime hNext hNoBinary hBinaryBound
  obtain ⟨hrG, hrB, hrE⟩ := Finset.mem_filter.mp hr
  exact ⟨r, hrG, y, hy, hrB, hrE, hyE, hry, (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd⟩

#print axioms large_eleven_supplier_path_of_weight_budget
#print axioms large_eleven_supplier_of_weight_budget_for
#print axioms large_eleven_supplier_of_weight_budget
#print axioms core45_eleven_supplier_at_six_large

end OMA.Erdos1052Z11SixLargeElevenSupplier
