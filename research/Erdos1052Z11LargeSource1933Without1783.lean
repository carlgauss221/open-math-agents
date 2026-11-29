import Erdos1052Z11Exclude862117
import Erdos1052Z11Close166237
import Erdos1052Z11Without1783Suppliers

namespace OMA.Erdos1052Z11LargeSource1933Without1783

/-- The unique simple source of 1933 in the absent-1783 case of H1 of
PR 48191 is at least 3726823. -/
theorem source_large {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h1933 : 1933 ∣ n)
    (h1783 : ¬ 1783 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧
      1933 ∣ p + 1 ∧ 3726823 ≤ p := by
  have no166 := OMA.Erdos1052Z11Close166237.no166237_without1783
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h1783
  have no862 := OMA.Erdos1052Z11Exclude862117.excludes_862117
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933
  obtain ⟨p, hp, hu⟩ := (OMA.Erdos1052Z11Without1783.suppliers
    h hS he4 hm4 hm28 h223 h1933 h1783).2
  have hlo : 3726823 ≤ p := by
    rcases hp.2.2.2.2 with rfl | rfl | hp'
    · exact (no166 hp.2.1).elim
    · exact (no862 hp.2.1).elim
    · exact hp'
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hlo⟩, ?_⟩
  intro q hq
  exact hu q ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, Or.inr (Or.inr hq.2.2.2.2)⟩

end OMA.Erdos1052Z11LargeSource1933Without1783
