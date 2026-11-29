import Erdos1052H2Z23With16381

/-!
# Prime-index restrictions for z = 23 with 16381 and 524287

The four sets with three extra divisors all give a product cutoff of
837008 outside the union of their compulsory primes. Each index certificate
forces a prime below the cutoff along a chain of successors.
-/

namespace OMA.Erdos1052Z23With524287Indices

open scoped BigOperators
open OMA.Erdos1052Z23With16381 (core16381 exactly_three_extension_primes)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)

private def extensions : Finset ℕ := {1083007, 775513, 1083391, 1048573}
private def base : Finset ℕ := insert 524287 core16381
/-- The union of the simple primes identified by the four alternatives. -/
def core : Finset ℕ := extensions ∪ base

/-- Every other simple prime in the branch is at least 837008. -/
theorem extra_prime_cutoff {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (hbase : core16381 ⊆ P) (h524287 : 524287 ∈ P) :
    ∀ p ∈ P, p ∉ core → 837008 ≤ p := by
  classical
  let T := extensions.filter (· ∈ P)
  have ht : T.card = 3 := exactly_three_extension_primes hP E hm4 hm he hbase h524287
  have hd : Disjoint T base := by
    refine Finset.disjoint_left.mpr fun p hp hb => ?_
    exact (Finset.disjoint_left.mp (by decide : Disjoint extensions base))
      (Finset.mem_filter.mp hp).1 hb
  have hs : T ∪ base ⊆ P := by
    refine Finset.union_subset (fun p hp => (Finset.mem_filter.mp hp).2) ?_
    exact Finset.insert_subset h524287 hbase
  have hcap : (2 : ℚ) ≤ (1 + 1 / (837007 : ℚ)) * ∏ q ∈ T ∪ base, (1 + 1 / (q : ℚ)) := by
    rw [Finset.prod_union hd]
    by_cases ha : 1083007 ∈ P <;> by_cases hb : 775513 ∈ P <;>
      by_cases hc : 1083391 ∈ P <;> by_cases hf : 1048573 ∈ P <;>
      norm_num [T, extensions, Finset.filter_insert, Finset.filter_singleton, ha, hb, hc, hf] at ht
    all_goals
      norm_num [T, extensions, base, core16381, doubleCore, largeCasePrimes, Finset.filter_insert,
        Finset.filter_singleton, Finset.prod_insert, Finset.prod_singleton, ha, hb, hc, hf]
  intro p hp hn
  have hn' : p ∉ T ∪ base := by
    intro h
    apply hn
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
    · exact Finset.mem_union_right _ h
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hs hcap p hp hn')

private def chainValid : ℕ → List ℕ → Prop
  | p, [] => p < 837008 ∧ p ∉ core
  | p, q :: tail => q.Prime ∧ q ≠ 2 ∧ q ≠ 23 ∧ q ∣ p + 1 ∧ chainValid q tail

private abbrev Row := ℕ × ℕ × List ℕ

private def rowValid (row : Row) : Prop :=
  row.1.Prime ∧ row.2.1.Prime ∧ row.2.1 ≠ 2 ∧ row.2.1 ≠ 23 ∧
    row.2.1 ∣ 4 ^ row.1 + 1 ∧ chainValid row.2.1 row.2.2

private structure CheckedRow where
  row : Row
  valid : rowValid row

set_option exponentiation.threshold 3072 in
private def rows1 : List CheckedRow :=
  [⟨(439, 695377, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(751, 9013, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1291, 15493, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1511, 18133, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1531, 55117, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1543, 6173, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1549, 6197, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1567, 6269, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1571, 691241, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1579, 6317, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1597, 6389, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1601, 12809, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1607, 668513, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1609, 19309, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1619, 12953, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1627, 45557, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows2 : List CheckedRow :=
  [⟨(1657, 26513, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1663, 6653, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1697, 13577, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1699, 20389, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1709, 205081, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1721, 96377, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1733, 1060597, [11]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(1747, 27953, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1753, 7013, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1777, 7109, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1783, 171169, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1787, 1329529, [132953]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(1789, 1867717, [79]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(1811, 14489, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1823, 58337, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1831, 95213, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows3 : List CheckedRow :=
  [⟨(1847, 88657, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1861, 290317, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1867, 44809, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1871, 22453, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1873, 44953, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1879, 7517, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1889, 45337, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1907, 1807837, [903919, 11299]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by norm_num,
       by decide, by decide, by decide, by decide, by decide⟩⟩,
   ⟨(1931, 23173, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1933, 533509, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1951, 54629, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1973, 23677, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1987, 7949, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(1993, 1299437, [10313]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(2011, 24133, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2017, 8069, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows4 : List CheckedRow :=
  [⟨(2027, 16217, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2029, 8117, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2039, 24469, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2063, 173293, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2069, 41381, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2081, 41621, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2083, 1674733, [837367, 19]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by norm_num,
       by decide, by decide, by decide, by decide, by decide⟩⟩,
   ⟨(2089, 83561, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2099, 92357, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2111, 16889, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2137, 641101, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2143, 8573, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2153, 51673, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2203, 26437, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2207, 17657, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2213, 79669, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows5 : List CheckedRow :=
  [⟨(2221, 35537, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2237, 393713, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2239, 626921, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2243, 71777, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2251, 837373, [71]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(2269, 63533, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2273, 27277, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2281, 164233, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2293, 9173, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2297, 275641, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2309, 2493721, [11]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(2311, 64709, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2333, 27997, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2339, 28069, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2341, 1161137, [11]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(2347, 628997, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows6 : List CheckedRow :=
  [⟨(2351, 253909, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2371, 493169, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2377, 237701, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2383, 9533, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2389, 28669, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2399, 28789, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2417, 48341, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2423, 174457, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2437, 9749, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2441, 380797, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2447, 254489, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2459, 147541, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2467, 88813, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2531, 20249, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2539, 101561, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2549, 20393, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows7 : List CheckedRow :=
  [⟨(2551, 530609, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2579, 30949, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2609, 52181, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2617, 73277, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2647, 10589, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2663, 95869, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2671, 42737, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2677, 10709, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2683, 10733, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2689, 548557, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2707, 584713, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2711, 86753, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2713, 10853, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2729, 54581, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2731, 305873, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2741, 21929, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows8 : List CheckedRow :=
  [⟨(2753, 99109, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2767, 11069, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2777, 2288249, [113]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(2791, 212117, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2801, 22409, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2803, 11213, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2819, 293177, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2833, 45329, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2851, 250889, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2857, 1279937, [11]),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by norm_num, by decide, by decide, by decide, by decide,
       by decide⟩⟩,
   ⟨(2861, 160217, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2887, 11549, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2903, 58061, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2909, 209449, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2917, 70009, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2939, 199853, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

set_option exponentiation.threshold 3072 in
private def rows9 : List CheckedRow :=
  [⟨(2953, 11813, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2957, 59141, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2963, 106669, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩,
   ⟨(2969, 23753, []),
      ⟨by norm_num, by norm_num, by decide, by decide, by decide,
       by decide, by decide⟩⟩]

private def rows : List CheckedRow :=
  rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9

/-- The certified prime indices in increasing order. -/
def ruledOutIndices : List ℕ := rows.map (fun row => row.row.1)

private theorem chain_contradiction {P : Finset ℕ}
    (hstep : ∀ {p q}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 23 → q ∣ p + 1 → q ∈ P)
    (hcut : ∀ p ∈ P, p ∉ core → 837008 ≤ p) {p : ℕ} {tail : List ℕ}
    (hp : p ∈ P) (hchain : chainValid p tail) : False := by
  induction tail generalizing p with
  | nil => exact (Nat.not_lt_of_ge (hcut p hp hchain.2)) hchain.1
  | cons q tail ih =>
    obtain ⟨hq, hn2, hn23, hd, ht⟩ :=
      (show q.Prime ∧ q ≠ 2 ∧ q ≠ 23 ∧ q ∣ p + 1 ∧ chainValid q tail from hchain)
    exact ih (hstep hp hq hn2 hn23 hd) ht

/-- None of the listed prime indices divides the half-exponent in this branch. -/
theorem ruled_out_index_does_not_divide {m e d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (hbase : core16381 ⊆ P) (h524287 : 524287 ∈ P) (hd : d ∈ ruledOutIndices) : ¬ d ∣ m / 2 := by
  intro hdiv
  obtain ⟨⟨⟨index, root, tail⟩, hrow⟩, _, rfl⟩ := List.mem_map.mp hd
  obtain ⟨_, hp, hn2, hn23, hdivRoot, hchain⟩ := hrow
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun _ hc hcdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcdiv))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hroot : root ∈ P := F2 root hp hn2 (Finset.notMem_singleton.mpr hn23)
    (hdivRoot.trans (odd_half_divisor hm4 hdiv))
  exact chain_contradiction
    (fun hp hq hn2 hn23 hqdiv => F1 _ hq hn2 (Finset.notMem_singleton.mpr hn23) _ hp hqdiv)
    (extra_prime_cutoff hP E hm4 hm he hbase h524287) hroot hchain

end OMA.Erdos1052Z23With524287Indices
