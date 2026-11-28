import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace OMA.Erdos1052IndexSieve

theorem prime_269665073 : Nat.Prime 269665073 := by
  refine lucas_primality 269665073 (3 : ZMod 269665073) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 269665073 - 1 = [2 ^ 4, 131 ^ 1, 128657 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

theorem prime_2790467761 : Nat.Prime 2790467761 := by
  refine lucas_primality 2790467761 (41 : ZMod 2790467761) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 2790467761 - 1 = [2 ^ 4, 3 ^ 1, 5 ^ 1, 103 ^ 1, 157 ^ 1, 719 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

theorem prime_13625405957 : Nat.Prime 13625405957 := by
  refine lucas_primality 13625405957 (3 : ZMod 13625405957) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 13625405957 - 1 = [2 ^ 2, 17 ^ 1, 59 ^ 1, 67 ^ 1, 173 ^ 1, 293 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

theorem prime_77852679293 : Nat.Prime 77852679293 := by
  refine lucas_primality 77852679293 (3 : ZMod 77852679293) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 77852679293 - 1 = [2 ^ 2, 29 ^ 1, 239 ^ 1, 839 ^ 1, 3347 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

theorem factor_269665073 : 269665073 ∣ (4 : ℕ) ^ 131 + 1 := by
  norm_num

end OMA.Erdos1052IndexSieve

namespace OMA.Erdos1052IndexSieve

private theorem prime_10567201 : Nat.Prime 10567201 := by
  refine lucas_primality 10567201 (11 : ZMod 10567201) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 10567201 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 2, 7 ^ 1, 17 ^ 1, 37 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

theorem prime_2854495385411919762116496381035264358442074113 :
    Nat.Prime 2854495385411919762116496381035264358442074113 := by
  refine lucas_primality 2854495385411919762116496381035264358442074113
    (3 : ZMod 2854495385411919762116496381035264358442074113) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 2854495385411919762116496381035264358442074113 - 1 =
      [2 ^ 76, 7 ^ 1, 31 ^ 1, 151 ^ 1, 601 ^ 1, 1801 ^ 1, 100801 ^ 1, 10567201 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_10567201 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

theorem factor_index151 : 2854495385411919762116496381035264358442074113 ∣ (4 : ℕ) ^ 151 + 1 := by
  norm_num

theorem index151_factor_succ_dvd : 3 ∣ (2854495385411919762116496381035264358442074113 : ℕ) + 1 := by
  norm_num

end OMA.Erdos1052IndexSieve

/- The divisors of 4^d + 1 yield explicitly checked chains that exclude
171 prime indices d in the range 128 through 1499. The remaining finite
indices and all larger indices are separate hypotheses. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private theorem cores_of_range {z : ℕ} (hp : z.Prime)
    (hr : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨
      (61 ≤ z ∧ z < 823 ∧ z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by
  let rejected := ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)
  let cores := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  change z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨
    (61 ≤ z ∧ z < 823 ∧ z ∉ rejected) at hr
  change z ∈ cores
  rcases hr with hh | ⟨hlo, hhi, hnot⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> decide
  have ht : (List.range' 61 762).all (fun p =>
      ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).any
        (fun d => decide (1 < d ∧ d < p ∧ d ∣ p)) ||
      decide (p ∈ rejected ∨ p ∈ cores)) = true := by decide
  have hzmem : z ∈ List.range' 61 762 := List.mem_range'_1.mpr ⟨hlo, hhi⟩
  have hh := (List.all_eq_true.mp ht) z hzmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with hh | hh
  · obtain ⟨d, _, htest⟩ := List.any_eq_true.mp hh
    obtain ⟨hd1, hdlt, hdiv⟩ := of_decide_eq_true htest
    rcases (Nat.dvd_prime hp).mp hdiv with he | he <;> omega
  · exact hh.resolve_left hnot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private theorem finite_indices_of_prime {d : ℕ} (hp : d.Prime) (hlo : 127 < d) (hhi : d ≤ 1499) :
    d ∈ ([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
      193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
      263, 269, 271, 277, 281, 293, 307, 311, 313, 331, 337, 347,
      349, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
      433, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
      521, 523, 541, 547, 563, 569, 571, 577, 587, 599, 601, 613,
      617, 619, 631, 641, 647, 659, 673, 677, 691, 709, 719, 727,
      733, 739, 761, 773, 787, 809, 811, 823, 827, 839, 853, 859,
      863, 877, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971,
      991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061,
      1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
      1153, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249,
      1259, 1277, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367,
      1381, 1399, 1409, 1423, 1427, 1429, 1439, 1451, 1453, 1471, 1481, 1483,
      1487, 1489, 1493] : List ℕ) ∨ d ∈ ({283, 317, 353, 367, 439, 443, 557, 593, 607, 643, 653, 661,
      683, 701, 743, 751, 757, 769, 797, 821, 829, 857, 887, 907,
      953, 977, 983, 1193, 1213, 1279, 1291, 1321, 1373, 1433, 1447, 1459,
      1499} : Finset ℕ) := by
  let covered := ([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
      193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
      263, 269, 271, 277, 281, 293, 307, 311, 313, 331, 337, 347,
      349, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
      433, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
      521, 523, 541, 547, 563, 569, 571, 577, 587, 599, 601, 613,
      617, 619, 631, 641, 647, 659, 673, 677, 691, 709, 719, 727,
      733, 739, 761, 773, 787, 809, 811, 823, 827, 839, 853, 859,
      863, 877, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971,
      991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061,
      1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
      1153, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249,
      1259, 1277, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367,
      1381, 1399, 1409, 1423, 1427, 1429, 1439, 1451, 1453, 1471, 1481, 1483,
      1487, 1489, 1493] : List ℕ)
  let remain := ({283, 317, 353, 367, 439, 443, 557, 593, 607, 643, 653, 661,
      683, 701, 743, 751, 757, 769, 797, 821, 829, 857, 887, 907,
      953, 977, 983, 1193, 1213, 1279, 1291, 1321, 1373, 1433, 1447, 1459,
      1499} : Finset ℕ)
  change d ∈ covered ∨ d ∈ remain
  have ht : (List.range' 128 1372).all (fun p =>
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).any
      (fun q => decide (1 < q ∧ q < p ∧ q ∣ p)) ||
    decide (p ∈ covered ∨ p ∈ remain)) = true := by decide
  have hd : d ∈ List.range' 128 1372 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hh := (List.all_eq_true.mp ht) d hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with hh | hh
  · obtain ⟨q, _, htest⟩ := List.any_eq_true.mp hh
    obtain ⟨hq1, hqlt, hdiv⟩ := of_decide_eq_true htest
    rcases (Nat.dvd_prime hp).mp hdiv with he | he <;> omega
  · exact hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private theorem excludes_index {m e z d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hzs : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hd : d ∈ ([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
      193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
      263, 269, 271, 277, 281, 293, 307, 311, 313, 331, 337, 347,
      349, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
      433, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
      521, 523, 541, 547, 563, 569, 571, 577, 587, 599, 601, 613,
      617, 619, 631, 641, 647, 659, 673, 677, 691, 709, 719, 727,
      733, 739, 761, 773, 787, 809, 811, 823, 827, 839, 853, 859,
      863, 877, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971,
      991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061,
      1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
      1153, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249,
      1259, 1277, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367,
      1381, 1399, 1409, 1423, 1427, 1429, 1439, 1451, 1453, 1471, 1481, 1483,
      1487, 1489, 1493] : List ℕ)) : ¬ d ∣ m / 2 := by
  intro hdiv
  let cores := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  change z ∈ cores at hzs
  have hz7 : 7 ≤ z := by
    simp only [cores, Finset.mem_insert, Finset.mem_singleton] at hzs
    omega
  obtain ⟨_, _, hfive, hthree⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, -, -, -, -, -, -⟩ := facts hP hK E
  have hroot {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (hqc : q ∉ cores)
      (hdq : q ∣ 4 ^ d + 1) : q ∈ P :=
    F2 q hp h2 (fun h => hqc (Finset.mem_singleton.mp h ▸ hzs))
      (hdq.trans (odd_half_divisor hm hdiv))
  have hnext {q p : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (hqc : q ∉ cores)
      (hmem : p ∈ P) (hdq : q ∣ p + 1) : q ∈ P :=
    F1 q hp h2 (fun h => hqc (Finset.mem_singleton.mp h ▸ hzs)) p hmem hdq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := hroot (q := 269665073) OMA.Erdos1052IndexSieve.prime_269665073 (by decide) (by decide) (by decide)
    have hc := hthree 269665073 h0 (by decide)
    omega
  · have h0 := hroot (q := 189061) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 94531) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 23633) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 23633 h2 (by decide)
    omega
  · have h0 := hroot (q := 557) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 557 h0 (by decide)
    omega
  · have h0 := hroot (q := 1789) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 1789 h0 (by decide)
  · have h0 := hroot (q := 2854495385411919762116496381035264358442074113) OMA.Erdos1052IndexSieve.prime_2854495385411919762116496381035264358442074113 (by decide) (by decide) OMA.Erdos1052IndexSieve.factor_index151
    have hc := hthree 2854495385411919762116496381035264358442074113 h0 (by decide)
    omega
  · have h0 := hroot (q := 2790467761) OMA.Erdos1052IndexSieve.prime_2790467761 (by decide) (by decide) (by decide)
    have h1 := hnext (q := 1493) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 1493 h1 (by decide)
    omega
  · have h0 := hroot (q := 653) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 653 h0 (by decide)
    omega
  · have h0 := hroot (q := 75005713) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 232937) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 232937 h1 (by decide)
    omega
  · have h0 := hroot (q := 13625405957) OMA.Erdos1052IndexSieve.prime_13625405957 (by decide) (by decide) (by decide)
    have hc := hthree 13625405957 h0 (by decide)
    omega
  · have h0 := hroot (q := 31815461) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 31815461 h0 (by decide)
    omega
  · have h0 := hroot (q := 9413) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 9413 h0 (by decide)
    omega
  · have h0 := hroot (q := 3821) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3821 h0 (by decide)
    omega
  · have h0 := hroot (q := 773) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 773 h0 (by decide)
    omega
  · have h0 := hroot (q := 4729) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 4729 h0 (by decide)
  · have h0 := hroot (q := 797) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 797 h0 (by decide)
    omega
  · have h0 := hroot (q := 95110361) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 95110361 h0 (by decide)
    omega
  · have h0 := hroot (q := 11597) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 11597 h0 (by decide)
    omega
  · have h0 := hroot (q := 5449) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 5449 h0 (by decide)
  · have h0 := hroot (q := 2749) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 2749 h0 (by decide)
  · have h0 := hroot (q := 3108221) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3108221 h0 (by decide)
    omega
  · have h0 := hroot (q := 77852679293) OMA.Erdos1052IndexSieve.prime_77852679293 (by decide) (by decide) (by decide)
    have hc := hthree 77852679293 h0 (by decide)
    omega
  · have h0 := hroot (q := 2640397) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 1320199) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 1320199 h1 (by decide)
  · have h0 := hroot (q := 5021) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5021 h0 (by decide)
    omega
  · have h0 := hroot (q := 28564009) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 28564009 h0 (by decide)
  · have h0 := hroot (q := 119929) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 119929 h0 (by decide)
  · have h0 := hroot (q := 2153) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 2153 h0 (by decide)
    omega
  · have h0 := hroot (q := 97561) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 48781) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 24391) (by norm_num) (by decide) (by decide) h1 (by decide)
    have h3 := hnext (q := 3049) (by norm_num) (by decide) (by decide) h2 (by decide)
    exact hfive 3049 h3 (by decide)
  · have h0 := hroot (q := 1109) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 1109 h0 (by decide)
  · have h0 := hroot (q := 3373) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 241) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 11) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 11 h2 (by decide)
    omega
  · have h0 := hroot (q := 5861) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5861 h0 (by decide)
    omega
  · have h0 := hroot (q := 1229) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 1229 h0 (by decide)
  · have h0 := hroot (q := 6221) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 6221 h0 (by decide)
    omega
  · have h0 := hroot (q := 42569) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 42569 h0 (by decide)
  · have h0 := hroot (q := 589181) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 589181 h0 (by decide)
    omega
  · have h0 := hroot (q := 5393) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5393 h0 (by decide)
    omega
  · have h0 := hroot (q := 2777) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 2777 h0 (by decide)
    omega
  · have h0 := hroot (q := 8377) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 59) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 59 h1 (by decide)
  · have h0 := hroot (q := 585889) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 585889 h0 (by decide)
  · have h0 := hroot (q := 1493) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 1493 h0 (by decide)
    omega
  · have h0 := hroot (q := 4549) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 4549 h0 (by decide)
  · have h0 := hroot (q := 4597) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 11) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 11 h1 (by decide)
    omega
  · have h0 := hroot (q := 17117) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 17117 h0 (by decide)
    omega
  · have h0 := hroot (q := 11117) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 11117 h0 (by decide)
    omega
  · have h0 := hroot (q := 3209) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 3209 h0 (by decide)
  · have h0 := hroot (q := 1637) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 1637 h0 (by decide)
    omega
  · have h0 := hroot (q := 53633) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 53633 h0 (by decide)
    omega
  · have h0 := hroot (q := 31142213) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 31142213 h0 (by decide)
    omega
  · have h0 := hroot (q := 91373) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 91373 h0 (by decide)
    omega
  · have h0 := hroot (q := 1733) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 1733 h0 (by decide)
    omega
  · have h0 := hroot (q := 3593) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3593 h0 (by decide)
    omega
  · have h0 := hroot (q := 71293) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 43) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 11) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 11 h2 (by decide)
    omega
  · have h0 := hroot (q := 14753) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 14753 h0 (by decide)
    omega
  · have h0 := hroot (q := 46475941) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 23237971) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 971) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 971 h2 (by decide)
    omega
  · have h0 := hroot (q := 252181) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 18013) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 9007) (by norm_num) (by decide) (by decide) h1 (by decide)
    have h3 := hnext (q := 563) (by norm_num) (by decide) (by decide) h2 (by decide)
    have hc := hthree 563 h3 (by decide)
    omega
  · have h0 := hroot (q := 6380281) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 257) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 257 h1 (by decide)
    omega
  · have h0 := hroot (q := 1949) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 1949 h0 (by decide)
  · have h0 := hroot (q := 3929) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 3929 h0 (by decide)
  · have h0 := hroot (q := 1997) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 1997 h0 (by decide)
    omega
  · have h0 := hroot (q := 6037) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 3019) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 3019 h1 (by decide)
  · have h0 := hroot (q := 4073) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4073 h0 (by decide)
    omega
  · have h0 := hroot (q := 16673) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 16673 h0 (by decide)
    omega
  · have h0 := hroot (q := 8369) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 8369 h0 (by decide)
  · have h0 := hroot (q := 1281089) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 1281089 h0 (by decide)
  · have h0 := hroot (q := 67887077) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 67887077 h0 (by decide)
    omega
  · have h0 := hroot (q := 51797) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 51797 h0 (by decide)
    omega
  · have h0 := hroot (q := 47797) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 23899) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 23899 h1 (by decide)
  · have h0 := hroot (q := 2384497) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 47) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 47 h1 (by decide)
    omega
  · have h0 := hroot (q := 2309) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 2309 h0 (by decide)
  · have h0 := hroot (q := 35221) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 11) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 11 h1 (by decide)
    omega
  · have h0 := hroot (q := 4793) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4793 h0 (by decide)
    omega
  · have h0 := hroot (q := 7213) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 3607) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 11) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 11 h2 (by decide)
    omega
  · have h0 := hroot (q := 17458241) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 17458241 h0 (by decide)
    omega
  · have h0 := hroot (q := 86381) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 86381 h0 (by decide)
    omega
  · have h0 := hroot (q := 2477) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 2477 h0 (by decide)
    omega
  · have h0 := hroot (q := 328121) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 328121 h0 (by decide)
    omega
  · have h0 := hroot (q := 62248793) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 62248793 h0 (by decide)
    omega
  · have h0 := hroot (q := 854041) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 1151) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 1151 h1 (by decide)
    omega
  · have h0 := hroot (q := 5273) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5273 h0 (by decide)
    omega
  · have h0 := hroot (q := 2693) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 2693 h0 (by decide)
    omega
  · have h0 := hroot (q := 5417) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5417 h0 (by decide)
    omega
  · have h0 := hroot (q := 11057) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 11057 h0 (by decide)
    omega
  · have h0 := hroot (q := 2837) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 2837 h0 (by decide)
    omega
  · have h0 := hroot (q := 8629) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 8629 h0 (by decide)
  · have h0 := hroot (q := 2909) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 2909 h0 (by decide)
  · have h0 := hroot (q := 627449) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 627449 h0 (by decide)
  · have h0 := hroot (q := 2957) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 2957 h0 (by decide)
    omega
  · have h0 := hroot (q := 9133) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 4567) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 571) (by norm_num) (by decide) (by decide) h1 (by decide)
    have h3 := hnext (q := 11) (by norm_num) (by decide) (by decide) h2 (by decide)
    have hc := hthree 11 h3 (by decide)
    omega
  · have h0 := hroot (q := 9277) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 4639) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 4639 h1 (by decide)
  · have h0 := hroot (q := 47221) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 3373) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 241) (by norm_num) (by decide) (by decide) h1 (by decide)
    have h3 := hnext (q := 11) (by norm_num) (by decide) (by decide) h2 (by decide)
    have hc := hthree 11 h3 (by decide)
    omega
  · have h0 := hroot (q := 6473) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 6473 h0 (by decide)
    omega
  · have h0 := hroot (q := 5336381) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5336381 h0 (by decide)
    omega
  · have h0 := hroot (q := 19753) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 17) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 17 h1 (by decide)
    omega
  · have h0 := hroot (q := 36389) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 36389 h0 (by decide)
  · have h0 := hroot (q := 5564249) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 5564249 h0 (by decide)
  · have h0 := hroot (q := 3413) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3413 h0 (by decide)
    omega
  · have h0 := hroot (q := 41233) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 389) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 389 h1 (by decide)
  · have h0 := hroot (q := 62137) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 31069) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 31069 h1 (by decide)
  · have h0 := hroot (q := 136813) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 67) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 17) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 17 h2 (by decide)
    omega
  · have h0 := hroot (q := 292493) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 292493 h0 (by decide)
    omega
  · have h0 := hroot (q := 3533) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3533 h0 (by decide)
    omega
  · have h0 := hroot (q := 29153) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 29153 h0 (by decide)
    omega
  · have h0 := hroot (q := 3677) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3677 h0 (by decide)
    omega
  · have h0 := hroot (q := 7433) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 7433 h0 (by decide)
    omega
  · have h0 := hroot (q := 802073) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 802073 h0 (by decide)
    omega
  · have h0 := hroot (q := 3383837) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3383837 h0 (by decide)
    omega
  · have h0 := hroot (q := 189401) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 189401 h0 (by decide)
    omega
  · have h0 := hroot (q := 328781) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 328781 h0 (by decide)
    omega
  · have h0 := hroot (q := 19421) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 19421 h0 (by decide)
    omega
  · have h0 := hroot (q := 27749) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 27749 h0 (by decide)
  · have h0 := hroot (q := 3989) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 3989 h0 (by decide)
  · have h0 := hroot (q := 12109) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 12109 h0 (by decide)
  · have h0 := hroot (q := 33449261) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 33449261 h0 (by decide)
    omega
  · have h0 := hroot (q := 61141) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 19) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 19 h1 (by decide)
  · have h0 := hroot (q := 88557457) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 11) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 11 h1 (by decide)
    omega
  · have h0 := hroot (q := 32993) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 32993 h0 (by decide)
    omega
  · have h0 := hroot (q := 4133) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4133 h0 (by decide)
    omega
  · have h0 := hroot (q := 4157) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4157 h0 (by decide)
    omega
  · have h0 := hroot (q := 4640777) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4640777 h0 (by decide)
    omega
  · have h0 := hroot (q := 92489) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 92489 h0 (by decide)
  · have h0 := hroot (q := 49459577) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 49459577 h0 (by decide)
    omega
  · have h0 := hroot (q := 4253) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4253 h0 (by decide)
    omega
  · have h0 := hroot (q := 25657) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 12829) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 12829 h1 (by decide)
  · have h0 := hroot (q := 4349) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 4349 h0 (by decide)
  · have h0 := hroot (q := 13093) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 6547) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 1637) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 1637 h2 (by decide)
    omega
  · have h0 := hroot (q := 4373) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4373 h0 (by decide)
    omega
  · have h0 := hroot (q := 114089) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 114089 h0 (by decide)
  · have h0 := hroot (q := 132361) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 17) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 17 h1 (by decide)
    omega
  · have h0 := hroot (q := 13309) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 13309 h0 (by decide)
  · have h0 := hroot (q := 40213) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 20107) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 11) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 11 h2 (by decide)
    omega
  · have h0 := hroot (q := 4493) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4493 h0 (by decide)
    omega
  · have h0 := hroot (q := 4517) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 4517 h0 (by decide)
    omega
  · have h0 := hroot (q := 36833) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 36833 h0 (by decide)
    omega
  · have h0 := hroot (q := 152197) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 76099) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 76099 h1 (by decide)
  · have h0 := hroot (q := 37217) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 37217 h0 (by decide)
    omega
  · have h0 := hroot (q := 13152673) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 19) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 19 h1 (by decide)
  · have h0 := hroot (q := 1369961) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 1369961 h0 (by decide)
    omega
  · have h0 := hroot (q := 9497) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 9497 h0 (by decide)
    omega
  · have h0 := hroot (q := 2786321) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 2786321 h0 (by decide)
    omega
  · have h0 := hroot (q := 116833) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 58417) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 29209) (by norm_num) (by decide) (by decide) h1 (by decide)
    exact hfive 29209 h2 (by decide)
  · have h0 := hroot (q := 44029) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 44029 h0 (by decide)
  · have h0 := hroot (q := 9833) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 9833 h0 (by decide)
    omega
  · have h0 := hroot (q := 34469) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 34469 h0 (by decide)
  · have h0 := hroot (q := 3265681) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 19) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 19 h1 (by decide)
  · have h0 := hroot (q := 529577) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 529577 h0 (by decide)
    omega
  · have h0 := hroot (q := 28277141) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 28277141 h0 (by decide)
    omega
  · have h0 := hroot (q := 61297) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 30649) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 30649 h1 (by decide)
  · have h0 := hroot (q := 35564761) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 773147) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 773147 h1 (by decide)
    omega
  · have h0 := hroot (q := 10313) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 10313 h0 (by decide)
    omega
  · have h0 := hroot (q := 5189) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 5189 h0 (by decide)
  · have h0 := hroot (q := 947129) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 947129 h0 (by decide)
  · have h0 := hroot (q := 67757) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 67757 h0 (by decide)
    omega
  · have h0 := hroot (q := 109789) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 109789 h0 (by decide)
  · have h0 := hroot (q := 31657) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 11) (by norm_num) (by decide) (by decide) h0 (by decide)
    have hc := hthree 11 h1 (by decide)
    omega
  · have h0 := hroot (q := 5309) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 5309 h0 (by decide)
  · have h0 := hroot (q := 157877) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 157877 h0 (by decide)
    omega
  · have h0 := hroot (q := 82021) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 41011) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 10253) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 10253 h2 (by decide)
    omega
  · have h0 := hroot (q := 17036017) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 8518009) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact hfive 8518009 h1 (by decide)
  · have h0 := hroot (q := 1163969) (by norm_num) (by decide) (by decide) (by decide)
    exact hfive 1163969 h0 (by decide)
  · have h0 := hroot (q := 11273) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 11273 h0 (by decide)
    omega
  · have h0 := hroot (q := 5693) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5693 h0 (by decide)
    omega
  · have h0 := hroot (q := 713501) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 713501 h0 (by decide)
    omega
  · have h0 := hroot (q := 5717) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5717 h0 (by decide)
    omega
  · have h0 := hroot (q := 34537) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 2467) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 617) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 617 h2 (by decide)
    omega
  · have h0 := hroot (q := 133493) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 133493 h0 (by decide)
    omega
  · have h0 := hroot (q := 5813) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 5813 h0 (by decide)
    omega
  · have h0 := hroot (q := 23537) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 23537 h0 (by decide)
    omega
  · have h0 := hroot (q := 3424073) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 3424073 h0 (by decide)
    omega
  · have h0 := hroot (q := 26071141) (by norm_num) (by decide) (by decide) (by decide)
    have h1 := hnext (q := 13035571) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := hnext (q := 11) (by norm_num) (by decide) (by decide) h1 (by decide)
    have hc := hthree 11 h2 (by decide)
    omega
  · have h0 := hroot (q := 11897) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 11897 h0 (by decide)
    omega
  · have h0 := hroot (q := 59561) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 59561 h0 (by decide)
    omega
  · have h0 := hroot (q := 47777) (by norm_num) (by decide) (by decide) (by decide)
    have hc := hthree 47777 h0 (by decide)
    omega

def H1 : Prop :=
  ∀ d : ℕ, d ∈ ({283, 317, 353, 367, 439, 443, 557, 593, 607, 643, 653, 661,
      683, 701, 743, 751, 757, 769, 797, 821, 829, 857, 887, 907,
      953, 977, 983, 1193, 1213, 1279, 1291, 1321, 1373, 1433, 1447, 1459,
      1499} : Finset ℕ) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    d ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ d : ℕ, d.Prime → 1499 < d →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    d ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- For a 2-exponent above 6, the odd half with its possible factor of 3
removed has least prime factor at least 283. -/
theorem least_prime_at_least_283 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hl : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)))
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z)
    (h20 : padicValNat 2 n % 20 ≠ 10) (h28 : padicValNat 2 n % 28 ≠ 14)
    (hm : padicValNat 2 n % 4 = 2) (ha : 6 < padicValNat 2 n) :
    283 ≤ (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3
      else padicValNat 2 n / 2).minFac := by
  classical
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have h9 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.odd_index_sieve hP hz hl E hm (d := 9) (by decide)
  let t := padicValNat 2 n / 2
  let u := if 3 ∣ t then t / 3 else t
  have hut : u ∣ t := by
    dsimp [u]
    split
    · exact Nat.div_dvd_of_dvd ‹3 ∣ t›
    · exact dvd_refl _
  have hu : u ≠ 1 ∧ ¬ 2 ∣ u ∧ ¬ 3 ∣ u := by
    dsimp [u, t]
    split <;> omega
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime hu.1
  have hpu : p ∣ u := Nat.minFac_dvd _
  have hpd : p ∣ padicValNat 2 n / 2 := hpu.trans hut
  have hp3 : 3 < p := by
    have := hp.two_le
    by_contra hn
    have : p = 2 ∨ p = 3 := by omega
    rcases this with h2 | h3
    · exact hu.2.1 (h2 ▸ hpu)
    · exact hu.2.2 (h3 ▸ hpu)
  have hp127 : 127 < p := by
    by_contra hn
    by_cases h5 : p = 5
    · rw [h5] at hpd
      omega
    by_cases h7 : p = 7
    · rw [h7] at hpd
      omega
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.odd_index_sieve hP hz hl E hm ?_ hpd
    have hle : p ≤ 127 := by omega
    interval_cases p <;> first | decide | (norm_num at hp; done) | omega
  change 283 ≤ p
  by_contra! hsmall
  rcases finite_indices_of_prime hp hp127 (by omega) with hcert | hrem
  · exact excludes_index hP hz (cores_of_range hz hl) E hm hcert hpd
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hrem
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hdprime h127
  by_cases hlarge : 1499 < d
  · obtain ⟨A, hA⟩ := h2 d hdprime hlarge
    exact ⟨A, fun n hn z hz hr hs he h20 h28 h4 hd =>
      hA n hn z hz (cores_of_range hz hr) hs he h20 h28 h4 hd⟩
  rcases finite_indices_of_prime hdprime h127 (by omega) with hcert | hrem
  · refine ⟨0, ?_⟩
    intro n hn z hz hr hs he h20 h28 h4 hd
    obtain ⟨hzn, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
    have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf ((hs z).mpr rfl).2.1 hsimp
    rw [Nat.factorization_def n Nat.prime_two] at E
    exact (excludes_index hP hz (cores_of_range hz hr) E h4 hcert hd).elim
  · obtain ⟨A, hA⟩ := h1 d hrem
    exact ⟨A, fun n hn z hz hr hs he h20 h28 h4 hd =>
      hA n hn z hz (cores_of_range hz hr) hs he h20 h28 h4 hd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2
