import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factorization.Basic

/-! Checked finite certificates for three exponent classes in Erdős 1052.

The balance equation and uniqueness condition come from H2 of the reduction in
pull request 15903. A certificate propagates odd prime divisors through the
simple factors and finds an odd square outside the unique repeated prime.

For e = 32 modulo 64 the checked table excludes 240 primes and leaves 74.
For e = 64 modulo 128 it excludes 245 primes and leaves 69. For e = 128
modulo 256 it excludes 260 primes and leaves 54. The reduction
already excludes z = 7 in the first class.
-/

namespace Erdos1052Exponent32

open scoped BigOperators

structure PowerBalance (k n a z e : ℕ) (P : Finset ℕ) : Prop where
  exponent : e % (2 * k) = k
  equation : (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) = 2 * n
  simple : ∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ P
  unique : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n

/-- The original exponent-32 balance condition. -/
abbrev Balance := PowerBalance 32

private theorem root_factor_dvd {k z e : ℕ} (he : e % (2 * k) = k) :
    z ^ k + 1 ∣ z ^ e + 1 := by
  let j := 2 * (e / (2 * k)) + 1
  have hj : Odd j := ⟨e / (2 * k), rfl⟩
  have he' : e = k * j := by
    calc
      e = e % (2 * k) + (2 * k) * (e / (2 * k)) := (Nat.mod_add_div _ _).symm
      _ = k * j := by
        rw [he]
        dsimp [j]
        ring
  have hd := hj.nat_add_dvd_pow_add_pow (z ^ k) 1
  rwa [one_pow, ← pow_mul, ← he'] at hd

private theorem cancel_two {p k n : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ^ k ∣ 2 * n) : p ^ k ∣ n := by
  have hnd : ¬ p ∣ 2 := by
    intro h
    exact h2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
  have hc : p.Coprime 2 := (hp.coprime_iff_not_dvd).mpr hnd
  exact (hc.pow_left k).dvd_of_dvd_mul_left hd

private theorem dvd_prod_of_dvd_term {d q : ℕ} {P : Finset ℕ}
    (hq : q ∈ P) (hd : d ∣ q + 1) : d ∣ ∏ x ∈ P, (x + 1) := by
  rw [← Finset.mul_prod_erase P (fun x => x + 1) hq]
  exact dvd_mul_of_dvd_left hd _

theorem mem_of_root {k n a z e p : ℕ} {P : Finset ℕ} (h : PowerBalance k n a z e P)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z) (hd : p ∣ z ^ k + 1) : p ∈ P := by
  have hd' := hd.trans (root_factor_dvd h.exponent)
  have hleft : p ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' _) _
  rw [h.equation] at hleft
  have hn : p ^ 1 ∣ 2 * n := by simpa using hleft
  exact h.simple p hp h2 hz (by simpa using cancel_two hp h2 hn)

theorem mem_of_successor {k n a z e p q : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hd : p ∣ q + 1) : p ∈ P := by
  have hleft : p ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ x ∈ P, (x + 1) :=
    dvd_mul_of_dvd_right (dvd_prod_of_dvd_term hq hd) _
  rw [h.equation] at hleft
  have hn : p ^ 1 ∣ 2 * n := by simpa using hleft
  exact h.simple p hp h2 hz (by simpa using cancel_two hp h2 hn)

private theorem contradiction_of_square {k n a z e p : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hd : p ^ 2 ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1)) : False := by
  rw [h.equation] at hd
  exact h.unique p hp h2 hz (cancel_two hp h2 hd)

theorem root_square {k n a z e p : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hsq : p ^ 2 ∣ z ^ k + 1) : False :=
  contradiction_of_square h hp h2 hz
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hsq.trans (root_factor_dvd h.exponent)) _) _)

theorem successor_square {k n a z e p q : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hsq : p ^ 2 ∣ q + 1) : False :=
  contradiction_of_square h hp h2 hz (dvd_mul_of_dvd_right (dvd_prod_of_dvd_term hq hsq) _)

theorem root_and_successor {k n a z e p q : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hr : p ∣ z ^ k + 1) (hs : p ∣ q + 1) : False := by
  have hx : p ∣ (2 ^ a + 1) * (z ^ e + 1) :=
    dvd_mul_of_dvd_right (hr.trans (root_factor_dvd h.exponent)) _
  have hy := dvd_prod_of_dvd_term hq hs
  apply contradiction_of_square h hp h2 hz
  simpa only [pow_two] using mul_dvd_mul hx hy

theorem two_successors {k n a z e p q r : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hq : q ∈ P) (hr : r ∈ P) (hqr : q ≠ r)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z) (hdq : p ∣ q + 1) (hdr : p ∣ r + 1) : False := by
  have hremain : r ∈ P.erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr⟩
  have hsq : p ^ 2 ∣ ∏ x ∈ P, (x + 1) := by
    rw [← Finset.mul_prod_erase P (fun x => x + 1) hq, pow_two]
    exact mul_dvd_mul hdq (dvd_prod_of_dvd_term hremain hdr)
  exact contradiction_of_square h hp h2 hz (dvd_mul_of_dvd_right hsq _)

set_option maxRecDepth 8192 in
theorem excludes_23 {n a e : ℕ} {P : Finset ℕ} (h : Balance n a 23 e P) : False := by
  have h257 := mem_of_root h (p := 257) (by decide) (by decide) (by decide) (by decide)
  have h43 := mem_of_successor h h257 (p := 43) (by decide) (by decide) (by decide) (by decide)
  have h11 := mem_of_successor h h43 (p := 11) (by decide) (by decide) (by decide) (by decide)
  exact two_successors h h257 h11 (p := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem excludes_137 {n a e : ℕ} {P : Finset ℕ} (h : Balance n a 137 e P) : False := by
  have hq := mem_of_root h (p := 1601) (by decide) (by decide) (by decide) (by decide)
  exact successor_square h hq (p := 3) (by decide) (by decide) (by decide) (by decide)

end Erdos1052Exponent32

namespace Erdos1052Exponent32

/-! A certificate checker for the numerical exclusions from the companion scan.
An origin of zero denotes the factor z^k + 1. A nonzero origin q denotes q + 1.
The checker only uses origins already forced by earlier steps. -/

private abbrev Link := ℕ × ℕ

private inductive Collision where
  | square (prime origin : ℕ)
  | pair (prime first second : ℕ)

private structure Certificate where
  z : ℕ
  chain : List Link
  collision : Collision

private def sourceFactor (k z origin : ℕ) : ℕ :=
  if origin = 0 then z ^ k + 1 else origin + 1

private def powModFast (a m n : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun b _ r => if b then (r * r * a) % m else (r * r) % m) n

private theorem powModFast_spec (a m n : Nat) : powModFast a m n = a ^ n % m := by
  induction n using Nat.binaryRec with
  | zero => simp [powModFast]
  | bit b n ih =>
    unfold powModFast at ih ⊢
    have h := Nat.binaryRec_eq (zero := 1 % m)
      (bit := fun b _ r => if b then (r * r * a) % m else (r * r) % m) b n
      (Or.inl (by simp))
    rw [h, ih]
    cases b
    · have hb : n.bit false = n + n := by simp [Nat.bit, Nat.two_mul]
      rw [hb, pow_add]
      simp [Nat.mod_mul_mod]
    · have hb : n.bit true = n + n + 1 := by simp [Nat.bit, Nat.two_mul]
      rw [hb, pow_succ, pow_add]
      simp only [if_true]
      simp [Nat.mul_mod]

private def sourceResidue (k z origin p : ℕ) : ℕ :=
  if origin = 0 then (powModFast z p k + 1) % p else (origin + 1) % p

private abbrev modularDvd (k z origin p : ℕ) : Prop :=
  sourceResidue k z origin p = 0

private theorem modularDvd_iff {k z origin p : ℕ} :
    modularDvd k z origin p ↔ p ∣ sourceFactor k z origin := by
  simp only [modularDvd, sourceResidue, sourceFactor, Nat.dvd_iff_mod_eq_zero]
  split <;> simp [powModFast_spec]

private abbrev sourceKnown (seen : List ℕ) (origin : ℕ) : Prop :=
  origin = 0 ∨ origin ∈ seen

private abbrev validPrime (bank : List ℕ) (z p : ℕ) : Prop :=
  p ∈ bank ∧ p ≠ 2 ∧ p ≠ z

private def checkChain (bank : List ℕ) (k z : ℕ) (seen : List ℕ) : List Link → Bool
  | [] => true
  | (p, origin) :: rest =>
    decide (validPrime bank z p ∧ sourceKnown seen origin ∧ modularDvd k z origin p) &&
      checkChain bank k z (p :: seen) rest

private def seenAfter (seen : List ℕ) (chain : List Link) : List ℕ :=
  chain.foldl (fun acc link => link.1 :: acc) seen

private def checkCollision (bank : List ℕ) (k z : ℕ) (seen : List ℕ) : Collision → Bool
  | .square p origin =>
    decide (validPrime bank z p ∧ sourceKnown seen origin ∧ modularDvd k z origin (p ^ 2))
  | .pair p first second =>
    decide (validPrime bank z p ∧ first ≠ second ∧
      sourceKnown seen first ∧ sourceKnown seen second ∧
      modularDvd k z first p ∧ modularDvd k z second p)

private def checkCertificate (bank : List ℕ) (k : ℕ) (c : Certificate) : Bool :=
  checkChain bank k c.z [] c.chain &&
    checkCollision bank k c.z (seenAfter [] c.chain) c.collision

private theorem mem_of_checked_link {k n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) {bank seen : List ℕ}
    (hprime : ∀ p ∈ bank, p.Prime) (hseen : ∀ p ∈ seen, p ∈ P)
    {p origin : ℕ}
    (ok : validPrime bank z p ∧ sourceKnown seen origin ∧ p ∣ sourceFactor k z origin) :
    p ∈ P := by
  obtain ⟨⟨hp, h2, hz⟩, hsource, hd⟩ := ok
  by_cases hroot : origin = 0
  · apply mem_of_root h (hprime p hp) h2 hz
    simpa [sourceFactor, hroot] using hd
  · apply mem_of_successor h (hseen origin (hsource.resolve_left hroot)) (hprime p hp) h2 hz
    simpa [sourceFactor, hroot] using hd

private theorem mem_of_checked_chain {k n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) {bank : List ℕ} (hprime : ∀ p ∈ bank, p.Prime)
    (chain : List Link) (seen : List ℕ) (hseen : ∀ p ∈ seen, p ∈ P)
    (ok : checkChain bank k z seen chain = true) :
    ∀ p ∈ seenAfter seen chain, p ∈ P := by
  induction chain generalizing seen with
  | nil => simpa [seenAfter] using hseen
  | cons link rest ih =>
    obtain ⟨p, origin⟩ := link
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq, modularDvd_iff] at ok
    have hp := mem_of_checked_link h hprime hseen ok.1
    change ∀ q ∈ seenAfter (p :: seen) rest, q ∈ P
    refine ih (p :: seen) ?_ ok.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hseen q hq

private theorem false_of_checked_collision {k n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) {bank seen : List ℕ}
    (hprime : ∀ p ∈ bank, p.Prime) (hseen : ∀ p ∈ seen, p ∈ P)
    (collision : Collision) (ok : checkCollision bank k z seen collision = true) : False := by
  cases collision with
  | square p origin =>
    simp only [checkCollision, decide_eq_true_eq, modularDvd_iff] at ok
    obtain ⟨⟨hp, h2, hz⟩, hsource, hd⟩ := ok
    by_cases hroot : origin = 0
    · apply root_square h (hprime p hp) h2 hz
      simpa [sourceFactor, hroot] using hd
    · apply successor_square h (hseen origin (hsource.resolve_left hroot)) (hprime p hp) h2 hz
      simpa [sourceFactor, hroot] using hd
  | pair p first second =>
    simp only [checkCollision, decide_eq_true_eq, modularDvd_iff] at ok
    obtain ⟨⟨hp, h2, hz⟩, hne, hfirst, hsecond, hd1, hd2⟩ := ok
    by_cases hfirstRoot : first = 0
    · have hsecondSimple : second ≠ 0 := by
        intro heq
        exact hne (hfirstRoot.trans heq.symm)
      apply root_and_successor h (hseen second (hsecond.resolve_left hsecondSimple))
        (hprime p hp) h2 hz
      · simpa [sourceFactor, hfirstRoot] using hd1
      · simpa [sourceFactor, hsecondSimple] using hd2
    · by_cases hsecondRoot : second = 0
      · apply root_and_successor h (hseen first (hfirst.resolve_left hfirstRoot))
          (hprime p hp) h2 hz
        · simpa [sourceFactor, hsecondRoot] using hd2
        · simpa [sourceFactor, hfirstRoot] using hd1
      · apply two_successors h (hseen first (hfirst.resolve_left hfirstRoot))
          (hseen second (hsecond.resolve_left hsecondRoot)) hne (hprime p hp) h2 hz
        · simpa [sourceFactor, hfirstRoot] using hd1
        · simpa [sourceFactor, hsecondRoot] using hd2

private theorem false_of_checked_certificate {k n a e : ℕ} {P : Finset ℕ}
    {bank : List ℕ} (hprime : ∀ p ∈ bank, p.Prime)
    {c : Certificate} (h : PowerBalance k n a c.z e P) (ok : checkCertificate bank k c = true) : False := by
  simp only [checkCertificate, Bool.and_eq_true] at ok
  exact false_of_checked_collision h hprime
    (mem_of_checked_chain h hprime c.chain [] (by simp) ok.1) c.collision ok.2

private theorem prime_cons {p : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) : ∀ q ∈ p :: ps, q.Prime := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact hps q hq

private theorem primes_nil : ∀ q ∈ ([] : List ℕ), q.Prime := by simp


-- Numerical certificates found by the modular-arithmetic scans.
private def primeBank : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 103,
  107, 109, 113, 127, 131, 139, 149, 157, 163, 167, 173, 191,
  193, 199, 229, 257, 263, 269, 281, 293, 307, 313, 317, 347,
  349, 397, 419, 449, 479, 491, 523, 557, 563, 577, 587, 641,
  647, 653, 709, 727, 739, 761, 769, 887, 929, 967, 983, 991,
  1051, 1103, 1153, 1193, 1217, 1259, 1409, 1579, 1597, 1601, 1741, 1901,
  2087, 2213, 2347, 2423, 2531, 2689, 2753, 3137, 3299, 3329, 3457, 3491,
  3623, 3877, 3931, 4159, 4289, 4339, 4481, 4801, 5099, 5569, 5903, 5953,
  6029, 6529, 6827, 7297, 7489, 7559, 7681, 7757, 7937, 8093, 8641, 8677,
  9281, 9473, 9497, 9601, 9677, 9857, 10177, 10433, 10753, 11393, 11777, 11969,
  12289, 13249, 13313, 13441, 13537, 13697, 14081, 14593, 14657, 15101, 15361, 15937,
  16001, 16139, 16361, 17921, 18049, 18433, 19009, 19073, 19457, 19841, 20353, 20627,
  20929, 21569, 22273, 22721, 23041, 23297, 25013, 25601, 25793, 26497, 27073, 28289,
  29761, 30593, 30977, 31489, 32257, 32371, 34369, 35969, 36097, 36353, 37889, 38149,
  38273, 39937, 40193, 40577, 40961, 41729, 43649, 45569, 45697, 45953, 49921, 50177,
  51137, 51713, 52609, 53441, 53633, 54443, 55681, 57089, 57601, 58369, 60289, 61441,
  62401, 65537, 67073, 68993, 70529, 70913, 72577, 76289, 76801, 77569, 79873, 81707,
  82507, 84737, 85889, 86263, 96001, 96769, 100129, 100801, 102913, 103681, 105601, 107777,
  108161, 113921, 114113, 114689, 117889, 119297, 120577, 125441, 128257, 128321, 129793, 132173,
  134401, 137537, 138241, 138497, 140417, 143873, 151681, 153089, 161281, 164449, 165569, 166657,
  170497, 172801, 175361, 176129, 186113, 193793, 200257, 203393, 205441, 205633, 211073, 214849,
  224513, 225601, 231169, 238657, 255617, 258967, 259841, 276949, 292993, 299137, 303617, 306893,
  326657, 328897, 335681, 340801, 346433, 351041, 369409, 372481, 381697, 383489, 386689, 388481,
  419201, 425473, 440507, 444929, 449153, 451201, 475649, 476929, 484609, 486379, 490241, 492673,
  495041, 511843, 520193, 522113, 522881, 524801, 603457, 616321, 616961, 632897, 634241, 635969,
  661889, 665857, 699649, 742913, 762241, 796673, 816961, 838913, 843649, 873643, 902401, 924929,
  964097, 991873, 1012481, 1066049, 1093249, 1109249, 1120001, 1207681, 1269953, 1286657, 1321729, 1403393,
  1429249, 1450753, 1458817, 1460033, 1565441, 1577729, 1624321, 1633057, 1634603, 1659649, 1687297, 1804801,
  1828609, 1868033, 1876481, 1904129, 1978423, 2030683, 2036257, 2079617, 2162177, 2364619, 2372737, 2464513,
  2474497, 2484353, 2514433, 2576641, 2607403, 2869249, 2918273, 2940097, 2940673, 3068929, 3072001, 3215197,
  3230593, 3232769, 3266113, 3290561, 3291137, 3400193, 3427777, 3657217, 3747329, 3853313, 4072513, 4094743,
  4326401, 4375937, 4376833, 4452737, 4669697, 4750849, 4906229, 5241857, 5360129, 5472769, 5927681, 6166913,
  6568193, 6894337, 7264513, 7576321, 7699649, 8055937, 8129921, 8440321, 8498177, 9194881, 9275393, 9807617,
  10079567, 10531841, 10702721, 10890497, 11070593, 11421953, 12127873, 12587009, 12653057, 12866561, 12953921, 13490689,
  13524481, 14187713, 14285057, 14507777, 15053057, 15644417, 16111873, 16244609, 17110337, 17189569, 18669569, 18774529,
  19554881, 19978241, 21302273, 22467073, 23247233, 27362497, 27697921, 29669377, 29820289, 30409217, 30835489, 31310849,
  33787777, 34594561, 41131009, 43042561, 45288193, 47622401, 47740417, 49497089, 52360193, 53347201, 54724993, 58229761,
  58627969, 59259649, 59879681, 61017259, 61670977, 63817729, 67861249, 75460097, 77165953, 86847361, 89358209, 102126593,
  112047233, 116165377, 117255937, 125612033, 126019841, 135038273, 136816129, 141061889, 143597057, 146751233, 163531649, 168255233,
  169582337, 171149057, 178061441, 181518977, 197231873, 212311553, 219989249, 234511873, 253206017, 264378113, 269866241, 273066049,
  278987521, 284561281, 312741761, 319434497, 349878017, 356183297, 365886977, 366103553, 389303617, 421127297, 424178561, 430990337,
  481427201, 571406081, 583062017, 658302209, 676931201, 777584257, 843517057, 885456769, 925248769, 947479297
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem primeBank_sound : ∀ p ∈ primeBank, p.Prime := by
  unfold primeBank
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private def smallDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def candidateCovered (excluded remaining : List ℕ) (z : ℕ) : Bool :=
  smallDivisors.any (fun d => decide (1 < d ∧ d < z ∧ d ∣ z)) ||
    decide (z ∈ excluded ∨ z ∈ remaining)

private theorem mem_of_coverage {z : ℕ} {excluded remaining : List ℕ}
    (checked : (List.range' 7 2093).all (candidateCovered excluded remaining) = true)
    (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100) (hn : z ∉ excluded) :
    z ∈ remaining := by
  have hmem : z ∈ List.range' 7 2093 := List.mem_range'_1.mpr ⟨hlo, hhi⟩
  have hc := List.all_eq_true.mp checked z hmem
  simp only [candidateCovered, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hd | hz | hz
  · obtain ⟨d, _, hcheck⟩ := List.any_eq_true.mp hd
    obtain ⟨h1, hdz, hdiv⟩ := of_decide_eq_true hcheck
    rcases (Nat.dvd_prime hp).mp hdiv with he | he <;> omega
  · exact (hn hz).elim
  · exact hz


private def certificates32 : List Certificate := [
  ⟨7, [(7699649, 0)], .square 5 7699649⟩,
  ⟨11, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨13, [(1601, 0)], .square 3 1601⟩,
  ⟨17, [(1409, 0), (165569, 0)], .pair 3 1409 165569⟩,
  ⟨19, [(151681, 0), (149, 151681)], .square 5 149⟩,
  ⟨23, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨29, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨31, [(4801, 0)], .square 7 4801⟩,
  ⟨37, [(449, 0)], .square 3 449⟩,
  ⟨43, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨47, [(292993, 0), (59, 292993), (191, 292993)], .pair 3 59 191⟩,
  ⟨61, [(3853313, 0)], .square 3 3853313⟩,
  ⟨67, [(577, 0)], .square 17 577⟩,
  ⟨71, [(449, 0)], .square 3 449⟩,
  ⟨73, [(603457, 0), (53, 603457)], .square 3 53⟩,
  ⟨79, [(449, 0)], .square 3 449⟩,
  ⟨83, [(577, 0)], .square 17 577⟩,
  ⟨89, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨97, [(577, 0)], .square 17 577⟩,
  ⟨103, [(632897, 0)], .square 3 632897⟩,
  ⟨107, [(4801, 0)], .square 7 4801⟩,
  ⟨109, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨113, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨127, [(1207681, 0), (86263, 1207681), (41, 86263)], .pair 7 1207681 41⟩,
  ⟨131, [(449, 0)], .square 3 449⟩,
  ⟨137, [(1601, 0)], .square 3 1601⟩,
  ⟨139, [(1601, 0)], .square 3 1601⟩,
  ⟨151, [(7937, 0)], .square 3 7937⟩,
  ⟨167, [(19009, 0), (5, 19009), (1901, 19009)], .pair 3 5 1901⟩,
  ⟨173, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨193, [(475649, 0)], .square 3 475649⟩,
  ⟨197, [(128321, 0)], .square 3 128321⟩,
  ⟨211, [(16001, 0)], .square 3 16001⟩,
  ⟨223, [(2753, 0)], .square 3 2753⟩,
  ⟨233, [(4289, 0), (5, 4289)], .pair 3 4289 5⟩,
  ⟨239, [(31310849, 0)], .square 5 31310849⟩,
  ⟨241, [(5569, 0), (557, 5569)], .square 3 557⟩,
  ⟨257, [(65537, 0)], .square 3 65537⟩,
  ⟨263, [(57089, 0), (520193, 0)], .pair 3 57089 520193⟩,
  ⟨269, [(335681, 0)], .square 3 335681⟩,
  ⟨271, [(1217, 0), (346433, 0)], .pair 3 1217 346433⟩,
  ⟨277, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨281, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨283, [(3329, 0)], .square 3 3329⟩,
  ⟨307, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨311, [(577, 0)], .square 17 577⟩,
  ⟨313, [(137537, 0)], .square 3 137537⟩,
  ⟨331, [(30977, 0)], .square 3 30977⟩,
  ⟨347, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨349, [(11969, 0)], .square 3 11969⟩,
  ⟨353, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨359, [(273066049, 0)], .square 5 273066049⟩,
  ⟨373, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨379, [(389303617, 0), (7559, 389303617)], .square 3 7559⟩,
  ⟨383, [(7489, 0), (107, 7489)], .square 3 107⟩,
  ⟨389, [(419201, 0)], .square 3 419201⟩,
  ⟨397, [(449, 0)], .square 3 449⟩,
  ⟨419, [(257, 0), (351041, 0)], .pair 3 257 351041⟩,
  ⟨421, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨431, [(577, 0)], .square 17 577⟩,
  ⟨433, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨439, [(328897, 0), (164449, 328897)], .square 5 164449⟩,
  ⟨443, [(25601, 0), (17, 25601)], .square 3 17⟩,
  ⟨449, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨457, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨461, [(29761, 0), (647, 29761)], .square 3 647⟩,
  ⟨463, [(140417, 0)], .square 3 140417⟩,
  ⟨479, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨487, [(17189569, 0), (5, 17189569), (9497, 17189569)], .pair 3 5 9497⟩,
  ⟨491, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨499, [(577, 0)], .square 17 577⟩,
  ⟨503, [(257, 0), (11777, 0)], .pair 3 257 11777⟩,
  ⟨521, [(34369, 0), (5, 34369), (491, 34369)], .pair 3 5 491⟩,
  ⟨523, [(1460033, 0)], .square 3 1460033⟩,
  ⟨547, [(19009, 0), (5, 19009), (1901, 19009)], .pair 3 5 1901⟩,
  ⟨557, [(449, 0)], .square 3 449⟩,
  ⟨563, [(53441, 0)], .square 3 53441⟩,
  ⟨569, [(495041, 0), (82507, 495041), (20627, 82507)], .square 3 20627⟩,
  ⟨577, [(203393, 0), (386689, 0), (109, 203393)], .pair 5 386689 109⟩,
  ⟨587, [(4481, 0)], .square 3 4481⟩,
  ⟨593, [(635969, 0), (5, 635969)], .pair 3 635969 5⟩,
  ⟨599, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨601, [(3457, 0), (13, 3457)], .pair 7 3457 13⟩,
  ⟨613, [(100801, 0), (13, 100801), (3877, 100801)], .pair 7 13 3877⟩,
  ⟨619, [(577, 0)], .square 17 577⟩,
  ⟨631, [(449, 0)], .square 3 449⟩,
  ⟨643, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨647, [(13697, 0)], .square 3 13697⟩,
  ⟨653, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨659, [(1565441, 0)], .square 3 1565441⟩,
  ⟨661, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨673, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨677, [(1601, 0)], .square 3 1601⟩,
  ⟨683, [(449, 0)], .square 3 449⟩,
  ⟨691, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨701, [(2753, 0)], .square 3 2753⟩,
  ⟨719, [(28289, 0), (5, 28289)], .pair 3 28289 5⟩,
  ⟨727, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨733, [(4801, 0)], .square 7 4801⟩,
  ⟨739, [(1601, 0)], .square 3 1601⟩,
  ⟨743, [(449, 0)], .square 3 449⟩,
  ⟨751, [(51137, 0)], .square 3 51137⟩,
  ⟨757, [(1601, 0)], .square 3 1601⟩,
  ⟨761, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨769, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨773, [(1601, 0)], .square 3 1601⟩,
  ⟨797, [(22721, 0), (1458817, 0), (43, 1458817), (11, 43)], .pair 3 22721 11⟩,
  ⟨809, [(577, 0)], .square 17 577⟩,
  ⟨811, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨821, [(3329, 0)], .square 3 3329⟩,
  ⟨823, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨827, [(449, 0)], .square 3 449⟩,
  ⟨853, [(340801, 0), (2213, 340801)], .square 3 2213⟩,
  ⟨857, [(13249, 0)], .square 5 13249⟩,
  ⟨859, [(1601, 0)], .square 3 1601⟩,
  ⟨863, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨877, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨881, [(1269953, 0)], .square 3 1269953⟩,
  ⟨887, [(1093249, 0)], .square 5 1093249⟩,
  ⟨911, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨919, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨929, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨937, [(26497, 0), (13249, 26497)], .square 5 13249⟩,
  ⟨941, [(4072513, 0), (2036257, 4072513), (37, 2036257), (3931, 2036257), (19, 37), (983, 3931), (5, 19)], .pair 3 983 5⟩,
  ⟨947, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨953, [(37889, 0)], .square 3 37889⟩,
  ⟨967, [(19554881, 0), (173, 19554881)], .pair 3 19554881 173⟩,
  ⟨977, [(449, 0)], .square 3 449⟩,
  ⟨997, [(45697, 0), (73, 45697), (313, 45697), (37, 73), (157, 313), (19, 37), (79, 157)], .pair 5 19 79⟩,
  ⟨1009, [(2372737, 0), (67, 2372737), (17, 67)], .square 3 17⟩,
  ⟨1013, [(577, 0)], .square 17 577⟩,
  ⟨1019, [(62401, 0), (41, 62401), (761, 62401)], .pair 3 41 761⟩,
  ⟨1031, [(577, 0)], .square 17 577⟩,
  ⟨1033, [(214849, 0)], .square 5 214849⟩,
  ⟨1039, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1049, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1051, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1061, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1063, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1069, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1087, [(577, 0)], .square 17 577⟩,
  ⟨1091, [(30593, 0), (5099, 30593)], .pair 3 30593 5099⟩,
  ⟨1093, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1097, [(27073, 0), (13537, 27073), (967, 13537)], .square 11 967⟩,
  ⟨1103, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1109, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1117, [(577, 0)], .square 17 577⟩,
  ⟨1123, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1129, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1151, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1153, [(665857, 0)], .square 577 665857⟩,
  ⟨1163, [(12953921, 0), (23, 12953921)], .pair 3 12953921 23⟩,
  ⟨1171, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1187, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1193, [(257, 0), (3137, 0)], .pair 3 257 3137⟩,
  ⟨1229, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1237, [(577, 0)], .square 17 577⟩,
  ⟨1249, [(769, 0), (41729, 0)], .pair 5 769 41729⟩,
  ⟨1259, [(20353, 0), (10177, 20353), (727, 10177)], .pair 7 10177 727⟩,
  ⟨1277, [(577, 0)], .square 17 577⟩,
  ⟨1283, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1289, [(449, 0)], .square 3 449⟩,
  ⟨1291, [(1066049, 0)], .square 3 1066049⟩,
  ⟨1301, [(522881, 0)], .square 3 522881⟩,
  ⟨1307, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1321, [(924929, 0)], .square 3 924929⟩,
  ⟨1327, [(61670977, 0), (30835489, 61670977), (5, 30835489), (440507, 30835489)], .pair 3 5 440507⟩,
  ⟨1373, [(3427777, 0), (17, 3427777)], .square 3 17⟩,
  ⟨1381, [(114113, 0), (11, 114113)], .pair 3 114113 11⟩,
  ⟨1399, [(449, 0)], .square 3 449⟩,
  ⟨1409, [(11969, 0)], .square 3 11969⟩,
  ⟨1423, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1427, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1433, [(3290561, 0)], .square 3 3290561⟩,
  ⟨1439, [(762241, 0), (816961, 0)], .pair 19 762241 816961⟩,
  ⟨1447, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1453, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1459, [(15937, 0), (128257, 0)], .pair 13 15937 128257⟩,
  ⟨1471, [(6529, 0), (5, 6529), (653, 6529)], .pair 3 5 653⟩,
  ⟨1483, [(4669697, 0), (11, 4669697)], .pair 3 4669697 11⟩,
  ⟨1487, [(5953, 0), (229, 5953), (5, 229), (23, 229)], .pair 3 5 23⟩,
  ⟨1499, [(577, 0)], .square 17 577⟩,
  ⟨1511, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1523, [(14657, 0), (349, 14657)], .square 5 349⟩,
  ⟨1531, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1543, [(2753, 0)], .square 3 2753⟩,
  ⟨1549, [(2918273, 0), (486379, 2918273), (5, 486379)], .pair 3 2918273 5⟩,
  ⟨1553, [(257, 0), (186113, 0)], .pair 3 257 186113⟩,
  ⟨1567, [(843517057, 0), (103, 843517057), (4094743, 843517057), (13, 103), (511843, 4094743), (41, 511843)], .pair 7 13 41⟩,
  ⟨1571, [(22721, 0), (661889, 0)], .pair 3 22721 661889⟩,
  ⟨1579, [(1217, 0), (1409, 0)], .pair 3 1217 1409⟩,
  ⟨1583, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1597, [(11969, 0)], .square 3 11969⟩,
  ⟨1601, [(9281, 0), (388481, 0)], .pair 3 9281 388481⟩,
  ⟨1609, [(257, 0), (6166913, 0)], .pair 3 257 6166913⟩,
  ⟨1613, [(10433, 0), (47, 10433)], .pair 3 10433 47⟩,
  ⟨1619, [(21569, 0), (5, 21569)], .pair 3 21569 5⟩,
  ⟨1627, [(9194881, 0), (16361, 9194881)], .square 3 16361⟩,
  ⟨1637, [(257, 0), (9857, 0)], .pair 3 257 9857⟩,
  ⟨1657, [(17110337, 0), (307, 17110337)], .pair 7 17110337 307⟩,
  ⟨1663, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1667, [(8641, 0), (29, 8641), (149, 8641)], .pair 3 29 149⟩,
  ⟨1669, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1693, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1697, [(20929, 0), (13, 20929)], .pair 7 20929 13⟩,
  ⟨1699, [(200257, 0), (100129, 200257), (17, 100129)], .square 3 17⟩,
  ⟨1709, [(9601, 0), (4801, 9601)], .square 7 4801⟩,
  ⟨1723, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1741, [(7937, 0)], .square 3 7937⟩,
  ⟨1753, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1759, [(449, 0)], .square 3 449⟩,
  ⟨1777, [(10177, 0), (238657, 0)], .pair 7 10177 238657⟩,
  ⟨1783, [(769, 0), (205633, 0)], .pair 11 769 205633⟩,
  ⟨1787, [(444929, 0), (3400193, 0)], .pair 3 444929 3400193⟩,
  ⟨1789, [(25793, 0)], .square 3 25793⟩,
  ⟨1811, [(7937, 0)], .square 3 7937⟩,
  ⟨1831, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1867, [(449, 0)], .square 3 449⟩,
  ⟨1873, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1877, [(577, 0)], .square 17 577⟩,
  ⟨1889, [(14187713, 0), (2364619, 14187713), (5, 2364619)], .pair 3 14187713 5⟩,
  ⟨1901, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1913, [(135038273, 0), (3215197, 135038273)], .pair 7 135038273 3215197⟩,
  ⟨1931, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1933, [(577, 0)], .square 17 577⟩,
  ⟨1949, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨1951, [(449, 0)], .square 3 449⟩,
  ⟨1973, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1993, [(2940097, 0)], .square 7 2940097⟩,
  ⟨1997, [(577, 0)], .square 17 577⟩,
  ⟨1999, [(449, 0)], .square 3 449⟩,
  ⟨2003, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨2011, [(449, 0)], .square 3 449⟩,
  ⟨2017, [(4481, 0)], .square 3 4481⟩,
  ⟨2029, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨2063, [(449, 0)], .square 3 449⟩,
  ⟨2081, [(1217, 0), (29, 1217)], .pair 3 1217 29⟩,
  ⟨2083, [(3266113, 0), (1633057, 3266113), (1741, 1633057)], .pair 67 1633057 1741⟩,
  ⟨2089, [(8641, 0), (29, 8641), (149, 8641)], .pair 3 29 149⟩,
  ⟨2099, [(49921, 0), (109, 49921), (229, 49921)], .pair 5 109 229⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates32_checked :
    certificates32.all (checkCertificate primeBank 32) = true := by decide

/-- Excluded values of the repeated prime for e = 32 modulo 64. -/
def excludedPrimes : List ℕ := certificates32.map Certificate.z

set_option maxRecDepth 8192 in
theorem excludedPrimes_count : excludedPrimes.length = 240 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem excludedPrimes_nodup : excludedPrimes.Nodup := by decide

theorem excludes_of_mem {n a z e : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hz : z ∈ excludedPrimes) : False := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact false_of_checked_certificate primeBank_sound h
    ((List.all_eq_true.mp certificates32_checked) c hc)

/-- Remaining primes in [7, 2100) for e = 32 modulo 64. -/
def remainingPrimes : List ℕ := [
  41, 53, 59, 101, 149, 157, 163, 179, 181, 191, 199, 227,
  229, 251, 293, 317, 337, 367, 401, 409, 467, 509, 541, 571,
  607, 617, 641, 709, 787, 829, 839, 883, 907, 971, 983, 991,
  1021, 1181, 1201, 1213, 1217, 1223, 1231, 1279, 1297, 1303, 1319, 1361,
  1367, 1429, 1451, 1481, 1489, 1493, 1559, 1607, 1621, 1721, 1733, 1747,
  1801, 1823, 1847, 1861, 1871, 1879, 1907, 1979, 1987, 2027, 2039, 2053,
  2069, 2087
]

set_option maxRecDepth 8192 in
theorem remainingPrimes_count : remainingPrimes.length = 74 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem coverage32_checked :
    (List.range' 7 2093).all (candidateCovered excludedPrimes remainingPrimes) = true := by decide

theorem mem_remaining_of_balance {n a z e : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100) :
    z ∈ remainingPrimes :=
  mem_of_coverage coverage32_checked hp hlo hhi (fun hz => excludes_of_mem h hz)


private def certificates64 : List Certificate := [
  ⟨7, [(35969, 0), (5, 35969)], .pair 3 35969 5⟩,
  ⟨13, [(3230593, 0), (1259, 3230593)], .square 3 1259⟩,
  ⟨17, [(769, 0), (138497, 0), (5, 769)], .pair 3 138497 5⟩,
  ⟨19, [(36097, 0), (18049, 36097)], .square 5 18049⟩,
  ⟨29, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨31, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨41, [(120577, 0), (60289, 120577), (6029, 60289)], .square 3 6029⟩,
  ⟨43, [(178061441, 0)], .square 13 178061441⟩,
  ⟨47, [(634241, 0), (15101, 634241)], .square 3 15101⟩,
  ⟨53, [(72577, 0), (11, 72577), (3299, 72577)], .pair 3 11 3299⟩,
  ⟨59, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨61, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨67, [(30977, 0)], .square 3 30977⟩,
  ⟨71, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨73, [(20353, 0), (10177, 20353), (727, 10177)], .pair 7 10177 727⟩,
  ⟨79, [(257, 0), (19841, 0)], .pair 3 257 19841⟩,
  ⟨83, [(4481, 0)], .square 3 4481⟩,
  ⟨89, [(257, 0), (211073, 0)], .pair 3 257 211073⟩,
  ⟨97, [(205441, 0), (139, 205441), (739, 205441)], .pair 5 139 739⟩,
  ⟨101, [(77165953, 0), (2030683, 77165953), (17, 2030683)], .square 3 17⟩,
  ⟨103, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨107, [(37889, 0)], .square 3 37889⟩,
  ⟨109, [(4375937, 0), (2423, 4375937)], .pair 3 4375937 2423⟩,
  ⟨113, [(257, 0), (181518977, 0)], .pair 3 257 181518977⟩,
  ⟨131, [(7297, 0), (89, 7297)], .square 3 89⟩,
  ⟨137, [(89358209, 0)], .square 3 89358209⟩,
  ⟨139, [(257, 0), (2576641, 0), (293, 2576641)], .pair 3 257 293⟩,
  ⟨149, [(284561281, 0), (29, 284561281), (4906229, 284561281)], .pair 3 29 4906229⟩,
  ⟨151, [(105601, 0), (397, 105601), (199, 397)], .square 5 199⟩,
  ⟨157, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨163, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨167, [(1409, 0), (107777, 0)], .pair 3 1409 107777⟩,
  ⟨173, [(257, 0), (1120001, 0)], .pair 3 257 1120001⟩,
  ⟨179, [(51713, 0)], .square 3 51713⟩,
  ⟨181, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨191, [(9807617, 0), (1634603, 9807617)], .pair 3 9807617 1634603⟩,
  ⟨193, [(11070593, 0)], .square 3 11070593⟩,
  ⟨197, [(299137, 0), (23, 299137), (929, 299137)], .pair 3 23 929⟩,
  ⟨199, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨223, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨227, [(16244609, 0), (5, 16244609)], .pair 3 16244609 5⟩,
  ⟨229, [(676931201, 0)], .square 3 676931201⟩,
  ⟨233, [(13441, 0), (11, 13441), (47, 13441)], .pair 3 11 47⟩,
  ⟨239, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨241, [(18049, 0)], .square 5 18049⟩,
  ⟨257, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨271, [(991873, 0), (38149, 991873)], .square 5 38149⟩,
  ⟨277, [(49497089, 0), (5, 49497089)], .pair 3 49497089 5⟩,
  ⟨281, [(13441, 0), (11, 13441), (47, 13441)], .pair 3 11 47⟩,
  ⟨283, [(257, 0), (40577, 0)], .pair 3 257 40577⟩,
  ⟨293, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨307, [(492673, 0), (13, 492673)], .pair 7 492673 13⟩,
  ⟨311, [(12866561, 0)], .square 3 12866561⟩,
  ⟨313, [(11393, 0)], .square 3 11393⟩,
  ⟨317, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨331, [(3329, 0)], .square 3 3329⟩,
  ⟨337, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨347, [(769, 0), (2689, 0)], .pair 5 769 2689⟩,
  ⟨349, [(1868033, 0), (563, 1868033)], .pair 3 1868033 563⟩,
  ⟨359, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨367, [(490241, 0), (81707, 490241)], .pair 3 490241 81707⟩,
  ⟨373, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨379, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨383, [(143873, 0)], .square 3 143873⟩,
  ⟨397, [(641, 0), (12587009, 0)], .pair 3 641 12587009⟩,
  ⟨401, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨409, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨431, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨433, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨439, [(34594561, 0)], .square 4159 34594561⟩,
  ⟨449, [(264378113, 0)], .square 3 264378113⟩,
  ⟨457, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨461, [(3329, 0)], .square 3 3329⟩,
  ⟨467, [(212311553, 0), (13, 212311553)], .pair 7 212311553 13⟩,
  ⟨479, [(6894337, 0)], .square 11 6894337⟩,
  ⟨491, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨503, [(4481, 0)], .square 3 4481⟩,
  ⟨509, [(143873, 0)], .square 3 143873⟩,
  ⟨523, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨541, [(23041, 0), (41, 23041), (281, 23041)], .pair 3 41 281⟩,
  ⟨557, [(641, 0), (10702721, 0)], .pair 3 641 10702721⟩,
  ⟨563, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨569, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨571, [(7576321, 0), (17, 7576321)], .square 3 17⟩,
  ⟨577, [(47622401, 0)], .square 3 47622401⟩,
  ⟨593, [(257, 0), (41131009, 0), (5, 41131009)], .pair 3 257 5⟩,
  ⟨599, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨601, [(55681, 0), (11, 55681), (2531, 55681)], .pair 3 11 2531⟩,
  ⟨607, [(53347201, 0), (258967, 53347201), (32371, 258967), (8093, 32371), (71, 8093)], .square 3 71⟩,
  ⟨613, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨617, [(28289, 0), (5, 28289)], .pair 3 28289 5⟩,
  ⟨619, [(23041, 0), (86847361, 0), (41, 23041)], .pair 7 86847361 41⟩,
  ⟨631, [(14593, 0), (7297, 14593), (89, 7297)], .square 3 89⟩,
  ⟨647, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨653, [(33787777, 0), (276949, 33787777)], .square 5 276949⟩,
  ⟨673, [(769, 0), (102913, 0)], .pair 7 769 102913⟩,
  ⟨683, [(641, 0), (53633, 0)], .pair 3 641 53633⟩,
  ⟨691, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨701, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨709, [(769, 0), (31489, 0)], .pair 5 769 31489⟩,
  ⟨719, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨739, [(12653057, 0), (112047233, 0)], .pair 3 12653057 112047233⟩,
  ⟨743, [(119297, 0), (59, 119297)], .pair 3 119297 59⟩,
  ⟨751, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨757, [(641, 0), (52360193, 0)], .pair 3 641 52360193⟩,
  ⟨761, [(7937, 0)], .square 3 7937⟩,
  ⟨769, [(45953, 0)], .square 3 45953⟩,
  ⟨787, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨797, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨809, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨821, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨823, [(383489, 0)], .square 3 383489⟩,
  ⟨829, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨839, [(259841, 0), (11, 259841)], .pair 3 259841 11⟩,
  ⟨853, [(366103553, 0), (61017259, 366103553), (5, 61017259)], .pair 3 366103553 5⟩,
  ⟨859, [(13697, 0)], .square 3 13697⟩,
  ⟨877, [(1409, 0), (4452737, 0)], .pair 3 1409 4452737⟩,
  ⟨881, [(67861249, 0)], .square 5 67861249⟩,
  ⟨887, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨929, [(37889, 0)], .square 3 37889⟩,
  ⟨937, [(8498177, 0)], .square 3 8498177⟩,
  ⟨941, [(3457, 0), (13, 3457)], .pair 7 3457 13⟩,
  ⟨947, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨967, [(257, 0), (5927681, 0)], .pair 3 257 5927681⟩,
  ⟨971, [(30409217, 0)], .square 3 30409217⟩,
  ⟨977, [(1109249, 0)], .square 3 1109249⟩,
  ⟨983, [(43649, 0)], .square 3 43649⟩,
  ⟨991, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨997, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1009, [(1012481, 0)], .square 3 1012481⟩,
  ⟨1013, [(171149057, 0)], .square 3 171149057⟩,
  ⟨1019, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1031, [(9601, 0), (4801, 9601)], .square 7 4801⟩,
  ⟨1039, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1049, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1051, [(522113, 0), (173, 522113)], .pair 3 522113 173⟩,
  ⟨1061, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1087, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1091, [(12127873, 0), (777584257, 0)], .pair 11 12127873 777584257⟩,
  ⟨1093, [(1409, 0), (5, 1409)], .pair 3 1409 5⟩,
  ⟨1097, [(13697, 0)], .square 3 13697⟩,
  ⟨1103, [(4376833, 0), (102126593, 0), (11, 4376833)], .pair 3 102126593 11⟩,
  ⟨1109, [(278987521, 0)], .square 11 278987521⟩,
  ⟨1117, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1123, [(7937, 0)], .square 3 7937⟩,
  ⟨1129, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1151, [(166657, 0), (8129921, 0), (23, 166657)], .pair 3 8129921 23⟩,
  ⟨1153, [(54724993, 0), (27362497, 54724993), (41, 27362497), (113, 27362497)], .pair 3 41 113⟩,
  ⟨1163, [(16001, 0)], .square 3 16001⟩,
  ⟨1171, [(257, 0), (36353, 0)], .pair 3 257 36353⟩,
  ⟨1181, [(257, 0), (2484353, 0)], .pair 3 257 2484353⟩,
  ⟨1187, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1193, [(57601, 0), (83, 57601), (347, 57601)], .pair 3 83 347⟩,
  ⟨1201, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨1213, [(11393, 0)], .square 3 11393⟩,
  ⟨1223, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1229, [(13313, 0), (17921, 0)], .pair 3 13313 17921⟩,
  ⟨1231, [(1409, 0), (424178561, 0)], .pair 3 1409 424178561⟩,
  ⟨1249, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1259, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1277, [(449153, 0)], .square 3 449153⟩,
  ⟨1279, [(7937, 0)], .square 3 7937⟩,
  ⟨1283, [(108161, 0)], .square 3 108161⟩,
  ⟨1297, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1301, [(36097, 0), (18049, 36097)], .square 5 18049⟩,
  ⟨1303, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1307, [(421127297, 0)], .square 3 421127297⟩,
  ⟨1321, [(658302209, 0)], .square 3 658302209⟩,
  ⟨1327, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1373, [(4481, 0)], .square 3 4481⟩,
  ⟨1381, [(6529, 0), (5, 6529), (653, 6529)], .pair 3 5 653⟩,
  ⟨1399, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1409, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1427, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1429, [(257, 0), (524801, 0)], .pair 3 257 524801⟩,
  ⟨1451, [(3232769, 0), (5, 3232769)], .pair 3 3232769 5⟩,
  ⟨1453, [(616321, 0)], .square 7 616321⟩,
  ⟨1459, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1481, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1483, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1489, [(769, 0), (29820289, 0)], .pair 5 769 29820289⟩,
  ⟨1493, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1511, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1523, [(23247233, 0)], .square 3 23247233⟩,
  ⟨1531, [(13697, 0)], .square 3 13697⟩,
  ⟨1543, [(769, 0), (52609, 0)], .pair 5 769 52609⟩,
  ⟨1559, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1567, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1571, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1579, [(3072001, 0), (17, 3072001)], .square 3 17⟩,
  ⟨1583, [(1286657, 0)], .square 3 1286657⟩,
  ⟨1597, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1601, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1607, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1609, [(18049, 0)], .square 5 18049⟩,
  ⟨1613, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1619, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1621, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1627, [(769, 0), (70529, 0)], .pair 5 769 70529⟩,
  ⟨1637, [(255617, 0)], .square 3 255617⟩,
  ⟨1663, [(769, 0), (23297, 0)], .pair 11 769 23297⟩,
  ⟨1693, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1697, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1699, [(257, 0), (17921, 0)], .pair 3 257 17921⟩,
  ⟨1709, [(1450753, 0), (29, 1450753), (25013, 1450753)], .pair 3 29 25013⟩,
  ⟨1723, [(381697, 0), (29669377, 0)], .pair 29 381697 29669377⟩,
  ⟨1733, [(15361, 0), (7681, 15361), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨1741, [(257, 0), (2079617, 0)], .pair 3 257 2079617⟩,
  ⟨1747, [(257, 0), (9857, 0)], .pair 3 257 9857⟩,
  ⟨1753, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1777, [(19073, 0)], .square 17 19073⟩,
  ⟨1787, [(163531649, 0)], .square 5 163531649⟩,
  ⟨1789, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1801, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1811, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1823, [(769, 0), (4326401, 0), (5, 769)], .pair 3 4326401 5⟩,
  ⟨1847, [(3657217, 0), (1828609, 3657217), (5, 1828609), (173, 1828609)], .pair 3 5 173⟩,
  ⟨1861, [(257, 0), (641, 0)], .pair 3 257 641⟩,
  ⟨1867, [(20353, 0), (10177, 20353), (727, 10177)], .pair 7 10177 727⟩,
  ⟨1871, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1873, [(234511873, 0), (117255937, 234511873), (58627969, 117255937), (5, 58627969), (173, 58627969)], .pair 3 5 173⟩,
  ⟨1877, [(742913, 0)], .square 3 742913⟩,
  ⟨1879, [(19073, 0)], .square 17 19073⟩,
  ⟨1901, [(103681, 0), (47, 103681), (1103, 103681)], .pair 3 47 1103⟩,
  ⟨1907, [(947479297, 0), (10079567, 947479297)], .square 3 10079567⟩,
  ⟨1913, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1933, [(134401, 0), (17, 134401)], .square 3 17⟩,
  ⟨1973, [(9857, 0), (38273, 0)], .pair 3 9857 38273⟩,
  ⟨1987, [(769, 0), (2689, 0)], .pair 5 769 2689⟩,
  ⟨1993, [(1804801, 0), (902401, 1804801), (451201, 902401), (225601, 451201), (13, 225601), (8677, 225601), (4339, 8677)], .pair 7 13 4339⟩,
  ⟨1997, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1999, [(257, 0), (1409, 0)], .pair 3 257 1409⟩,
  ⟨2003, [(964097, 0)], .square 3 964097⟩,
  ⟨2011, [(68993, 0)], .square 3 68993⟩,
  ⟨2017, [(15644417, 0), (2607403, 15644417), (71, 2607403)], .square 3 71⟩,
  ⟨2027, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨2039, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨2053, [(14081, 0), (2347, 14081), (587, 2347)], .pair 3 14081 587⟩,
  ⟨2063, [(35969, 0), (117889, 0)], .pair 5 35969 117889⟩,
  ⟨2069, [(257, 0), (41729, 0)], .pair 3 257 41729⟩,
  ⟨2081, [(257, 0), (885456769, 0), (43, 257)], .pair 11 885456769 43⟩,
  ⟨2083, [(312741761, 0), (149, 312741761)], .pair 3 312741761 149⟩,
  ⟨2087, [(257, 0), (85889, 0)], .pair 3 257 85889⟩,
  ⟨2089, [(4481, 0)], .square 3 4481⟩,
  ⟨2099, [(3457, 0), (13, 3457)], .pair 7 3457 13⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates64_checked :
    certificates64.all (checkCertificate primeBank 64) = true := by decide

/-- Excluded values of the repeated prime for e = 64 modulo 128. -/
def excludedPrimes64 : List ℕ := certificates64.map Certificate.z

set_option maxRecDepth 8192 in
theorem excludedPrimes64_count : excludedPrimes64.length = 245 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem excludedPrimes64_nodup : excludedPrimes64.Nodup := by decide

theorem excludes64_of_mem {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a z e P) (hz : z ∈ excludedPrimes64) : False := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact false_of_checked_certificate primeBank_sound h
    ((List.all_eq_true.mp certificates64_checked) c hc)

/-- Remaining primes in [7, 2100) for e = 64 modulo 128. -/
def remainingPrimes64 : List ℕ := [
  11, 23, 37, 127, 211, 251, 263, 269, 353, 389, 419, 421,
  443, 463, 487, 499, 521, 547, 587, 641, 643, 659, 661, 677,
  727, 733, 773, 811, 827, 857, 863, 883, 907, 911, 919, 953,
  1021, 1033, 1063, 1069, 1217, 1237, 1289, 1291, 1319, 1361, 1367, 1423,
  1433, 1439, 1447, 1471, 1487, 1499, 1549, 1553, 1657, 1667, 1669, 1721,
  1759, 1783, 1831, 1889, 1931, 1949, 1951, 1979, 2029
]

set_option maxRecDepth 8192 in
theorem remainingPrimes64_count : remainingPrimes64.length = 69 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem coverage64_checked :
    (List.range' 7 2093).all (candidateCovered excludedPrimes64 remainingPrimes64) = true := by decide

theorem mem_remaining64_of_balance {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100) :
    z ∈ remainingPrimes64 :=
  mem_of_coverage coverage64_checked hp hlo hhi (fun hz => excludes64_of_mem h hz)


private def certificates128 : List Certificate := [
  ⟨7, [(257, 0), (197231873, 0)], .pair 3 257 197231873⟩,
  ⟨11, [(15361, 0), (7681, 15361), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨13, [(96769, 0), (5, 96769), (9677, 96769)], .pair 3 5 9677⟩,
  ⟨17, [(3329, 0)], .square 3 3329⟩,
  ⟨19, [(257, 0), (136816129, 0), (43, 257)], .pair 11 136816129 43⟩,
  ⟨29, [(10753, 0), (18669569, 0), (19, 10753)], .pair 5 18669569 19⟩,
  ⟨37, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨41, [(257, 0), (838913, 0)], .pair 3 257 838913⟩,
  ⟨43, [(257, 0), (23297, 0)], .pair 3 257 23297⟩,
  ⟨47, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨53, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨67, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨71, [(7937, 0)], .square 3 7937⟩,
  ⟨79, [(32257, 0)], .square 127 32257⟩,
  ⟨83, [(3291137, 0)], .square 3 3291137⟩,
  ⟨89, [(19457, 0)], .square 3 19457⟩,
  ⟨97, [(1429249, 0)], .square 5 1429249⟩,
  ⟨101, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨103, [(257, 0), (10890497, 0)], .pair 3 257 10890497⟩,
  ⟨107, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨109, [(3329, 0)], .square 3 3329⟩,
  ⟨127, [(8498177, 0)], .square 3 8498177⟩,
  ⟨131, [(257, 0), (23297, 0)], .pair 3 257 23297⟩,
  ⟨137, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨139, [(14285057, 0), (141061889, 0)], .pair 3 14285057 141061889⟩,
  ⟨149, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨151, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨157, [(10531841, 0), (53, 10531841)], .square 3 53⟩,
  ⟨163, [(257, 0), (7264513, 0), (479, 7264513)], .pair 3 257 479⟩,
  ⟨167, [(257, 0), (43042561, 0), (887, 43042561)], .pair 3 257 887⟩,
  ⟨173, [(153089, 0)], .square 3 153089⟩,
  ⟨179, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨181, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨191, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨193, [(41729, 0), (5, 41729)], .pair 3 41729 5⟩,
  ⟨197, [(67073, 0), (1597, 67073), (17, 1597)], .square 3 17⟩,
  ⟨227, [(36353, 0), (83, 36353)], .pair 3 36353 83⟩,
  ⟨229, [(257, 0), (9473, 0)], .pair 3 257 9473⟩,
  ⟨233, [(3329, 0)], .square 3 3329⟩,
  ⟨239, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨251, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨257, [(7681, 0), (19978241, 0), (23, 7681)], .pair 3 19978241 23⟩,
  ⟨263, [(257, 0), (14507777, 0)], .pair 3 257 14507777⟩,
  ⟨269, [(59879681, 0)], .square 3 59879681⟩,
  ⟨271, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨277, [(7937, 0)], .square 3 7937⟩,
  ⟨281, [(257, 0), (22273, 0)], .pair 43 257 22273⟩,
  ⟨293, [(571406081, 0), (29, 571406081)], .pair 3 571406081 29⟩,
  ⟨311, [(257, 0), (76289, 0)], .pair 3 257 76289⟩,
  ⟨313, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨317, [(10753, 0), (14081, 0), (19, 10753), (5, 19)], .pair 3 14081 5⟩,
  ⟨331, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨337, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨347, [(257, 0), (11777, 0)], .pair 3 257 11777⟩,
  ⟨349, [(769, 0), (31489, 0)], .pair 5 769 31489⟩,
  ⟨353, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨359, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨367, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨373, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨379, [(13524481, 0), (419, 13524481), (16139, 13524481)], .pair 3 419 16139⟩,
  ⟨383, [(257, 0), (349878017, 0)], .pair 3 257 349878017⟩,
  ⟨389, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨397, [(2940673, 0), (349, 2940673)], .square 5 349⟩,
  ⟨409, [(257, 0), (14081, 0)], .pair 3 257 14081⟩,
  ⟨421, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨431, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨439, [(257, 0), (17921, 0)], .pair 3 257 17921⟩,
  ⟨443, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨449, [(168255233, 0)], .square 3 168255233⟩,
  ⟨457, [(116165377, 0)], .square 7 116165377⟩,
  ⟨461, [(257, 0), (476929, 0), (5, 476929)], .pair 3 257 5⟩,
  ⟨463, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨467, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨479, [(2474497, 0)], .square 13 2474497⟩,
  ⟨487, [(257, 0), (31489, 0), (5, 31489)], .pair 3 257 5⟩,
  ⟨503, [(769, 0), (129793, 0)], .pair 7 769 129793⟩,
  ⟨509, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨521, [(1687297, 0), (843649, 1687297)], .square 5 843649⟩,
  ⟨523, [(3068929, 0), (5, 3068929), (306893, 3068929)], .pair 3 5 306893⟩,
  ⟨541, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨547, [(257, 0), (5472769, 0), (5, 5472769)], .pair 3 257 5⟩,
  ⟨557, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨563, [(769, 0), (172801, 0)], .pair 7 769 172801⟩,
  ⟨569, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨577, [(257, 0), (161281, 0), (43, 257)], .pair 11 161281 43⟩,
  ⟨593, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨599, [(665857, 0)], .square 577 665857⟩,
  ⟨601, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨607, [(22467073, 0), (45288193, 0)], .pair 7 22467073 45288193⟩,
  ⟨613, [(796673, 0)], .square 23 796673⟩,
  ⟨617, [(15053057, 0)], .square 3 15053057⟩,
  ⟨619, [(257, 0), (193793, 0)], .pair 3 257 193793⟩,
  ⟨631, [(769, 0), (13313, 0)], .pair 7 769 13313⟩,
  ⟨641, [(3329, 0)], .square 3 3329⟩,
  ⟨643, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨647, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨653, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨659, [(769, 0), (96769, 0)], .pair 5 769 96769⟩,
  ⟨661, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨673, [(63817729, 0), (5, 63817729), (41, 63817729)], .pair 3 5 41⟩,
  ⟨677, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨683, [(169582337, 0)], .square 3 169582337⟩,
  ⟨691, [(257, 0), (126019841, 0)], .pair 3 257 126019841⟩,
  ⟨701, [(224513, 0)], .square 3 224513⟩,
  ⟨709, [(77569, 0), (7757, 77569)], .square 3 7757⟩,
  ⟨727, [(175361, 0), (11, 175361)], .pair 3 175361 11⟩,
  ⟨733, [(3329, 0)], .square 3 3329⟩,
  ⟨739, [(18433, 0), (709, 18433), (71, 709)], .square 3 71⟩,
  ⟨743, [(257, 0), (13313, 0)], .pair 3 257 13313⟩,
  ⟨751, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨757, [(3329, 0)], .square 3 3329⟩,
  ⟨761, [(61441, 0), (991, 61441)], .pair 31 61441 991⟩,
  ⟨769, [(481427201, 0), (29, 481427201)], .pair 3 481427201 29⟩,
  ⟨797, [(6568193, 0), (199, 6568193)], .square 5 199⟩,
  ⟨809, [(253206017, 0)], .square 3 253206017⟩,
  ⟨811, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨823, [(17921, 0), (29, 17921)], .pair 3 17921 29⟩,
  ⟨827, [(257, 0), (125612033, 0)], .pair 3 257 125612033⟩,
  ⟨853, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨857, [(37889, 0)], .square 3 37889⟩,
  ⟨859, [(19457, 0)], .square 3 19457⟩,
  ⟨863, [(3329, 0)], .square 3 3329⟩,
  ⟨877, [(257, 0), (259841, 0)], .pair 3 257 259841⟩,
  ⟨881, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨883, [(11421953, 0)], .square 3 11421953⟩,
  ⟨887, [(769, 0), (425473, 0)], .pair 7 769 425473⟩,
  ⟨907, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨911, [(14593, 0), (7297, 14593), (89, 7297)], .square 3 89⟩,
  ⟨919, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨929, [(170497, 0), (163, 170497), (523, 170497), (41, 163), (131, 523)], .pair 3 41 131⟩,
  ⟨937, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨941, [(3329, 0)], .square 3 3329⟩,
  ⟨947, [(5241857, 0), (873643, 5241857), (5903, 873643)], .square 3 5903⟩,
  ⟨953, [(257, 0), (12289, 0), (5, 12289)], .pair 3 257 5⟩,
  ⟨967, [(45569, 0)], .square 7 45569⟩,
  ⟨971, [(583062017, 0), (11, 583062017)], .pair 3 583062017 11⟩,
  ⟨977, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨983, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨991, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1009, [(269866241, 0)], .square 3 269866241⟩,
  ⟨1021, [(3329, 0)], .square 3 3329⟩,
  ⟨1031, [(3329, 0)], .square 3 3329⟩,
  ⟨1033, [(257, 0), (616961, 0)], .pair 3 257 616961⟩,
  ⟨1039, [(319434497, 0)], .square 3 319434497⟩,
  ⟨1049, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1051, [(19457, 0)], .square 3 19457⟩,
  ⟨1061, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1063, [(3329, 0)], .square 3 3329⟩,
  ⟨1069, [(113921, 0)], .square 3 113921⟩,
  ⟨1087, [(70913, 0), (53, 70913)], .square 3 53⟩,
  ⟨1091, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1093, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1097, [(125441, 0)], .square 3 125441⟩,
  ⟨1103, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1117, [(166657, 0), (23, 166657), (3623, 166657)], .pair 3 23 3623⟩,
  ⟨1123, [(13313, 0), (317, 13313)], .pair 3 13313 317⟩,
  ⟨1129, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1151, [(36097, 0), (18049, 36097)], .square 5 18049⟩,
  ⟨1153, [(257, 0), (114689, 0)], .pair 3 257 114689⟩,
  ⟨1193, [(76801, 0), (3491, 76801)], .square 3 3491⟩,
  ⟨1217, [(769, 0), (303617, 0)], .pair 7 769 303617⟩,
  ⟨1223, [(70913, 0), (365886977, 0)], .pair 3 70913 365886977⟩,
  ⟨1229, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1231, [(257, 0), (9275393, 0)], .pair 3 257 9275393⟩,
  ⟨1237, [(769, 0), (484609, 0)], .pair 5 769 484609⟩,
  ⟨1277, [(3747329, 0)], .square 3 3747329⟩,
  ⟨1279, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1289, [(1659649, 0)], .square 5 1659649⟩,
  ⟨1291, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1297, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1303, [(369409, 0), (17, 369409)], .square 3 17⟩,
  ⟨1319, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1327, [(5360129, 0)], .square 3 5360129⟩,
  ⟨1361, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1367, [(2162177, 0)], .square 3 2162177⟩,
  ⟨1373, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1381, [(257, 0), (12289, 0), (5, 12289)], .pair 3 257 5⟩,
  ⟨1399, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1409, [(3329, 0)], .square 3 3329⟩,
  ⟨1423, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1427, [(769, 0), (8440321, 0)], .pair 11 769 8440321⟩,
  ⟨1433, [(30977, 0)], .square 3 30977⟩,
  ⟨1439, [(257, 0), (23297, 0)], .pair 3 257 23297⟩,
  ⟨1451, [(1904129, 0)], .square 3 1904129⟩,
  ⟨1453, [(9473, 0), (1579, 9473), (5, 1579)], .pair 3 9473 5⟩,
  ⟨1459, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1471, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1481, [(699649, 0)], .square 5 699649⟩,
  ⟨1483, [(176129, 0)], .square 3 176129⟩,
  ⟨1487, [(257, 0), (146751233, 0)], .pair 3 257 146751233⟩,
  ⟨1489, [(257, 0), (13490689, 0), (5, 13490689)], .pair 3 257 5⟩,
  ⟨1499, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1523, [(1876481, 0)], .square 3 1876481⟩,
  ⟨1531, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1543, [(79873, 0), (39937, 79873), (19, 39937), (1051, 39937), (5, 19), (263, 1051)], .pair 3 5 263⟩,
  ⟨1549, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1567, [(58229761, 0), (109, 58229761), (131, 58229761)], .pair 11 109 131⟩,
  ⟨1571, [(113921, 0)], .square 3 113921⟩,
  ⟨1579, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1583, [(257, 0), (84737, 0)], .pair 3 257 84737⟩,
  ⟨1597, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1601, [(17921, 0), (1403393, 0)], .pair 3 17921 1403393⟩,
  ⟨1607, [(3329, 0)], .square 3 3329⟩,
  ⟨1609, [(143597057, 0), (11, 143597057)], .pair 3 143597057 11⟩,
  ⟨1613, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1619, [(257, 0), (18774529, 0), (5, 18774529)], .pair 3 257 5⟩,
  ⟨1621, [(59259649, 0)], .square 5 59259649⟩,
  ⟨1627, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1637, [(3329, 0)], .square 3 3329⟩,
  ⟨1657, [(769, 0), (1624321, 0)], .pair 7 769 1624321⟩,
  ⟨1667, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1669, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1693, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1697, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1699, [(925248769, 0), (5, 925248769), (29, 925248769)], .pair 3 5 29⟩,
  ⟨1709, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1721, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1723, [(257, 0), (14081, 0)], .pair 3 257 14081⟩,
  ⟨1733, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1741, [(40193, 0)], .square 3 40193⟩,
  ⟨1747, [(326657, 0), (54443, 326657)], .pair 3 326657 54443⟩,
  ⟨1753, [(2869249, 0)], .square 5 2869249⟩,
  ⟨1759, [(257, 0), (12289, 0), (5, 12289)], .pair 3 257 5⟩,
  ⟨1777, [(769, 0), (58369, 0)], .pair 5 769 58369⟩,
  ⟨1783, [(2464513, 0), (2514433, 0)], .pair 13 2464513 2514433⟩,
  ⟨1787, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1789, [(3329, 0)], .square 3 3329⟩,
  ⟨1801, [(4750849, 0)], .square 5 4750849⟩,
  ⟨1811, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1823, [(96769, 0), (231169, 0)], .pair 5 96769 231169⟩,
  ⟨1831, [(18433, 0), (709, 18433), (71, 709)], .square 3 71⟩,
  ⟨1847, [(3329, 0)], .square 3 3329⟩,
  ⟨1871, [(430990337, 0), (1193, 430990337)], .pair 3 430990337 1193⟩,
  ⟨1873, [(257, 0), (769, 0), (43, 257)], .pair 11 769 43⟩,
  ⟨1877, [(257, 0), (77569, 0), (5, 77569)], .pair 3 257 5⟩,
  ⟨1879, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1889, [(27697921, 0), (1978423, 27697921)], .square 7 1978423⟩,
  ⟨1901, [(257, 0), (17921, 0)], .pair 3 257 17921⟩,
  ⟨1907, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1931, [(257, 0), (50177, 0)], .pair 3 257 50177⟩,
  ⟨1933, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1949, [(257, 0), (21302273, 0)], .pair 3 257 21302273⟩,
  ⟨1951, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1973, [(257, 0), (75460097, 0)], .pair 3 257 75460097⟩,
  ⟨1979, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨1987, [(16111873, 0), (8055937, 16111873)], .square 11 8055937⟩,
  ⟨1993, [], .square 257 0⟩,
  ⟨1997, [(1321729, 0), (132173, 1321729)], .square 3 132173⟩,
  ⟨2003, [(138241, 0)], .square 13 138241⟩,
  ⟨2011, [(257, 0), (1577729, 0)], .pair 3 257 1577729⟩,
  ⟨2017, [(356183297, 0)], .square 3 356183297⟩,
  ⟨2027, [(769, 0), (372481, 0)], .pair 11 769 372481⟩,
  ⟨2029, [(257, 0), (43, 257), (11, 43)], .pair 3 257 11⟩,
  ⟨2039, [(96001, 0), (2087, 96001)], .square 3 2087⟩,
  ⟨2053, [(219989249, 0)], .square 3 219989249⟩,
  ⟨2063, [(257, 0), (47740417, 0), (43, 257)], .pair 11 47740417 43⟩,
  ⟨2083, [(257, 0), (36353, 0)], .pair 3 257 36353⟩,
  ⟨2087, [(25601, 0), (17, 25601)], .square 3 17⟩,
  ⟨2089, [(769, 0), (12289, 0)], .pair 5 769 12289⟩,
  ⟨2099, [(3329, 0)], .square 3 3329⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates128_checked :
    certificates128.all (checkCertificate primeBank 128) = true := by decide

/-- Excluded values of the repeated prime for e = 128 modulo 256. -/
def excludedPrimes128 : List ℕ := certificates128.map Certificate.z

set_option maxRecDepth 8192 in
theorem excludedPrimes128_count : excludedPrimes128.length = 260 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem excludedPrimes128_nodup : excludedPrimes128.Nodup := by decide

theorem excludes128_of_mem {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 128 n a z e P) (hz : z ∈ excludedPrimes128) : False := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact false_of_checked_certificate primeBank_sound h
    ((List.all_eq_true.mp certificates128_checked) c hc)

/-- Remaining primes in [7, 2100) for e = 128 modulo 256. -/
def remainingPrimes128 : List ℕ := [
  23, 31, 59, 61, 73, 113, 199, 211, 223, 241, 283, 307,
  401, 419, 433, 491, 499, 571, 587, 719, 773, 787, 821, 829,
  839, 997, 1013, 1019, 1109, 1163, 1171, 1181, 1187, 1201, 1213, 1249,
  1259, 1283, 1301, 1307, 1321, 1429, 1447, 1493, 1511, 1553, 1559, 1663,
  1861, 1867, 1913, 1999, 2069, 2081
]

set_option maxRecDepth 8192 in
theorem remainingPrimes128_count : remainingPrimes128.length = 54 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem coverage128_checked :
    (List.range' 7 2093).all (candidateCovered excludedPrimes128 remainingPrimes128) = true := by decide

theorem mem_remaining128_of_balance {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 128 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100) :
    z ∈ remainingPrimes128 :=
  mem_of_coverage coverage128_checked hp hlo hhi (fun hz => excludes128_of_mem h hz)

/-!
When 3 divides the exponent, the same balance argument applies to z^(3*k) + 1.
The following certificates refine only the candidates that survived the first sieve.
-/

private def extraPrimeBank : List ℕ := [
  101, 179, 227, 241, 283, 311, 367, 751, 827, 1091, 1163, 1229,
  1361, 2113, 2633, 3767, 4211, 4397, 4993, 6571, 7853, 10369, 10657, 11981,
  17839, 21121, 21313, 23813, 24001, 43969, 53569, 60961, 64513, 78721, 84551, 86351,
  88321, 91009, 106787, 107137, 119809, 121921, 143779, 174721, 177409, 192961, 206069, 215459,
  264961, 278017, 336769, 365377, 389761, 484417, 496897, 528001, 551233, 578689, 581377, 668737,
  779521, 786937, 839809, 1100161, 2349313, 2818561, 3045697, 3425281, 3667201, 3730561, 3867649, 3967489,
  4272001, 4387969, 4740097, 4872269, 4999681, 5863331, 6104641, 6183361, 7363009, 8116993, 8258689, 11952001,
  14726017, 17300429, 22684609, 26118529, 33871969, 45369217, 48722689, 61638529, 67743937, 77645569, 114892801, 128993281,
  137250049, 150392833, 173004289, 206670337, 222499393, 327265921, 327780097, 373426177, 412801729, 507254977, 637007233, 901685761
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7000000 in
private theorem extraPrimeBank_sound : ∀ p ∈ extraPrimeBank, p.Prime := by
  unfold extraPrimeBank
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private def refinedBank : List ℕ := extraPrimeBank ++ primeBank

private theorem refinedBank_sound : ∀ p ∈ refinedBank, p.Prime := by
  intro p hp
  rcases List.mem_append.mp hp with he | he
  · exact extraPrimeBank_sound p he
  · exact primeBank_sound p he

private theorem mem_of_refinement {k n a z e : ℕ} {P : Finset ℕ}
    {bank baseCandidates remaining : List ℕ} {certs : List Certificate}
    (sound : ∀ p ∈ bank, p.Prime)
    (h : PowerBalance k n a z e P) (hz : z ∈ baseCandidates)
    (checked : certs.all (checkCertificate bank k) = true)
    (covered : baseCandidates.all
      (fun q => decide (q ∈ certs.map Certificate.z ∨ q ∈ remaining)) = true) :
    z ∈ remaining := by
  have hz' := of_decide_eq_true ((List.all_eq_true.mp covered) z hz)
  rcases hz' with hexcluded | hremaining
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hexcluded
    exact (false_of_checked_certificate sound h ((List.all_eq_true.mp checked) c hc)).elim
  · exact hremaining

private def certificates96 : List Certificate := [
  ⟨41, [(577, 0)], .square 17 577⟩,
  ⟨53, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨101, [(3045697, 0), (507254977, 0)], .pair 59 3045697 507254977⟩,
  ⟨149, [(769, 0), (484417, 0)], .pair 11 769 484417⟩,
  ⟨157, [(2113, 0), (225601, 0), (13, 225601)], .pair 7 2113 13⟩,
  ⟨163, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨181, [(45369217, 0), (22684609, 45369217), (827, 22684609)], .square 3 827⟩,
  ⟨191, [(121921, 0), (60961, 121921), (17, 60961)], .square 3 17⟩,
  ⟨199, [(577, 0)], .square 17 577⟩,
  ⟨227, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨251, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨293, [(222499393, 0), (241, 222499393)], .square 11 241⟩,
  ⟨337, [(67743937, 0), (33871969, 67743937), (5, 33871969), (11, 33871969)], .pair 3 5 11⟩,
  ⟨367, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨401, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨409, [(18049, 0)], .square 5 18049⟩,
  ⟨509, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨541, [(769, 0), (2113, 0)], .pair 7 769 2113⟩,
  ⟨571, [(24001, 0), (11, 24001), (1091, 24001)], .pair 3 11 1091⟩,
  ⟨617, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨709, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨787, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨829, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨883, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨907, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨971, [(12289, 0), (412801729, 0)], .pair 5 12289 412801729⟩,
  ⟨983, [(43969, 0), (5, 43969), (4397, 43969)], .pair 3 5 4397⟩,
  ⟨991, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1201, [(577, 0)], .square 17 577⟩,
  ⟨1217, [(528001, 0), (227, 528001), (1163, 528001)], .pair 3 227 1163⟩,
  ⟨1223, [(10177, 0), (727, 10177)], .pair 7 10177 727⟩,
  ⟨1231, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1279, [(577, 0)], .square 17 577⟩,
  ⟨1297, [(6183361, 0), (97, 6183361)], .square 7 97⟩,
  ⟨1303, [(769, 0), (668737, 0)], .pair 7 769 668737⟩,
  ⟨1319, [(11952001, 0), (29, 11952001), (206069, 11952001)], .pair 3 29 206069⟩,
  ⟨1361, [(365377, 0)], .square 13 365377⟩,
  ⟨1429, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1451, [(551233, 0), (367, 551233), (751, 551233), (23, 367), (47, 751)], .pair 3 23 47⟩,
  ⟨1481, [(13441, 0), (11, 13441), (47, 13441)], .pair 3 11 47⟩,
  ⟨1493, [(192961, 0)], .square 7 192961⟩,
  ⟨1559, [(193, 0), (484417, 0)], .pair 97 193 484417⟩,
  ⟨1607, [(264961, 0), (17, 264961)], .square 3 17⟩,
  ⟨1621, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1733, [(336769, 0), (17, 336769)], .square 3 17⟩,
  ⟨1747, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1823, [(7489, 0), (107, 7489)], .square 3 107⟩,
  ⟨1847, [(21313, 0), (10657, 21313)], .square 73 10657⟩,
  ⟨1861, [(6104641, 0), (47, 6104641), (101, 6104641)], .pair 3 47 101⟩,
  ⟨1879, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨1907, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1979, [(24001, 0), (11, 24001), (1091, 24001)], .pair 3 11 1091⟩,
  ⟨1987, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨2027, [(577, 0)], .square 17 577⟩,
  ⟨2053, [(193, 0), (97, 193)], .square 7 97⟩,
  ⟨2069, [(4801, 0)], .square 7 4801⟩,
  ⟨2087, [(577, 0)], .square 17 577⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates96_checked :
    certificates96.all (checkCertificate refinedBank 96) = true := by decide

/-- The candidates when e = 32 modulo 64 and 3 divides e. -/
def remainingPrimes96 : List ℕ := [
  59, 179, 229, 317, 467, 607, 641, 839, 1021, 1181, 1213, 1367,
  1489, 1721, 1801, 1871, 2039
]

theorem remainingPrimes96_count : remainingPrimes96.length = 17 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage96_refined :
    remainingPrimes.all (fun q => decide (q ∈ certificates96.map Certificate.z ∨ q ∈ remainingPrimes96)) =
      true := by decide

theorem mem_remaining96_of_three_dvd {n a z e : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h3 : 3 ∣ e) : z ∈ remainingPrimes96 := by
  have hbase := mem_remaining_of_balance h hp hlo hhi
  have he : e % 64 = 32 := h.exponent
  have he' : e % 192 = 96 := by
    obtain ⟨m, hm⟩ := h3
    omega
  have hb : PowerBalance 96 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement refinedBank_sound hb hbase certificates96_checked coverage96_refined

private def certificates192 : List Certificate := [
  ⟨11, [(4999681, 0), (107, 4999681)], .square 3 107⟩,
  ⟨23, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨37, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨127, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨211, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨251, [(14726017, 0), (7363009, 14726017), (5, 7363009), (1361, 7363009)], .pair 3 5 1361⟩,
  ⟨263, [(769, 0), (2689, 0)], .pair 5 769 2689⟩,
  ⟨269, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨353, [(327265921, 0), (311, 327265921), (7853, 327265921)], .pair 3 311 7853⟩,
  ⟨389, [(32257, 0)], .square 127 32257⟩,
  ⟨419, [(21121, 0), (179, 21121)], .square 3 179⟩,
  ⟨421, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨443, [(10369, 0), (26118529, 0)], .pair 5 10369 26118529⟩,
  ⟨463, [(637007233, 0), (3767, 637007233), (84551, 637007233)], .pair 3 3767 84551⟩,
  ⟨487, [(3457, 0), (762241, 0)], .pair 13 3457 762241⟩,
  ⟨499, [(114892801, 0), (786937, 114892801), (89, 786937)], .square 3 89⟩,
  ⟨521, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨547, [(21121, 0), (179, 21121)], .square 3 179⟩,
  ⟨587, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨641, [(769, 0), (1100161, 0)], .pair 7 769 1100161⟩,
  ⟨659, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨677, [(107137, 0), (4387969, 0), (53569, 107137)], .pair 5 4387969 53569⟩,
  ⟨733, [(327780097, 0), (29, 327780097), (769, 327780097)], .pair 5 29 769⟩,
  ⟨773, [(3425281, 0), (19, 3425281), (79, 3425281)], .pair 5 19 79⟩,
  ⟨857, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨863, [(3457, 0), (13, 3457)], .pair 7 3457 13⟩,
  ⟨883, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨907, [(8258689, 0), (5, 8258689), (11, 8258689)], .pair 3 5 11⟩,
  ⟨919, [(769, 0), (4993, 0)], .pair 11 769 4993⟩,
  ⟨953, [(91009, 0), (839809, 0)], .pair 5 91009 839809⟩,
  ⟨1021, [(4740097, 0), (215459, 4740097)], .square 3 215459⟩,
  ⟨1033, [(78721, 0), (4272001, 0)], .pair 7 78721 4272001⟩,
  ⟨1063, [(496897, 0), (4211, 496897)], .square 3 4211⟩,
  ⟨1069, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1217, [(496897, 0), (4211, 496897)], .square 3 4211⟩,
  ⟨1237, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1291, [(901685761, 0), (6571, 901685761), (53, 6571)], .square 3 53⟩,
  ⟨1319, [(21121, 0), (179, 21121)], .square 3 179⟩,
  ⟨1361, [(88321, 0), (3730561, 0), (43, 88321)], .pair 11 3730561 43⟩,
  ⟨1423, [(7681, 0), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨1433, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1439, [(9601, 0), (4801, 9601)], .square 7 4801⟩,
  ⟨1447, [(769, 0), (4993, 0)], .pair 11 769 4993⟩,
  ⟨1471, [(581377, 0), (131, 581377), (317, 581377)], .pair 3 131 317⟩,
  ⟨1487, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1499, [(61638529, 0), (5, 61638529), (2633, 61638529)], .pair 3 5 2633⟩,
  ⟨1553, [(769, 0), (2689, 0)], .pair 5 769 2689⟩,
  ⟨1657, [(6529, 0), (5, 6529), (653, 6529)], .pair 3 5 653⟩,
  ⟨1721, [(1153, 0), (577, 1153)], .square 17 577⟩,
  ⟨1759, [(174721, 0), (199, 174721)], .square 5 199⟩,
  ⟨1783, [(2689, 0), (269, 2689)], .square 3 269⟩,
  ⟨1931, [(3967489, 0), (5, 3967489), (29, 3967489)], .pair 3 5 29⟩,
  ⟨1951, [(769, 0), (77569, 0)], .pair 5 769 77569⟩,
  ⟨1979, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨2029, [(578689, 0)], .square 7 578689⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates192_checked :
    certificates192.all (checkCertificate refinedBank 192) = true := by decide

/-- The candidates when e = 64 modulo 128 and 3 divides e. -/
def remainingPrimes192 : List ℕ := [
  643, 661, 727, 811, 827, 911, 1289, 1367, 1549, 1667, 1669, 1831,
  1889, 1949
]

theorem remainingPrimes192_count : remainingPrimes192.length = 14 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage192_refined :
    remainingPrimes64.all (fun q => decide (q ∈ certificates192.map Certificate.z ∨ q ∈ remainingPrimes192)) =
      true := by decide

theorem mem_remaining192_of_three_dvd {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h3 : 3 ∣ e) : z ∈ remainingPrimes192 := by
  have hbase := mem_remaining64_of_balance h hp hlo hhi
  have he : e % 128 = 64 := h.exponent
  have he' : e % 384 = 192 := by
    obtain ⟨m, hm⟩ := h3
    omega
  have hb : PowerBalance 192 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement refinedBank_sound hb hbase certificates192_checked coverage192_refined

private def certificates384 : List Certificate := [
  ⟨23, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨31, [(64513, 0), (32257, 64513)], .square 127 32257⟩,
  ⟨59, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨61, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨73, [(769, 0), (12289, 0)], .pair 5 769 12289⟩,
  ⟨113, [(206670337, 0)], .square 7 206670337⟩,
  ⟨199, [(2349313, 0), (11, 2349313), (106787, 2349313)], .pair 3 11 106787⟩,
  ⟨223, [(150392833, 0), (523, 150392833), (143779, 150392833), (131, 523), (5, 143779)], .pair 3 131 5⟩,
  ⟨241, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨283, [(373426177, 0), (229, 373426177), (5, 229), (23, 229)], .pair 3 5 23⟩,
  ⟨307, [(23041, 0), (41, 23041), (281, 23041)], .pair 3 41 281⟩,
  ⟨401, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨419, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨433, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨491, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨499, [(48722689, 0), (5, 48722689), (4872269, 48722689)], .pair 3 5 4872269⟩,
  ⟨571, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨587, [(3867649, 0)], .square 5 3867649⟩,
  ⟨719, [(128993281, 0), (11, 128993281), (5863331, 128993281)], .pair 3 11 5863331⟩,
  ⟨773, [(173004289, 0), (17300429, 173004289)], .square 3 17300429⟩,
  ⟨821, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨829, [(2818561, 0), (79, 2818561), (17839, 2818561)], .pair 5 79 17839⟩,
  ⟨839, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1013, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1019, [(278017, 0)], .square 17 278017⟩,
  ⟨1163, [(10753, 0), (283, 10753), (71, 283)], .square 3 71⟩,
  ⟨1171, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1181, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1187, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1213, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1259, [(77645569, 0), (449, 77645569)], .square 3 449⟩,
  ⟨1283, [(8116993, 0), (47, 8116993), (86351, 8116993)], .pair 3 47 86351⟩,
  ⟨1301, [(769, 0), (231169, 0)], .pair 5 769 231169⟩,
  ⟨1321, [(769, 0), (58369, 0)], .pair 5 769 58369⟩,
  ⟨1429, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1447, [(3667201, 0), (23813, 3667201)], .square 3 23813⟩,
  ⟨1493, [(32257, 0)], .square 127 32257⟩,
  ⟨1511, [(137250049, 0)], .square 5 137250049⟩,
  ⟨1553, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨1559, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1663, [(779521, 0), (389761, 779521), (53, 389761)], .square 3 53⟩,
  ⟨1861, [(119809, 0), (5, 119809), (11981, 119809)], .pair 3 5 11981⟩,
  ⟨1867, [(769, 0), (5, 769), (11, 769)], .pair 3 5 11⟩,
  ⟨1913, [(7681, 0), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨1999, [(32257, 0)], .square 127 32257⟩,
  ⟨2069, [(769, 0), (12289, 0)], .pair 5 769 12289⟩,
  ⟨2081, [(177409, 0), (5, 177409), (113, 177409)], .pair 3 5 113⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates384_checked :
    certificates384.all (checkCertificate refinedBank 384) = true := by decide

/-- The candidates when e = 128 modulo 256 and 3 divides e. -/
def remainingPrimes384 : List ℕ := [
  211, 787, 997, 1109, 1201, 1249, 1307
]

theorem remainingPrimes384_count : remainingPrimes384.length = 7 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage384_refined :
    remainingPrimes128.all (fun q => decide (q ∈ certificates384.map Certificate.z ∨ q ∈ remainingPrimes384)) =
      true := by decide

theorem mem_remaining384_of_three_dvd {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 128 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h3 : 3 ∣ e) : z ∈ remainingPrimes384 := by
  have hbase := mem_remaining128_of_balance h hp hlo hhi
  have he : e % 256 = 128 := h.exponent
  have he' : e % 768 = 384 := by
    obtain ⟨m, hm⟩ := h3
    omega
  have hb : PowerBalance 384 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement refinedBank_sound hb hbase certificates384_checked coverage384_refined

/-!
If 15 divides e, the same argument applies to z^(15*k) + 1.
This excludes the entire e = 128 modulo 256 subcase when 15 divides e.
-/

private def fifteenExtraPrimes : List ℕ := [
  907, 1033, 2267, 3023, 3307, 5441, 52817, 160001, 284161, 436481,
  448321, 2707841, 3638917, 7162241, 9872641, 11936641, 16302721, 17436161, 34299521, 66309121,
  94611841, 107034241, 244124161, 457774721, 699598721
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7000000 in
private theorem fifteenExtraPrimes_sound : ∀ p ∈ fifteenExtraPrimes, p.Prime := by
  unfold fifteenExtraPrimes
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private def fifteenBank : List ℕ := fifteenExtraPrimes ++ refinedBank

private theorem fifteenBank_sound : ∀ p ∈ fifteenBank, p.Prime := by
  intro p hp
  rcases List.mem_append.mp hp with he | he
  · exact fifteenExtraPrimes_sound p he
  · exact refinedBank_sound p he

private def certificates480 : List Certificate := [
  ⟨59, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨179, [(448321, 0), (66309121, 0), (1033, 448321)], .pair 11 66309121 1033⟩,
  ⟨229, [(1601, 0)], .square 3 1601⟩,
  ⟨467, [(641, 0), (7162241, 0)], .pair 3 641 7162241⟩,
  ⟨607, [(13441, 0), (2707841, 0), (11, 13441)], .pair 3 2707841 11⟩,
  ⟨641, [(7681, 0), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨839, [(5441, 0), (907, 5441), (227, 907)], .pair 3 5441 227⟩,
  ⟨1021, [(4801, 0)], .square 7 4801⟩,
  ⟨1181, [(11936641, 0), (113, 11936641), (52817, 11936641)], .pair 3 113 52817⟩,
  ⟨1213, [(29761, 0), (647, 29761)], .square 3 647⟩,
  ⟨1367, [(94611841, 0), (3638917, 94611841), (17, 3638917)], .square 3 17⟩,
  ⟨1489, [(1601, 0)], .square 3 1601⟩,
  ⟨1721, [(21121, 0), (179, 21121)], .square 3 179⟩,
  ⟨1801, [(19841, 0), (3307, 19841), (827, 3307)], .square 3 827⟩,
  ⟨1871, [(34299521, 0)], .square 3 34299521⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates480_checked :
    certificates480.all (checkCertificate fifteenBank 480) = true := by decide

/-- The candidates when e = 32 modulo 64 and 15 divides e. -/
def remainingPrimes480 : List ℕ := [317, 2039]

theorem remainingPrimes480_count : remainingPrimes480.length = 2 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage480_refined :
    remainingPrimes96.all
      (fun q => decide (q ∈ certificates480.map Certificate.z ∨ q ∈ remainingPrimes480)) = true := by decide

theorem mem_remaining480_of_fifteen_dvd {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 32 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h15 : 15 ∣ e) : z ∈ remainingPrimes480 := by
  have h3 : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) h15
  have hbase := mem_remaining96_of_three_dvd h hp hlo hhi h3
  have he : e % 64 = 32 := h.exponent
  have he' : e % 960 = 480 := by
    obtain ⟨m, hm⟩ := h15
    omega
  have hb : PowerBalance 480 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement fifteenBank_sound hb hbase certificates480_checked coverage480_refined

private def certificates960 : List Certificate := [
  ⟨643, [(107034241, 0), (53, 107034241)], .square 3 53⟩,
  ⟨661, [(9872641, 0)], .square 13 9872641⟩,
  ⟨727, [(641, 0), (699598721, 0)], .pair 3 641 699598721⟩,
  ⟨811, [(641, 0), (19841, 0)], .pair 3 641 19841⟩,
  ⟨911, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1289, [(457774721, 0)], .square 3 457774721⟩,
  ⟨1367, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1549, [(16302721, 0)], .square 23 16302721⟩,
  ⟨1669, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1831, [(436481, 0)], .square 3 436481⟩,
  ⟨1889, [(641, 0), (107, 641)], .square 3 107⟩,
  ⟨1949, [(21121, 0), (179, 21121)], .square 3 179⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates960_checked :
    certificates960.all (checkCertificate fifteenBank 960) = true := by decide

/-- The candidates when e = 64 modulo 128 and 15 divides e. -/
def remainingPrimes960 : List ℕ := [827, 1667]

theorem remainingPrimes960_count : remainingPrimes960.length = 2 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage960_refined :
    remainingPrimes192.all
      (fun q => decide (q ∈ certificates960.map Certificate.z ∨ q ∈ remainingPrimes960)) = true := by decide

theorem mem_remaining960_of_fifteen_dvd {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h15 : 15 ∣ e) : z ∈ remainingPrimes960 := by
  have h3 : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) h15
  have hbase := mem_remaining192_of_three_dvd h hp hlo hhi h3
  have he : e % 128 = 64 := h.exponent
  have he' : e % 1920 = 960 := by
    obtain ⟨m, hm⟩ := h15
    omega
  have hb : PowerBalance 960 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement fifteenBank_sound hb hbase certificates960_checked coverage960_refined

private def certificates1920 : List Certificate := [
  ⟨211, [(76801, 0), (3491, 76801)], .square 3 3491⟩,
  ⟨787, [(244124161, 0), (2267, 244124161)], .square 3 2267⟩,
  ⟨997, [(264961, 0), (17, 264961)], .square 3 17⟩,
  ⟨1109, [(160001, 0)], .square 3 160001⟩,
  ⟨1201, [(7681, 0), (17436161, 0)], .pair 23 7681 17436161⟩,
  ⟨1249, [(14081, 0), (2347, 14081), (587, 2347)], .pair 3 14081 587⟩,
  ⟨1307, [(284161, 0), (3023, 284161)], .square 3 3023⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates1920_checked :
    certificates1920.all (checkCertificate fifteenBank 1920) = true := by decide

/-- The candidates when e = 128 modulo 256 and 15 divides e. -/
def remainingPrimes1920 : List ℕ := []

theorem remainingPrimes1920_count : remainingPrimes1920.length = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage1920_refined :
    remainingPrimes384.all
      (fun q => decide (q ∈ certificates1920.map Certificate.z ∨ q ∈ remainingPrimes1920)) = true := by decide

theorem mem_remaining1920_of_fifteen_dvd {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 128 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h15 : 15 ∣ e) : z ∈ remainingPrimes1920 := by
  have h3 : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) h15
  have hbase := mem_remaining384_of_three_dvd h hp hlo hhi h3
  have he : e % 256 = 128 := h.exponent
  have he' : e % 3840 = 1920 := by
    obtain ⟨m, hm⟩ := h15
    omega
  have hb : PowerBalance 1920 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement fifteenBank_sound hb hbase certificates1920_checked coverage1920_refined

/-- No prime candidate survives when e = 128 modulo 256 and 15 divides e. -/
theorem false_of_fifteen_dvd128 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 128 n a z e P) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h15 : 15 ∣ e) : False := by
  have hz := mem_remaining1920_of_fifteen_dvd h hp hlo hhi h15
  simp [remainingPrimes1920] at hz

/-! Candidate primes from the three remaining branches of reduction 33850. -/
def candidatesAfter33850 : List ℕ := [11, 13, 17, 19, 23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 257, 331]

private def primesFor33850 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
  41, 47, 53, 59, 71, 83, 97, 101, 131, 211,
  241, 263, 317, 431, 521, 709, 743, 881, 991, 1013,
  1051, 1229, 1571, 4007, 6827, 12289, 13313, 18433, 20759, 25601,
  35747, 36353, 39937, 40961, 43943, 50177, 59393, 61441, 65537, 70657,
  71339, 79873, 80897, 114689, 133121, 151553, 163841, 184321, 188417, 286721,
  319489, 329729, 384001, 394241, 428033, 646169, 667649, 706561, 786433, 858113,
  1652737, 2021377, 3391489, 3612673, 3850241, 4120577, 4169729, 4476929, 4740097, 7161857,
  7815169, 11276801, 15190529, 16580609, 23258113, 28434433, 52985857, 60547073, 70705153, 71786497,
  218416129, 295667201, 323481089, 324155393, 429905921, 725041153, 928801793, 936718337
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem primesFor33850_sound : ∀ p ∈ primesFor33850, p.Prime := by
  unfold primesFor33850
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private def certificates33850_256 : List Certificate := [
  ⟨11, [(15190529, 0), (5, 15190529)], .pair 3 15190529 5⟩,
  ⟨19, [(23258113, 0), (295667201, 0), (11, 23258113)], .pair 3 295667201 11⟩,
  ⟨37, [(79873, 0), (39937, 79873), (19, 39937), (1051, 39937), (5, 19), (263, 1051)], .pair 3 5 263⟩,
  ⟨41, [(11276801, 0)], .square 3 11276801⟩,
  ⟨53, [(36353, 0), (83, 36353)], .pair 3 36353 83⟩,
  ⟨61, [(428033, 0), (71339, 428033)], .pair 3 428033 71339⟩,
  ⟨79, [(2021377, 0), (23, 2021377), (43943, 2021377)], .pair 3 23 43943⟩,
  ⟨83, [(858113, 0)], .square 3 858113⟩,
  ⟨97, [(13313, 0), (317, 13313)], .pair 3 13313 317⟩,
  ⟨137, [(4120577, 0)], .square 3 4120577⟩,
  ⟨139, [(70657, 0)], .square 7 70657⟩,
  ⟨157, [(65537, 0)], .square 3 65537⟩,
  ⟨229, [(323481089, 0), (5, 323481089)], .pair 3 323481089 5⟩,
  ⟨257, [(25601, 0), (17, 25601)], .square 3 17⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_256_checked :
    certificates33850_256.all (checkCertificate primesFor33850 256) = true := by decide

def remainingAfter33850_256 : List ℕ := [13, 17, 23, 71, 173, 199, 331]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_256 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_256.map Certificate.z ∨ q ∈ remainingAfter33850_256)) = true := by decide

theorem mem_remainingAfter33850_256 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 256 n a z e P) (hz : z ∈ candidatesAfter33850) : z ∈ remainingAfter33850_256 :=
  mem_of_refinement primesFor33850_sound h hz certificates33850_256_checked coverage33850_256

private def certificates33850_512 : List Certificate := [
  ⟨41, [(218416129, 0), (5, 218416129), (1571, 218416129)], .pair 3 5 1571⟩,
  ⟨53, [(25601, 0), (50177, 0)], .pair 3 25601 50177⟩,
  ⟨61, [(4740097, 0), (928801793, 0), (11, 4740097)], .pair 3 928801793 11⟩,
  ⟨71, [(184321, 0), (23, 184321), (4007, 184321)], .pair 3 23 4007⟩,
  ⟨83, [(384001, 0), (394241, 0), (101, 384001)], .pair 3 394241 101⟩,
  ⟨173, [(18433, 0), (709, 18433), (71, 709)], .square 3 71⟩,
  ⟨199, [(936718337, 0), (59, 936718337)], .pair 3 936718337 59⟩,
  ⟨257, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨331, [(80897, 0), (97, 80897)], .square 7 97⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_512_checked :
    certificates33850_512.all (checkCertificate primesFor33850 512) = true := by decide

def remainingAfter33850_512 : List ℕ := [11, 13, 17, 19, 23, 37, 79, 97, 137, 139, 157, 229]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_512 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_512.map Certificate.z ∨ q ∈ remainingAfter33850_512)) = true := by decide

theorem mem_remainingAfter33850_512 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 512 n a z e P) (hz : z ∈ candidatesAfter33850) : z ∈ remainingAfter33850_512 :=
  mem_of_refinement primesFor33850_sound h hz certificates33850_512_checked coverage33850_512

private def certificates33850_1024 : List Certificate := [
  ⟨19, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨23, [(71786497, 0), (431, 71786497)], .square 3 431⟩,
  ⟨37, [(59393, 0), (521, 59393)], .square 3 521⟩,
  ⟨41, [(133121, 0), (11, 133121)], .pair 3 133121 11⟩,
  ⟨61, [(61441, 0), (991, 61441)], .pair 31 61441 991⟩,
  ⟨71, [(324155393, 0)], .square 3 324155393⟩,
  ⟨79, [(1652737, 0), (71, 1652737)], .square 3 71⟩,
  ⟨83, [(329729, 0), (5, 329729)], .pair 3 329729 5⟩,
  ⟨137, [(7161857, 0)], .square 3 7161857⟩,
  ⟨139, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨157, [(706561, 0), (881, 706561)], .square 3 881⟩,
  ⟨199, [(163841, 0), (47, 163841)], .pair 3 163841 47⟩,
  ⟨229, [(18433, 0), (709, 18433), (71, 709)], .square 3 71⟩,
  ⟨331, [(429905921, 0), (241, 429905921)], .square 11 241⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_1024_checked :
    certificates33850_1024.all (checkCertificate primesFor33850 1024) = true := by decide

def remainingAfter33850_1024 : List ℕ := [11, 13, 17, 53, 97, 173, 257]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_1024 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_1024.map Certificate.z ∨ q ∈ remainingAfter33850_1024)) = true := by decide

theorem mem_remainingAfter33850_1024 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 1024 n a z e P) (hz : z ∈ candidatesAfter33850) : z ∈ remainingAfter33850_1024 :=
  mem_of_refinement primesFor33850_sound h hz certificates33850_1024_checked coverage33850_1024

private def certificates33850_2048 : List Certificate := [
  ⟨13, [(667649, 0)], .square 5 667649⟩,
  ⟨19, [(286721, 0)], .square 3 286721⟩,
  ⟨37, [(3850241, 0), (11, 3850241)], .pair 3 3850241 11⟩,
  ⟨41, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨71, [(16580609, 0)], .square 3 16580609⟩,
  ⟨79, [(4476929, 0), (5, 4476929)], .pair 3 4476929 5⟩,
  ⟨137, [(52985857, 0), (41, 52985857), (646169, 52985857)], .pair 3 41 646169⟩,
  ⟨139, [(151553, 0), (29, 151553)], .pair 3 151553 29⟩,
  ⟨173, [(163841, 0), (47, 163841)], .pair 3 163841 47⟩,
  ⟨229, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨257, [(114689, 0), (5, 114689)], .pair 3 114689 5⟩,
  ⟨331, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_2048_checked :
    certificates33850_2048.all (checkCertificate primesFor33850 2048) = true := by decide

def remainingAfter33850_2048 : List ℕ := [11, 17, 23, 53, 61, 83, 97, 157, 199]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_2048 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_2048.map Certificate.z ∨ q ∈ remainingAfter33850_2048)) = true := by decide

theorem mem_remainingAfter33850_2048 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 2048 n a z e P) (hz : z ∈ candidatesAfter33850) : z ∈ remainingAfter33850_2048 :=
  mem_of_refinement primesFor33850_sound h hz certificates33850_2048_checked coverage33850_2048

private def certificates33850_4096 : List Certificate := [
  ⟨13, [(65537, 0)], .square 3 65537⟩,
  ⟨17, [(4169729, 0), (5, 4169729)], .pair 3 4169729 5⟩,
  ⟨23, [(725041153, 0), (211, 725041153), (53, 211)], .square 3 53⟩,
  ⟨41, [(3391489, 0), (7815169, 0)], .pair 5 3391489 7815169⟩,
  ⟨71, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨157, [(3612673, 0), (13, 3612673), (41, 3612673)], .pair 7 13 41⟩,
  ⟨199, [(188417, 0), (1013, 188417)], .pair 3 188417 1013⟩,
  ⟨229, [(70705153, 0), (131, 70705153), (20759, 70705153)], .pair 3 131 20759⟩,
  ⟨257, [(319489, 0), (5, 319489), (743, 319489)], .pair 3 5 743⟩,
  ⟨331, [(28434433, 0), (60547073, 0)], .pair 7 28434433 60547073⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_4096_checked :
    certificates33850_4096.all (checkCertificate primesFor33850 4096) = true := by decide

def remainingAfter33850_4096 : List ℕ := [11, 19, 37, 53, 61, 79, 83, 97, 137, 139, 173]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_4096 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_4096.map Certificate.z ∨ q ∈ remainingAfter33850_4096)) = true := by decide

theorem mem_remainingAfter33850_4096 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 4096 n a z e P) (hz : z ∈ candidatesAfter33850) : z ∈ remainingAfter33850_4096 :=
  mem_of_refinement primesFor33850_sound h hz certificates33850_4096_checked coverage33850_4096

/-! Further restrictions on the candidates from reduction 33850 when 3 or 15 divides e. -/

private theorem odd_multiple_residue {k e d : ℕ} (he : e % (2 * k) = k)
    (hd : d ∣ e) (hc : d.Coprime k) : e % (2 * (d * k)) = d * k := by
  let j := e / (2 * k)
  have he' : e = k * (2 * j + 1) := by
    calc
      e = e % (2 * k) + (2 * k) * j := (Nat.mod_add_div _ _).symm
      _ = k * (2 * j + 1) := by rw [he]; ring
  have hj : d ∣ 2 * j + 1 := hc.dvd_of_dvd_mul_left (he' ▸ hd)
  obtain ⟨u, hu⟩ := hj
  have hOdd : Odd (d * u) := hu ▸ ⟨j, by ring⟩
  obtain ⟨t, ht⟩ := (Nat.odd_mul.mp hOdd).2
  have he'' : e = (d * k) * (2 * t + 1) := by rw [he', hu, ht]; ring
  have hm : (2 * t + 1) % 2 = 1 := by omega
  rw [he'', Nat.mul_comm 2 (d * k), Nat.mul_mod_mul_left, hm, Nat.mul_one]

private def primesForOddDivisors : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 31, 167, 199, 227,
  307, 709, 743, 991, 1229, 1553, 4007, 5303, 6827, 7681, 12289, 14303,
  15361, 16069, 18433, 20773, 25601, 35747, 40961, 61441, 129287, 133121, 134093, 147457,
  163841, 184321, 319489, 417793, 471041, 703489, 786433, 1210369, 1320961, 1340929, 1715713, 2407733,
  2681857, 10517411, 12112897, 12257281, 16293889, 28459009, 28466689, 30179329, 38446081, 54013133, 56933377, 70614529,
  76892161, 79638529, 139648513, 141229057, 166560769, 210094081, 218615809, 231383041, 238617601, 315279361, 540131329, 608698369,
  1371217921
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem primesForOddDivisors_sound : ∀ p ∈ primesForOddDivisors, p.Prime := by
  unfold primesForOddDivisors
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private def certificates33850_768 : List Certificate := [
  ⟨13, [(7681, 0), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨71, [(1715713, 0), (13, 1715713)], .pair 7 1715713 13⟩,
  ⟨173, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨199, [(12112897, 0)], .square 7 12112897⟩,
  ⟨331, [(139648513, 0), (2407733, 139648513)], .square 3 2407733⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_768_checked :
    certificates33850_768.all (checkCertificate primesForOddDivisors 768) = true := by decide

def remainingAfter33850_768 : List ℕ := [17, 23]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_768 :
    remainingAfter33850_256.all
      (fun q => decide (q ∈ certificates33850_768.map Certificate.z ∨ q ∈ remainingAfter33850_768)) = true := by decide

theorem mem_remainingAfter33850_768 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 256 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 3 ∣ e) :
    z ∈ remainingAfter33850_768 := by
  have hbase := mem_remainingAfter33850_256 h hz
  have he : e % 512 = 256 := h.exponent
  have he' : e % 1536 = 768 := odd_multiple_residue (k := 256) he hdiv (by decide)
  have hb : PowerBalance 768 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_768_checked coverage33850_768

private def certificates33850_1536 : List Certificate := [
  ⟨11, [(319489, 0), (5, 319489), (743, 319489)], .pair 3 5 743⟩,
  ⟨13, [(18433, 0), (703489, 0), (709, 18433)], .pair 5 703489 709⟩,
  ⟨17, [(56933377, 0), (166560769, 0), (28466689, 56933377)], .pair 5 166560769 28466689⟩,
  ⟨23, [(1320961, 0), (199, 1320961)], .square 5 199⟩,
  ⟨37, [(2681857, 0), (1340929, 2681857), (5, 1340929), (134093, 1340929)], .pair 3 5 134093⟩,
  ⟨79, [(15361, 0), (7681, 15361), (23, 7681), (167, 7681)], .pair 3 23 167⟩,
  ⟨139, [(30179329, 0), (5, 30179329), (14303, 30179329)], .pair 3 5 14303⟩,
  ⟨157, [(540131329, 0), (5, 540131329), (54013133, 540131329)], .pair 3 5 54013133⟩,
  ⟨229, [(417793, 0), (141229057, 0), (16069, 417793), (70614529, 141229057)], .pair 5 16069 70614529⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_1536_checked :
    certificates33850_1536.all (checkCertificate primesForOddDivisors 1536) = true := by decide

def remainingAfter33850_1536 : List ℕ := [19, 97, 137]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_1536 :
    remainingAfter33850_512.all
      (fun q => decide (q ∈ certificates33850_1536.map Certificate.z ∨ q ∈ remainingAfter33850_1536)) = true := by decide

theorem mem_remainingAfter33850_1536 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 512 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 3 ∣ e) :
    z ∈ remainingAfter33850_1536 := by
  have hbase := mem_remainingAfter33850_512 h hz
  have he : e % 1024 = 512 := h.exponent
  have he' : e % 3072 = 1536 := odd_multiple_residue (k := 512) he hdiv (by decide)
  have hb : PowerBalance 1536 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_1536_checked coverage33850_1536

private def certificates33850_3072 : List Certificate := [
  ⟨11, [(184321, 0), (23, 184321), (4007, 184321)], .pair 3 23 4007⟩,
  ⟨17, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨53, [(12289, 0), (1210369, 0)], .pair 5 12289 1210369⟩,
  ⟨173, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨257, [(218615809, 0), (5, 218615809), (1553, 218615809)], .pair 3 5 1553⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_3072_checked :
    certificates33850_3072.all (checkCertificate primesForOddDivisors 3072) = true := by decide

def remainingAfter33850_3072 : List ℕ := [13, 97]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_3072 :
    remainingAfter33850_1024.all
      (fun q => decide (q ∈ certificates33850_3072.map Certificate.z ∨ q ∈ remainingAfter33850_3072)) = true := by decide

theorem mem_remainingAfter33850_3072 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 1024 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 3 ∣ e) :
    z ∈ remainingAfter33850_3072 := by
  have hbase := mem_remainingAfter33850_1024 h hz
  have he : e % 2048 = 1024 := h.exponent
  have he' : e % 6144 = 3072 := odd_multiple_residue (k := 1024) he hdiv (by decide)
  have hb : PowerBalance 3072 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_3072_checked coverage33850_3072

private def certificates33850_6144 : List Certificate := [
  ⟨11, [(12289, 0), (608698369, 0)], .pair 5 12289 608698369⟩,
  ⟨23, [(12289, 0), (79638529, 0)], .pair 5 12289 79638529⟩,
  ⟨61, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨83, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨97, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨157, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩,
  ⟨199, [(12289, 0), (5, 12289), (1229, 12289)], .pair 3 5 1229⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_6144_checked :
    certificates33850_6144.all (checkCertificate primesForOddDivisors 6144) = true := by decide

def remainingAfter33850_6144 : List ℕ := [17, 53]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_6144 :
    remainingAfter33850_2048.all
      (fun q => decide (q ∈ certificates33850_6144.map Certificate.z ∨ q ∈ remainingAfter33850_6144)) = true := by decide

theorem mem_remainingAfter33850_6144 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 2048 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 3 ∣ e) :
    z ∈ remainingAfter33850_6144 := by
  have hbase := mem_remainingAfter33850_2048 h hz
  have he : e % 4096 = 2048 := h.exponent
  have he' : e % 12288 = 6144 := odd_multiple_residue (k := 2048) he hdiv (by decide)
  have hb : PowerBalance 6144 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_6144_checked coverage33850_6144

private def certificates33850_12288 : List Certificate := [
  ⟨19, [(147457, 0), (17, 147457)], .square 3 17⟩,
  ⟨79, [(16293889, 0), (5, 16293889), (23, 16293889)], .pair 3 5 23⟩,
  ⟨83, [(319489, 0), (5, 319489), (743, 319489)], .pair 3 5 743⟩,
  ⟨137, [(28459009, 0), (20773, 28459009), (17, 20773)], .square 3 17⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_12288_checked :
    certificates33850_12288.all (checkCertificate primesForOddDivisors 12288) = true := by decide

def remainingAfter33850_12288 : List ℕ := [11, 37, 53, 61, 97, 139, 173]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_12288 :
    remainingAfter33850_4096.all
      (fun q => decide (q ∈ certificates33850_12288.map Certificate.z ∨ q ∈ remainingAfter33850_12288)) = true := by decide

theorem mem_remainingAfter33850_12288 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 4096 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 3 ∣ e) :
    z ∈ remainingAfter33850_12288 := by
  have hbase := mem_remainingAfter33850_4096 h hz
  have he : e % 8192 = 4096 := h.exponent
  have he' : e % 24576 = 12288 := odd_multiple_residue (k := 4096) he hdiv (by decide)
  have hb : PowerBalance 12288 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_12288_checked coverage33850_12288

private def certificates33850_3840 : List Certificate := [
  ⟨17, [(238617601, 0), (315279361, 0)], .pair 31 238617601 315279361⟩,
  ⟨23, [(7681, 0), (25601, 0), (167, 7681)], .pair 3 25601 167⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_3840_checked :
    certificates33850_3840.all (checkCertificate primesForOddDivisors 3840) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_3840 :
    remainingAfter33850_768.all
      (fun q => decide (q ∈ certificates33850_3840.map Certificate.z ∨ q ∈ ([] : List ℕ))) = true := by decide

theorem false_of_fifteen_after33850_256 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 256 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 15 ∣ e) :
    False := by
  have hthree : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) hdiv
  have hbase := mem_remainingAfter33850_768 h hz hthree
  have he : e % 512 = 256 := h.exponent
  have he' : e % 7680 = 3840 := odd_multiple_residue (k := 256) he hdiv (by decide)
  have hb : PowerBalance 3840 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  have impossible : z ∈ ([] : List ℕ) :=
    mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_3840_checked coverage33850_3840
  simp at impossible

private def certificates33850_7680 : List Certificate := [
  ⟨19, [(133121, 0), (11, 133121)], .pair 3 133121 11⟩,
  ⟨97, [(12257281, 0), (210094081, 0), (307, 12257281)], .pair 11 210094081 307⟩,
  ⟨137, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_7680_checked :
    certificates33850_7680.all (checkCertificate primesForOddDivisors 7680) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_7680 :
    remainingAfter33850_1536.all
      (fun q => decide (q ∈ certificates33850_7680.map Certificate.z ∨ q ∈ ([] : List ℕ))) = true := by decide

theorem false_of_fifteen_after33850_512 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 512 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 15 ∣ e) :
    False := by
  have hthree : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) hdiv
  have hbase := mem_remainingAfter33850_1536 h hz hthree
  have he : e % 1024 = 512 := h.exponent
  have he' : e % 15360 = 7680 := odd_multiple_residue (k := 512) he hdiv (by decide)
  have hb : PowerBalance 7680 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  have impossible : z ∈ ([] : List ℕ) :=
    mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_7680_checked coverage33850_7680
  simp at impossible

private def certificates33850_15360 : List Certificate := [
  ⟨13, [(471041, 0)], .square 3 471041⟩,
  ⟨97, [(76892161, 0), (38446081, 76892161), (227, 38446081)], .pair 19 38446081 227⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_15360_checked :
    certificates33850_15360.all (checkCertificate primesForOddDivisors 15360) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_15360 :
    remainingAfter33850_3072.all
      (fun q => decide (q ∈ certificates33850_15360.map Certificate.z ∨ q ∈ ([] : List ℕ))) = true := by decide

theorem false_of_fifteen_after33850_1024 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 1024 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 15 ∣ e) :
    False := by
  have hthree : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) hdiv
  have hbase := mem_remainingAfter33850_3072 h hz hthree
  have he : e % 2048 = 1024 := h.exponent
  have he' : e % 30720 = 15360 := odd_multiple_residue (k := 1024) he hdiv (by decide)
  have hb : PowerBalance 15360 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  have impossible : z ∈ ([] : List ℕ) :=
    mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_15360_checked coverage33850_15360
  simp at impossible

private def certificates33850_30720 : List Certificate := [
  ⟨17, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨53, [(61441, 0), (991, 61441)], .pair 31 61441 991⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_30720_checked :
    certificates33850_30720.all (checkCertificate primesForOddDivisors 30720) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_30720 :
    remainingAfter33850_6144.all
      (fun q => decide (q ∈ certificates33850_30720.map Certificate.z ∨ q ∈ ([] : List ℕ))) = true := by decide

theorem false_of_fifteen_after33850_2048 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 2048 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 15 ∣ e) :
    False := by
  have hthree : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) hdiv
  have hbase := mem_remainingAfter33850_6144 h hz hthree
  have he : e % 4096 = 2048 := h.exponent
  have he' : e % 61440 = 30720 := odd_multiple_residue (k := 2048) he hdiv (by decide)
  have hb : PowerBalance 30720 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  have impossible : z ∈ ([] : List ℕ) :=
    mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_30720_checked coverage33850_30720
  simp at impossible

private def certificates33850_61440 : List Certificate := [
  ⟨11, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨37, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨53, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨61, [(40961, 0), (6827, 40961)], .pair 3 40961 6827⟩,
  ⟨97, [(231383041, 0), (11, 231383041), (10517411, 231383041)], .pair 3 11 10517411⟩,
  ⟨139, [(40961, 0), (163841, 0)], .pair 3 40961 163841⟩,
  ⟨173, [(1371217921, 0), (5303, 1371217921), (129287, 1371217921)], .pair 3 5303 129287⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_61440_checked :
    certificates33850_61440.all (checkCertificate primesForOddDivisors 61440) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_61440 :
    remainingAfter33850_12288.all
      (fun q => decide (q ∈ certificates33850_61440.map Certificate.z ∨ q ∈ ([] : List ℕ))) = true := by decide

theorem false_of_fifteen_after33850_4096 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 4096 n a z e P) (hz : z ∈ candidatesAfter33850) (hdiv : 15 ∣ e) :
    False := by
  have hthree : 3 ∣ e := dvd_trans (by decide : 3 ∣ 15) hdiv
  have hbase := mem_remainingAfter33850_12288 h hz hthree
  have he : e % 8192 = 4096 := h.exponent
  have he' : e % 122880 = 61440 := odd_multiple_residue (k := 4096) he hdiv (by decide)
  have hb : PowerBalance 61440 n a z e P := ⟨he', h.equation, h.simple, h.unique⟩
  have impossible : z ∈ ([] : List ℕ) :=
    mem_of_refinement primesForOddDivisors_sound hb hbase certificates33850_61440_checked coverage33850_61440
  simp at impossible

private theorem mod_two_mul_cases {e k : ℕ} (hk : e % k = 0) :
    e % (2 * k) = 0 ∨ e % (2 * k) = k := by
  by_cases h0 : k = 0
  · simpa [h0] using hk
  let r := e % (2 * k)
  have hr : r < 2 * k := Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero h0))
  have hm : r % k = 0 := by
    change e % (2 * k) % k = 0
    simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2)] using hk
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
  have ht' : t < 2 := by
    rw [ht, Nat.mul_comm 2 k] at hr
    exact Nat.lt_of_mul_lt_mul_left hr
  have ht01 : t = 0 ∨ t = 1 := by omega
  change r = 0 ∨ r = k
  rcases ht01 with h | h
  · left
    simp [ht, h]
  · right
    simp [ht, h]

private theorem disjoint_of_candidatesAfter33850 {z : ℕ} {other : List ℕ}
    (covered : candidatesAfter33850.all (fun q => decide (q ∉ other)) = true)
    (hz : z ∈ candidatesAfter33850) (ho : z ∈ other) : False :=
  (of_decide_eq_true ((List.all_eq_true.mp covered) z hz)) ho

/-- With a prime from the pending lists of 33850, divisibility by 32 and 15
forces the repeated prime's exponent to be divisible by 8192. -/
theorem dvd8192_of_fifteen_after33850 {n a z e : ℕ} {P : Finset ℕ}
    (hz : z ∈ candidatesAfter33850) (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (h32 : 32 ∣ e) (h15 : 15 ∣ e)
    (equation : (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) = 2 * n)
    (simple : ∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ P)
    (unique : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n) : 8192 ∣ e := by
  by_contra h8192
  have balance {k : ℕ} (he : e % (2 * k) = k) : PowerBalance k n a z e P :=
    ⟨he, equation, simple, unique⟩
  have h32m := Nat.mod_eq_zero_of_dvd h32
  rcases (mod_two_mul_cases h32m).symm with h64 | h64
  · exact disjoint_of_candidatesAfter33850 (by decide) hz
      (mem_remaining480_of_fifteen_dvd (balance h64) hp hlo hhi h15)
  rcases (mod_two_mul_cases h64).symm with h128 | h128
  · exact disjoint_of_candidatesAfter33850 (by decide) hz
      (mem_remaining960_of_fifteen_dvd (balance h128) hp hlo hhi h15)
  rcases (mod_two_mul_cases h128).symm with h256 | h256
  · exact false_of_fifteen_dvd128 (balance h256) hp hlo hhi h15
  rcases (mod_two_mul_cases h256).symm with h512 | h512
  · exact false_of_fifteen_after33850_256 (balance h512) hz h15
  rcases (mod_two_mul_cases h512).symm with h1024 | h1024
  · exact false_of_fifteen_after33850_512 (balance h1024) hz h15
  rcases (mod_two_mul_cases h1024).symm with h2048 | h2048
  · exact false_of_fifteen_after33850_1024 (balance h2048) hz h15
  rcases (mod_two_mul_cases h2048).symm with h4096 | h4096
  · exact false_of_fifteen_after33850_2048 (balance h4096) hz h15
  rcases (mod_two_mul_cases h4096).symm with h8192m | h8192m
  · exact false_of_fifteen_after33850_4096 (balance h8192m) hz h15
  exact h8192 (Nat.dvd_of_mod_eq_zero h8192m)

theorem sieve_balance_data {n z : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hProd : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∃ P : Finset ℕ,
      ((2 ^ n.factorization 2 + 1) * (z ^ n.factorization z + 1) *
          ∏ p ∈ P, (p + 1)) = 2 * n ∧
      (∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ P) ∧
      (∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n) := by
  let P := (n.primeFactors.erase 2).erase z
  have hWithZ := (hUnique z).mpr rfl
  have hzDvd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hWithZ.2.2
  have hzMem : z ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hWithZ.2.1, Nat.mem_primeFactors.mpr ⟨hWithZ.1, hzDvd, hn⟩⟩
  have h2Mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
  have onlyZ (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) : ¬ p ^ 2 ∣ n :=
    fun h => hpz ((hUnique p).mp ⟨hp, hp2, h⟩)
  have simpleFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hd : p ∣ n) :
      p ∈ P :=
    Finset.mem_erase.mpr ⟨hpz, Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩⟩
  have remainders :
      (∏ p ∈ P, (1 + p ^ n.factorization p)) = ∏ p ∈ P, (p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpz := Finset.mem_erase.mp hp
    have hp2 := Finset.mem_erase.mp hpz.2
    have hPrime := Nat.prime_of_mem_primeFactors hp2.2
    have hd := Nat.dvd_of_mem_primeFactors hp2.2
    have hpos := hPrime.factorization_pos_of_dvd hn hd
    have hsmall : ¬ 2 ≤ n.factorization p := fun hle =>
      onlyZ p hPrime hp2.1 hpz.1 ((hPrime.pow_dvd_iff_le_factorization hn).mpr hle)
    have he : n.factorization p = 1 := by omega
    simp [he, Nat.add_comm]
  have hEq := hProd
  rw [← Finset.mul_prod_erase _ _ h2Mem, ← Finset.mul_prod_erase _ _ hzMem, ← Nat.mul_assoc] at hEq
  change (1 + 2 ^ n.factorization 2) * (1 + z ^ n.factorization z) *
      ∏ p ∈ P, (1 + p ^ n.factorization p) = 2 * n at hEq
  rw [remainders] at hEq
  refine ⟨P, ?_, simpleFactors, onlyZ⟩
  simpa only [Nat.add_comm 1] using hEq

/-- The exponent restriction in terms of the factorization of a unitary
perfect number. Supply its prime-power product equation as hProd. -/
theorem factorization_dvd8192_of_fifteen_after33850 {n z : ℕ}
    (hn : n ≠ 0) (h2 : 2 ∣ n) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hProd : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h32 : 32 ∣ n.factorization z) (h15 : 15 ∣ n.factorization z) :
    8192 ∣ n.factorization z := by
  obtain ⟨P, equation, simple, unique⟩ := sieve_balance_data hn h2 hUnique hProd
  exact dvd8192_of_fifteen_after33850 hz hp hlo hhi h32 h15 equation simple unique

/-! The next six valuations when 15 divides e. Primality of the large
divisors is checked with Lucas witnesses using the same modular powers. -/

private theorem power_eq_one_iff {p a e : ℕ} :
    (a : ZMod p) ^ e = 1 ↔ powModFast a p e = 1 % p := by
  rw [powModFast_spec]
  simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p

private theorem prime_of_lucas_data (p g : ℕ) (factors : List ℕ)
    (hv : factors.prod = p - 1) (hprime : ∀ r ∈ factors, r.Prime)
    (hpow : powModFast g p (p - 1) = 1 % p)
    (hcheck : factors.all (fun q => decide (powModFast g p ((p - 1) / q) ≠ 1 % p)) = true) :
    p.Prime := by
  refine lucas_primality p (g : ZMod p) (power_eq_one_iff.mpr hpow) ?_
  intro q hq hd he
  have hd' : q ∣ factors.prod := by rwa [hv]
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd'
  have hrq := (Nat.prime_dvd_prime_iff_eq hq (hprime r hr)).mp hqr
  subst r
  have hne := of_decide_eq_true ((List.all_eq_true.mp hcheck) q hr)
  exact hne (power_eq_one_iff.mp he)

private def lucasFactorPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 47, 53, 67, 101, 179, 227, 431, 443, 487, 643, 733, 769, 857, 1759, 2017, 2593, 3001, 3089, 3373, 5003, 6581, 9397, 9803, 13693, 32797, 37021, 59951, 85991, 89591, 93523, 536051, 1226209, 1272113, 1259408903]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem lucasFactorPrimes_sound : ∀ p ∈ lucasFactorPrimes, p.Prime := by
  unfold lucasFactorPrimes
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private theorem primes_of_lucas_factor_coverage {factors : List ℕ}
    (checked : factors.all (fun q => decide (q ∈ lucasFactorPrimes)) = true) :
    ∀ q ∈ factors, q.Prime :=
  fun q h => lucasFactorPrimes_sound q (of_decide_eq_true ((List.all_eq_true.mp checked) q h))

private theorem prime_by_lucas_1209139201 : Nat.Prime 1209139201 := by
  refine prime_of_lucas_data 1209139201 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 41]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_1475051521 : Nat.Prime 1475051521 := by
  refine prime_of_lucas_data 1475051521 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 3001]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_1634467841 : Nat.Prime 1634467841 := by
  refine prime_of_lucas_data 1634467841 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 29, 43]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_1694760961 : Nat.Prime 1694760961 := by
  refine prime_of_lucas_data 1694760961 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 431]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_1741946881 : Nat.Prime 1741946881 := by
  refine prime_of_lucas_data 1741946881 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 443]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_2095054849 : Nat.Prime 2095054849 := by
  refine prime_of_lucas_data 2095054849 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_2210529281 : Nat.Prime 2210529281 := by
  refine prime_of_lucas_data 2210529281 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 3373]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_2530508801 : Nat.Prime 2530508801 := by
  refine prime_of_lucas_data 2530508801 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 3089]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_2766667777 : Nat.Prime 2766667777 := by
  refine prime_of_lucas_data 2766667777 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1759]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_3177185281 : Nat.Prime 3177185281 := by
  refine prime_of_lucas_data 3177185281 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 101]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_3389521921 : Nat.Prime 3389521921 := by
  refine prime_of_lucas_data 3389521921 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 431]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_3730440193 : Nat.Prime 3730440193 := by
  refine prime_of_lucas_data 3730440193 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 53, 179]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_3854696449 : Nat.Prime 3854696449 := by
  refine prime_of_lucas_data 3854696449 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 9803]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_3928227841 : Nat.Prime 3928227841 := by
  refine prime_of_lucas_data 3928227841 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 37]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_4157767681 : Nat.Prime 4157767681 := by
  refine prime_of_lucas_data 4157767681 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 769]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_4340580353 : Nat.Prime 4340580353 := by
  refine prime_of_lucas_data 4340580353 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 487]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_5023203329 : Nat.Prime 5023203329 := by
  refine prime_of_lucas_data 5023203329 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 13, 67]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_7856455681 : Nat.Prime 7856455681 := by
  refine prime_of_lucas_data 7856455681 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 37]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_17614307329 : Nat.Prime 17614307329 := by
  refine prime_of_lucas_data 17614307329 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 89591]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_21342453761 : Nat.Prime 21342453761 := by
  refine prime_of_lucas_data 21342453761 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 19, 857]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_27535605761 : Nat.Prime 27535605761 := by
  refine prime_of_lucas_data 27535605761 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 13, 101]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_30668259329 : Nat.Prime 30668259329 := by
  refine prime_of_lucas_data 30668259329 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 19, 31, 227]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_37385666561 : Nat.Prime 37385666561 := by
  refine prime_of_lucas_data 37385666561 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 2593]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_39345192961 : Nat.Prime 39345192961 := by
  refine prime_of_lucas_data 39345192961 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5003]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_43913297921 : Nat.Prime 43913297921 := by
  refine prime_of_lucas_data 43913297921 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 536051]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_63554191361 : Nat.Prime 63554191361 := by
  refine prime_of_lucas_data 63554191361 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 19, 29]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_90677441017 : Nat.Prime 90677441017 := by
  refine prime_of_lucas_data 90677441017 5 [2, 2, 2, 3, 3, 1259408903]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_112710123521 : Nat.Prime 112710123521 := by
  refine prime_of_lucas_data 112710123521 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 85991]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_149300051969 : Nat.Prime 149300051969 := by
  refine prime_of_lucas_data 149300051969 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 59951]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_171313201153 : Nat.Prime 171313201153 := by
  refine prime_of_lucas_data 171313201153 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2017]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_243398606849 : Nat.Prime 243398606849 := by
  refine prime_of_lucas_data 243398606849 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 19, 643]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_257926103041 : Nat.Prime 257926103041 := by
  refine prime_of_lucas_data 257926103041 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 32797]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_273433755649 : Nat.Prime 273433755649 := by
  refine prime_of_lucas_data 273433755649 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 37, 9397]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_319156387841 : Nat.Prime 319156387841 := by
  refine prime_of_lucas_data 319156387841 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 37, 6581]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_321443332097 : Nat.Prime 321443332097 := by
  refine prime_of_lucas_data 321443332097 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1226209]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_524060983297 : Nat.Prime 524060983297 := by
  refine prime_of_lucas_data 524060983297 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37021]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_625268981761 : Nat.Prime 625268981761 := by
  refine prime_of_lucas_data 625268981761 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 1272113]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_722489835521 : Nat.Prime 722489835521 := by
  refine prime_of_lucas_data 722489835521 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 733]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_1399919738881 : Nat.Prime 1399919738881 := by
  refine prime_of_lucas_data 1399919738881 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 13693]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private theorem prime_by_lucas_13238906388481 : Nat.Prime 13238906388481 := by
  refine prime_of_lucas_data 13238906388481 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 93523]
    (by decide) (primes_of_lucas_factor_coverage (by decide)) (by decide) (by decide)

private def primesForLargeValuations : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 41,
  47, 53, 59, 79, 89, 97, 101, 137, 139, 173,
  181, 199, 293, 349, 619, 761, 1181, 1231, 1493, 5081,
  6737, 6961, 8369, 13537, 13921, 18119, 35747, 65537, 136879, 139121,
  147457, 163841, 557057, 700781, 786433, 1032193, 1179649, 1376257, 1608611, 1613149,
  2572289, 2654209, 2843429, 3604481, 5767169, 7340033, 8650753, 9502721, 10715137, 11272193,
  12217783, 13631489, 14155777, 14942209, 21626881, 24772609, 25341637, 26214401, 27962027, 35389441,
  36175873, 37306369, 38535169, 58163201, 65613199, 96010241, 101711873, 104857601, 111575041, 115081217,
  124665857, 130744321, 141557761, 147849217, 151388161, 161136641, 167772161, 171048961, 203735041, 238878721,
  239861761, 302776321, 306708481, 391643137, 456032257, 497221633, 501350401, 597688321, 658882561, 753664001,
  786432001, 802160641, 983826433, 1209139201, 1475051521, 1634467841, 1694760961, 1741946881, 2095054849, 2210529281,
  2530508801, 2766667777, 3177185281, 3389521921, 3730440193, 3854696449, 3928227841, 4157767681, 4340580353, 5023203329,
  7856455681, 17614307329, 21342453761, 27535605761, 30668259329, 37385666561, 39345192961, 43913297921, 63554191361, 90677441017,
  112710123521, 149300051969, 171313201153, 243398606849, 257926103041, 273433755649, 319156387841, 321443332097, 524060983297, 625268981761,
  722489835521, 1399919738881, 13238906388481
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem primesForLargeValuations_sound : ∀ p ∈ primesForLargeValuations, p.Prime := by
  unfold primesForLargeValuations
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons prime_by_lucas_1209139201 <|
    prime_cons prime_by_lucas_1475051521 <|
    prime_cons prime_by_lucas_1634467841 <|
    prime_cons prime_by_lucas_1694760961 <|
    prime_cons prime_by_lucas_1741946881 <|
    prime_cons prime_by_lucas_2095054849 <|
    prime_cons prime_by_lucas_2210529281 <|
    prime_cons prime_by_lucas_2530508801 <|
    prime_cons prime_by_lucas_2766667777 <|
    prime_cons prime_by_lucas_3177185281 <|
    prime_cons prime_by_lucas_3389521921 <|
    prime_cons prime_by_lucas_3730440193 <|
    prime_cons prime_by_lucas_3854696449 <|
    prime_cons prime_by_lucas_3928227841 <|
    prime_cons prime_by_lucas_4157767681 <|
    prime_cons prime_by_lucas_4340580353 <|
    prime_cons prime_by_lucas_5023203329 <|
    prime_cons prime_by_lucas_7856455681 <|
    prime_cons prime_by_lucas_17614307329 <|
    prime_cons prime_by_lucas_21342453761 <|
    prime_cons prime_by_lucas_27535605761 <|
    prime_cons prime_by_lucas_30668259329 <|
    prime_cons prime_by_lucas_37385666561 <|
    prime_cons prime_by_lucas_39345192961 <|
    prime_cons prime_by_lucas_43913297921 <|
    prime_cons prime_by_lucas_63554191361 <|
    prime_cons prime_by_lucas_90677441017 <|
    prime_cons prime_by_lucas_112710123521 <|
    prime_cons prime_by_lucas_149300051969 <|
    prime_cons prime_by_lucas_171313201153 <|
    prime_cons prime_by_lucas_243398606849 <|
    prime_cons prime_by_lucas_257926103041 <|
    prime_cons prime_by_lucas_273433755649 <|
    prime_cons prime_by_lucas_319156387841 <|
    prime_cons prime_by_lucas_321443332097 <|
    prime_cons prime_by_lucas_524060983297 <|
    prime_cons prime_by_lucas_625268981761 <|
    prime_cons prime_by_lucas_722489835521 <|
    prime_cons prime_by_lucas_1399919738881 <|
    prime_cons prime_by_lucas_13238906388481 <|
    primes_nil

private def certificates33850_122880 : List Certificate := [
  ⟨11, [(1399919738881, 0), (1613149, 1399919738881)], .square 5 1613149⟩,
  ⟨13, [(147457, 0), (2654209, 0)], .pair 17 147457 2654209⟩,
  ⟨17, [(65537, 0)], .square 3 65537⟩,
  ⟨19, [(163841, 0), (1475051521, 0)], .pair 7 163841 1475051521⟩,
  ⟨23, [(163841, 0), (10715137, 0)], .pair 7 163841 10715137⟩,
  ⟨37, [(161136641, 0), (17, 161136641)], .square 3 17⟩,
  ⟨41, [(30668259329, 0)], .square 3 30668259329⟩,
  ⟨53, [(497221633, 0), (13, 497221633)], .pair 7 497221633 13⟩,
  ⟨61, [(203735041, 0)], .square 7 203735041⟩,
  ⟨71, [(65537, 0)], .square 3 65537⟩,
  ⟨79, [(65537, 0)], .square 3 65537⟩,
  ⟨83, [(625268981761, 0), (13921, 625268981761), (6961, 13921)], .square 59 6961⟩,
  ⟨97, [(147457, 0), (17, 147457)], .square 3 17⟩,
  ⟨137, [(2572289, 0)], .square 3 2572289⟩,
  ⟨139, [(43913297921, 0), (8369, 43913297921)], .square 3 8369⟩,
  ⟨157, [(147457, 0), (17, 147457)], .square 3 17⟩,
  ⟨173, [(17614307329, 0), (619, 17614307329)], .pair 5 17614307329 619⟩,
  ⟨199, [(37306369, 0), (5, 37306369), (101, 37306369)], .pair 3 5 101⟩,
  ⟨229, [(1032193, 0), (23, 1032193), (1181, 1032193)], .pair 3 23 1181⟩,
  ⟨257, [(124665857, 0)], .square 3 124665857⟩,
  ⟨331, [(658882561, 0), (13, 658882561), (25341637, 658882561)], .pair 7 13 25341637⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_122880_checked :
    certificates33850_122880.all (checkCertificate primesForLargeValuations 122880) = true := by decide

def remainingAfter33850_122880 : List ℕ := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_122880 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_122880.map Certificate.z ∨ q ∈ remainingAfter33850_122880)) = true := by decide

theorem mem_remainingAfter33850_122880 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 8192 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_122880 := by
  have he : e % (2 * (15 * 8192)) = 15 * 8192 :=
    odd_multiple_residue (k := 8192) h.exponent h15 (by decide)
  have hb : PowerBalance 122880 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForLargeValuations_sound hb hz certificates33850_122880_checked coverage33850_122880

private def certificates33850_245760 : List Certificate := [
  ⟨11, [(1179649, 0)], .square 5 1179649⟩,
  ⟨13, [(58163201, 0)], .square 3 58163201⟩,
  ⟨17, [(163841, 0), (47, 163841)], .pair 3 163841 47⟩,
  ⟨19, [(65537, 0)], .square 3 65537⟩,
  ⟨23, [(1376257, 0), (13, 1376257), (1231, 1376257)], .pair 7 13 1231⟩,
  ⟨37, [(65537, 0)], .square 3 65537⟩,
  ⟨41, [(111575041, 0), (139121, 111575041)], .square 3 139121⟩,
  ⟨53, [(65537, 0)], .square 3 65537⟩,
  ⟨61, [(35389441, 0), (11, 35389441), (1608611, 35389441)], .pair 3 11 1608611⟩,
  ⟨71, [(4157767681, 0)], .square 19 4157767681⟩,
  ⟨79, [(163841, 0), (238878721, 0)], .pair 47 163841 238878721⟩,
  ⟨83, [(163841, 0), (456032257, 0)], .pair 47 163841 456032257⟩,
  ⟨97, [(65537, 0)], .square 3 65537⟩,
  ⟨137, [(3854696449, 0)], .square 5 3854696449⟩,
  ⟨139, [(101711873, 0)], .square 11 101711873⟩,
  ⟨157, [(96010241, 0)], .square 29 96010241⟩,
  ⟨173, [(557057, 0), (2530508801, 0)], .pair 3 557057 2530508801⟩,
  ⟨199, [(65537, 0)], .square 3 65537⟩,
  ⟨229, [(65537, 0)], .square 3 65537⟩,
  ⟨257, [(163841, 0), (47, 163841)], .pair 3 163841 47⟩,
  ⟨331, [(163841, 0), (557057, 0)], .pair 3 163841 557057⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_245760_checked :
    certificates33850_245760.all (checkCertificate primesForLargeValuations 245760) = true := by decide

def remainingAfter33850_245760 : List ℕ := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_245760 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_245760.map Certificate.z ∨ q ∈ remainingAfter33850_245760)) = true := by decide

theorem mem_remainingAfter33850_245760 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 16384 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_245760 := by
  have he : e % (2 * (15 * 16384)) = 15 * 16384 :=
    odd_multiple_residue (k := 16384) h.exponent h15 (by decide)
  have hb : PowerBalance 245760 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForLargeValuations_sound hb hz certificates33850_245760_checked coverage33850_245760

private def certificates33850_491520 : List Certificate := [
  ⟨11, [(65537, 0)], .square 3 65537⟩,
  ⟨13, [(130744321, 0), (53, 130744321)], .square 3 53⟩,
  ⟨17, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨19, [(1209139201, 0), (47, 1209139201), (761, 1209139201)], .pair 3 47 761⟩,
  ⟨23, [(65537, 0)], .square 3 65537⟩,
  ⟨37, [(3604481, 0)], .square 3 3604481⟩,
  ⟨41, [(65537, 0)], .square 3 65537⟩,
  ⟨53, [(1634467841, 0)], .square 3 1634467841⟩,
  ⟨61, [(65537, 0)], .square 3 65537⟩,
  ⟨71, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨79, [(9502721, 0)], .square 3 9502721⟩,
  ⟨83, [(65537, 0)], .square 3 65537⟩,
  ⟨97, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨137, [(65537, 0)], .square 3 65537⟩,
  ⟨139, [(65537, 0)], .square 3 65537⟩,
  ⟨157, [(1179649, 0)], .square 5 1179649⟩,
  ⟨173, [(65537, 0)], .square 3 65537⟩,
  ⟨199, [(171048961, 0), (12217783, 171048961)], .square 23 12217783⟩,
  ⟨229, [(13238906388481, 0), (90677441017, 13238906388481), (65613199, 90677441017)], .square 5 65613199⟩,
  ⟨257, [(11272193, 0)], .square 3 11272193⟩,
  ⟨331, [(65537, 0)], .square 3 65537⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_491520_checked :
    certificates33850_491520.all (checkCertificate primesForLargeValuations 491520) = true := by decide

def remainingAfter33850_491520 : List ℕ := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_491520 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_491520.map Certificate.z ∨ q ∈ remainingAfter33850_491520)) = true := by decide

theorem mem_remainingAfter33850_491520 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 32768 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_491520 := by
  have he : e % (2 * (15 * 32768)) = 15 * 32768 :=
    odd_multiple_residue (k := 32768) h.exponent h15 (by decide)
  have hb : PowerBalance 491520 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForLargeValuations_sound hb hz certificates33850_491520_checked coverage33850_491520

private def certificates33850_983040 : List Certificate := [
  ⟨11, [(149300051969, 0), (5, 149300051969)], .pair 3 149300051969 5⟩,
  ⟨13, [(13631489, 0)], .square 3 13631489⟩,
  ⟨17, [(14155777, 0)], .square 13 14155777⟩,
  ⟨19, [(27535605761, 0)], .square 7 27535605761⟩,
  ⟨23, [(63554191361, 0)], .square 3 63554191361⟩,
  ⟨37, [(2210529281, 0), (59, 2210529281)], .pair 3 2210529281 59⟩,
  ⟨41, [(1179649, 0)], .square 5 1179649⟩,
  ⟨53, [(983826433, 0), (173, 983826433), (2843429, 983826433)], .pair 3 173 2843429⟩,
  ⟨61, [(5023203329, 0), (321443332097, 0)], .pair 3 5023203329 321443332097⟩,
  ⟨71, [(171313201153, 0), (5081, 171313201153)], .square 11 5081⟩,
  ⟨79, [(3730440193, 0), (722489835521, 0)], .pair 13 3730440193 722489835521⟩,
  ⟨83, [(8650753, 0)], .square 7 8650753⟩,
  ⟨97, [(21626881, 0), (79, 21626881), (136879, 21626881)], .pair 5 79 136879⟩,
  ⟨137, [(24772609, 0), (5, 24772609), (23, 24772609)], .pair 3 5 23⟩,
  ⟨139, [(1179649, 0)], .square 5 1179649⟩,
  ⟨157, [(786432001, 0)], .square 17 786432001⟩,
  ⟨173, [(319156387841, 0), (6737, 319156387841)], .pair 3 319156387841 6737⟩,
  ⟨199, [(36175873, 0), (501350401, 0)], .pair 7 36175873 501350401⟩,
  ⟨229, [(1741946881, 0)], .square 13 1741946881⟩,
  ⟨257, [(1179649, 0)], .square 5 1179649⟩,
  ⟨331, [(243398606849, 0)], .square 3 243398606849⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_983040_checked :
    certificates33850_983040.all (checkCertificate primesForLargeValuations 983040) = true := by decide

def remainingAfter33850_983040 : List ℕ := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_983040 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_983040.map Certificate.z ∨ q ∈ remainingAfter33850_983040)) = true := by decide

theorem mem_remainingAfter33850_983040 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 65536 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_983040 := by
  have he : e % (2 * (15 * 65536)) = 15 * 65536 :=
    odd_multiple_residue (k := 65536) h.exponent h15 (by decide)
  have hb : PowerBalance 983040 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForLargeValuations_sound hb hz certificates33850_983040_checked coverage33850_983040

private def certificates33850_1966080 : List Certificate := [
  ⟨11, [(753664001, 0)], .square 7 753664001⟩,
  ⟨13, [(786433, 0), (147849217, 0)], .pair 11 786433 147849217⟩,
  ⟨17, [(8650753, 0)], .square 7 8650753⟩,
  ⟨19, [(8650753, 0)], .square 7 8650753⟩,
  ⟨23, [(273433755649, 0)], .square 5 273433755649⟩,
  ⟨37, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨41, [(786433, 0), (21342453761, 0), (11, 786433)], .pair 3 21342453761 11⟩,
  ⟨53, [(786433, 0), (147849217, 0)], .pair 11 786433 147849217⟩,
  ⟨61, [(14155777, 0)], .square 13 14155777⟩,
  ⟨71, [(112710123521, 0)], .square 3 112710123521⟩,
  ⟨79, [(7340033, 0), (13, 7340033), (139, 7340033)], .pair 7 13 139⟩,
  ⟨83, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨97, [(37385666561, 0), (1493, 37385666561)], .square 3 1493⟩,
  ⟨137, [(239861761, 0)], .square 7 239861761⟩,
  ⟨139, [(786433, 0), (35747, 786433)], .square 3 35747⟩,
  ⟨157, [(115081217, 0)], .square 3 115081217⟩,
  ⟨173, [(14942209, 0), (38535169, 0)], .pair 5 14942209 38535169⟩,
  ⟨199, [(141557761, 0), (101, 141557761), (700781, 141557761)], .pair 3 101 700781⟩,
  ⟨229, [(391643137, 0)], .square 293 391643137⟩,
  ⟨257, [(239861761, 0)], .square 7 239861761⟩,
  ⟨331, [(302776321, 0), (151388161, 302776321)], .square 23 151388161⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_1966080_checked :
    certificates33850_1966080.all (checkCertificate primesForLargeValuations 1966080) = true := by decide

def remainingAfter33850_1966080 : List ℕ := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_1966080 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_1966080.map Certificate.z ∨ q ∈ remainingAfter33850_1966080)) = true := by decide

theorem mem_remainingAfter33850_1966080 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 131072 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_1966080 := by
  have he : e % (2 * (15 * 131072)) = 15 * 131072 :=
    odd_multiple_residue (k := 131072) h.exponent h15 (by decide)
  have hb : PowerBalance 1966080 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForLargeValuations_sound hb hz certificates33850_1966080_checked coverage33850_1966080

private def certificates33850_3932160 : List Certificate := [
  ⟨11, [(257926103041, 0), (41, 257926103041), (18119, 257926103041)], .pair 3 41 18119⟩,
  ⟨13, [(2095054849, 0)], .square 5 2095054849⟩,
  ⟨17, [(39345192961, 0), (97, 39345192961)], .square 7 97⟩,
  ⟨19, [(26214401, 0), (137, 26214401)], .pair 3 26214401 137⟩,
  ⟨23, [(4340580353, 0)], .square 3 4340580353⟩,
  ⟨37, [(524060983297, 0), (349, 524060983297)], .square 5 349⟩,
  ⟨41, [(14155777, 0)], .square 13 14155777⟩,
  ⟨53, [(104857601, 0), (7856455681, 0), (13537, 104857601), (3928227841, 7856455681)], .pair 7 13537 3928227841⟩,
  ⟨61, [(802160641, 0), (199, 802160641)], .square 5 199⟩,
  ⟨71, [(3389521921, 0), (1694760961, 3389521921), (89, 1694760961)], .square 3 89⟩,
  ⟨79, [(3177185281, 0)], .square 59 3177185281⟩,
  ⟨83, [(167772161, 0), (27962027, 167772161)], .square 3 27962027⟩,
  ⟨97, [(14155777, 0)], .square 13 14155777⟩,
  ⟨137, [(306708481, 0)], .square 181 306708481⟩,
  ⟨139, [(5767169, 0), (26214401, 0)], .pair 3 5767169 26214401⟩,
  ⟨157, [(141557761, 0), (101, 141557761), (700781, 141557761)], .pair 3 101 700781⟩,
  ⟨173, [(597688321, 0), (2766667777, 0)], .pair 7 597688321 2766667777⟩,
  ⟨199, [(101711873, 0)], .square 11 101711873⟩,
  ⟨257, [(26214401, 0), (137, 26214401)], .pair 3 26214401 137⟩,
  ⟨331, [(14155777, 0)], .square 13 14155777⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_3932160_checked :
    certificates33850_3932160.all (checkCertificate primesForLargeValuations 3932160) = true := by decide

def remainingAfter33850_3932160 : List ℕ := [229]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_3932160 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_3932160.map Certificate.z ∨ q ∈ remainingAfter33850_3932160)) = true := by decide

theorem mem_remainingAfter33850_3932160 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 262144 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_3932160 := by
  have he : e % (2 * (15 * 262144)) = 15 * 262144 :=
    odd_multiple_residue (k := 262144) h.exponent h15 (by decide)
  have hb : PowerBalance 3932160 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForLargeValuations_sound hb hz certificates33850_3932160_checked coverage33850_3932160

/-- For the exceptional primes left by reduction 33850, the product
equation forces divisibility by 262144 when 32 and 15 divide the exponent. -/
theorem factorization_dvd262144_of_fifteen_after33850 {n z : ℕ}
    (hn : n ≠ 0) (h2 : 2 ∣ n) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) (hhi : z < 2100)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hProd : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h32 : 32 ∣ n.factorization z) (h15 : 15 ∣ n.factorization z) :
    262144 ∣ n.factorization z := by
  obtain ⟨P, equation, simple, unique⟩ := sieve_balance_data hn h2 hUnique hProd
  let e := n.factorization z
  have balance {k : ℕ} (he : e % (2 * k) = k) : PowerBalance k n (n.factorization 2) z e P :=
    ⟨he, equation, simple, unique⟩
  have hd : 8192 ∣ e :=
    dvd8192_of_fifteen_after33850 hz hp hlo hhi h32 h15 equation simple unique
  rcases (mod_two_mul_cases (Nat.mod_eq_zero_of_dvd hd)).symm with h16384 | h16384
  · have ha := mem_remainingAfter33850_122880 (balance h16384) hz h15
    simp [remainingAfter33850_122880] at ha
  rcases (mod_two_mul_cases h16384).symm with h32768 | h32768
  · have ha := mem_remainingAfter33850_245760 (balance h32768) hz h15
    simp [remainingAfter33850_245760] at ha
  rcases (mod_two_mul_cases h32768).symm with h65536 | h65536
  · have ha := mem_remainingAfter33850_491520 (balance h65536) hz h15
    simp [remainingAfter33850_491520] at ha
  rcases (mod_two_mul_cases h65536).symm with h131072 | h131072
  · have ha := mem_remainingAfter33850_983040 (balance h131072) hz h15
    simp [remainingAfter33850_983040] at ha
  rcases (mod_two_mul_cases h131072).symm with h262144 | h262144
  · have ha := mem_remainingAfter33850_1966080 (balance h262144) hz h15
    simp [remainingAfter33850_1966080] at ha
  exact Nat.dvd_of_mod_eq_zero h262144

/-! Candidate tables for valuations 19 and 20, and certified exclusions
using further odd divisors of the exponent for the surviving primes. -/

private def frontierLucasSmallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 53, 59, 61, 67, 97, 113, 167, 193, 211, 331, 359, 373, 479, 823, 983, 1069, 1223, 1889, 2087, 3083, 3271, 5167, 6421, 14767, 17683, 18451, 21713, 55511, 285101, 583801, 7067443]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem frontierLucasSmallPrimes_sound : ∀ p ∈ frontierLucasSmallPrimes, p.Prime := by
  unfold frontierLucasSmallPrimes
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private theorem frontier_lucas_factor_members {factors : List ℕ}
    (h : factors.all (fun q => decide (q ∈ frontierLucasSmallPrimes)) = true) :
    ∀ q ∈ factors, q.Prime :=
  fun q hq => frontierLucasSmallPrimes_sound q (of_decide_eq_true ((List.all_eq_true.mp h) q hq))

private theorem prime_frontier_1012924417 : Nat.Prime 1012924417 := by
  refine prime_of_lucas_data 1012924417 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 23]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_1085276161 : Nat.Prime 1085276161 := by
  refine prime_of_lucas_data 1085276161 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 23]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_1127219201 : Nat.Prime 1127219201 := by
  refine prime_of_lucas_data 1127219201 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 43]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_1205862401 : Nat.Prime 1205862401 := by
  refine prime_of_lucas_data 1205862401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 23]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_2212495361 : Nat.Prime 2212495361 := by
  refine prime_of_lucas_data 2212495361 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 211]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_2451570689 : Nat.Prime 2451570689 := by
  refine prime_of_lucas_data 2451570689 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 167]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_3255828481 : Nat.Prime 3255828481 := by
  refine prime_of_lucas_data 3255828481 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 23]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_3414163457 : Nat.Prime 3414163457 := by
  refine prime_of_lucas_data 3414163457 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 37]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_3476029441 : Nat.Prime 3476029441 := by
  refine prime_of_lucas_data 3476029441 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 17]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_3510632449 : Nat.Prime 3510632449 := by
  refine prime_of_lucas_data 3510632449 41 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 31]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_5505024001 : Nat.Prime 5505024001 := by
  refine prime_of_lucas_data 5505024001 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 7]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_5788139521 : Nat.Prime 5788139521 := by
  refine prime_of_lucas_data 5788139521 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 23]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_6233484727 : Nat.Prime 6233484727 := by
  refine prime_of_lucas_data 6233484727 5 [2, 3, 3, 7, 7, 7067443]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_6511656961 : Nat.Prime 6511656961 := by
  refine prime_of_lucas_data 6511656961 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 23]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_6952058881 : Nat.Prime 6952058881 := by
  refine prime_of_lucas_data 6952058881 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 17]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_8604614657 : Nat.Prime 8604614657 := by
  refine prime_of_lucas_data 8604614657 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 373]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_11135877121 : Nat.Prime 11135877121 := by
  refine prime_of_lucas_data 11135877121 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 59]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_11341398017 : Nat.Prime 11341398017 := by
  refine prime_of_lucas_data 11341398017 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_21497905153 : Nat.Prime 21497905153 := by
  refine prime_of_lucas_data 21497905153 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 67]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_24625807361 : Nat.Prime 24625807361 := by
  refine prime_of_lucas_data 24625807361 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 61]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_26902265857 : Nat.Prime 26902265857 := by
  refine prime_of_lucas_data 26902265857 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1069]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_43571478529 : Nat.Prime 43571478529 := by
  refine prime_of_lucas_data 43571478529 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 19]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_48349839361 : Nat.Prime 48349839361 := by
  refine prime_of_lucas_data 48349839361 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 53]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_54179921921 : Nat.Prime 54179921921 := by
  refine prime_of_lucas_data 54179921921 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5167]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_54735667201 : Nat.Prime 54735667201 := by
  refine prime_of_lucas_data 54735667201 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 29]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_77007421441 : Nat.Prime 77007421441 := by
  refine prime_of_lucas_data 77007421441 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 17]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_78137786369 : Nat.Prime 78137786369 := by
  refine prime_of_lucas_data 78137786369 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 37, 53]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_87268786177 : Nat.Prime 87268786177 := by
  refine prime_of_lucas_data 87268786177 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 13, 97]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_103599308801 : Nat.Prime 103599308801 := by
  refine prime_of_lucas_data 103599308801 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 13, 19]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_114535956481 : Nat.Prime 114535956481 := by
  refine prime_of_lucas_data 114535956481 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 331]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_140035227649 : Nat.Prime 140035227649 := by
  refine prime_of_lucas_data 140035227649 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 359]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_166595657729 : Nat.Prime 166595657729 := by
  refine prime_of_lucas_data 166595657729 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 37, 113]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_215426793473 : Nat.Prime 215426793473 := by
  refine prime_of_lucas_data 215426793473 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 19, 983]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_389231411201 : Nat.Prime 389231411201 := by
  refine prime_of_lucas_data 389231411201 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 29]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_582343458817 : Nat.Prime 582343458817 := by
  refine prime_of_lucas_data 582343458817 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 1889]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_607125504001 : Nat.Prime 607125504001 := by
  refine prime_of_lucas_data 607125504001 58 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 193]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_796870574081 : Nat.Prime 796870574081 := by
  refine prime_of_lucas_data 796870574081 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 21713]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_989224501249 : Nat.Prime 989224501249 := by
  refine prime_of_lucas_data 989224501249 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 3083]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_1131128291329 : Nat.Prime 1131128291329 := by
  refine prime_of_lucas_data 1131128291329 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 6421]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_2090383441921 : Nat.Prime 2090383441921 := by
  refine prime_of_lucas_data 2090383441921 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 14767]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_3774952243201 : Nat.Prime 3774952243201 := by
  refine prime_of_lucas_data 3774952243201 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 23, 2087]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_4556524093441 : Nat.Prime 4556524093441 := by
  refine prime_of_lucas_data 4556524093441 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 823]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_4946326978561 : Nat.Prime 4946326978561 := by
  refine prime_of_lucas_data 4946326978561 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 11, 23, 113]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_7863816683521 : Nat.Prime 7863816683521 := by
  refine prime_of_lucas_data 7863816683521 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 31]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_13688766188059 : Nat.Prime 13688766188059 := by
  refine prime_of_lucas_data 13688766188059 2 [2, 3, 13, 17, 17683, 583801]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_17760799162369 : Nat.Prime 17760799162369 := by
  refine prime_of_lucas_data 17760799162369 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 17, 18451]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_17927910719489 : Nat.Prime 17927910719489 := by
  refine prime_of_lucas_data 17927910719489 12 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 11, 55511]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_18181858000897 : Nat.Prime 18181858000897 := by
  refine prime_of_lucas_data 18181858000897 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 31, 3271]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private theorem prime_frontier_101355151687681 : Nat.Prime 101355151687681 := by
  refine prime_of_lucas_data 101355151687681 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 479, 1223]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem prime_frontier_520173115146241 : Nat.Prime 520173115146241 := by
  refine prime_of_lucas_data 520173115146241 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 285101]
    (by decide) (frontier_lucas_factor_members (by decide)) (by decide) (by decide)

private def primesForFrontier : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 29, 41, 43,
  47, 59, 89, 101, 107, 113, 137, 139, 149, 181,
  233, 251, 349, 431, 491, 653, 953, 1109, 1129, 1291,
  1493, 2053, 12113, 33149, 36899, 92459, 175069, 285533, 700781, 2277941,
  2871101, 3000859, 4697293, 5126221, 7340033, 12183673, 13631489, 14155777, 23068673, 26214401,
  28311553, 28559899, 49032911, 69206017, 70254593, 81788929, 104857601, 113246209, 114032641, 117964801,
  120586241, 132120577, 136314881, 138412033, 141557761, 155189249, 178782209, 199229441, 200977067, 204472321,
  228065281, 230686721, 306708481, 330301441, 399507457, 569027243, 597688321, 639631361, 715128833, 779185591,
  786432001, 880803841, 943718401, 957349889, 970643699, 1012924417, 1085276161, 1127219201, 1205862401, 2212495361,
  2451570689, 3177185281, 3255828481, 3414163457, 3476029441, 3510632449, 5505024001, 5788139521, 6233484727, 6511656961,
  6952058881, 8604614657, 11135877121, 11341398017, 21497905153, 24625807361, 26902265857, 43571478529, 48349839361, 54179921921,
  54735667201, 77007421441, 78137786369, 87268786177, 103599308801, 114535956481, 140035227649, 166595657729, 215426793473, 389231411201,
  582343458817, 607125504001, 796870574081, 989224501249, 1131128291329, 2090383441921, 3774952243201, 4556524093441, 4946326978561, 7863816683521,
  13688766188059, 17760799162369, 17927910719489, 18181858000897, 101355151687681, 520173115146241
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem primesForFrontier_sound : ∀ p ∈ primesForFrontier, p.Prime := by
  unfold primesForFrontier
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons prime_frontier_1012924417 <|
    prime_cons prime_frontier_1085276161 <|
    prime_cons prime_frontier_1127219201 <|
    prime_cons prime_frontier_1205862401 <|
    prime_cons prime_frontier_2212495361 <|
    prime_cons prime_frontier_2451570689 <|
    prime_cons prime_by_lucas_3177185281 <|
    prime_cons prime_frontier_3255828481 <|
    prime_cons prime_frontier_3414163457 <|
    prime_cons prime_frontier_3476029441 <|
    prime_cons prime_frontier_3510632449 <|
    prime_cons prime_frontier_5505024001 <|
    prime_cons prime_frontier_5788139521 <|
    prime_cons prime_frontier_6233484727 <|
    prime_cons prime_frontier_6511656961 <|
    prime_cons prime_frontier_6952058881 <|
    prime_cons prime_frontier_8604614657 <|
    prime_cons prime_frontier_11135877121 <|
    prime_cons prime_frontier_11341398017 <|
    prime_cons prime_frontier_21497905153 <|
    prime_cons prime_frontier_24625807361 <|
    prime_cons prime_frontier_26902265857 <|
    prime_cons prime_frontier_43571478529 <|
    prime_cons prime_frontier_48349839361 <|
    prime_cons prime_frontier_54179921921 <|
    prime_cons prime_frontier_54735667201 <|
    prime_cons prime_frontier_77007421441 <|
    prime_cons prime_frontier_78137786369 <|
    prime_cons prime_frontier_87268786177 <|
    prime_cons prime_frontier_103599308801 <|
    prime_cons prime_frontier_114535956481 <|
    prime_cons prime_frontier_140035227649 <|
    prime_cons prime_frontier_166595657729 <|
    prime_cons prime_frontier_215426793473 <|
    prime_cons prime_frontier_389231411201 <|
    prime_cons prime_frontier_582343458817 <|
    prime_cons prime_frontier_607125504001 <|
    prime_cons prime_frontier_796870574081 <|
    prime_cons prime_frontier_989224501249 <|
    prime_cons prime_frontier_1131128291329 <|
    prime_cons prime_frontier_2090383441921 <|
    prime_cons prime_frontier_3774952243201 <|
    prime_cons prime_frontier_4556524093441 <|
    prime_cons prime_frontier_4946326978561 <|
    prime_cons prime_frontier_7863816683521 <|
    prime_cons prime_frontier_13688766188059 <|
    prime_cons prime_frontier_17760799162369 <|
    prime_cons prime_frontier_17927910719489 <|
    prime_cons prime_frontier_18181858000897 <|
    prime_cons prime_frontier_101355151687681 <|
    prime_cons prime_frontier_520173115146241 <|
    primes_nil

private def certificates33850_7864320 : List Certificate := [
  ⟨11, [(70254593, 0)], .square 3 70254593⟩,
  ⟨17, [(796870574081, 0)], .square 3 796870574081⟩,
  ⟨19, [(28311553, 0), (14155777, 28311553)], .square 13 14155777⟩,
  ⟨23, [(957349889, 0)], .square 3 957349889⟩,
  ⟨37, [(13631489, 0)], .square 3 13631489⟩,
  ⟨41, [(1085276161, 0), (28559899, 1085276161)], .square 5 28559899⟩,
  ⟨53, [(141557761, 0), (78137786369, 0), (101, 141557761)], .pair 3 78137786369 101⟩,
  ⟨61, [(104857601, 0), (1291, 104857601), (17, 1291)], .square 3 17⟩,
  ⟨71, [(7340033, 0), (13, 7340033), (139, 7340033)], .pair 7 13 139⟩,
  ⟨79, [(26214401, 0), (137, 26214401)], .pair 3 26214401 137⟩,
  ⟨83, [(2090383441921, 0), (139, 2090383441921), (1109, 2090383441921)], .pair 5 139 1109⟩,
  ⟨97, [(204472321, 0), (1493, 204472321)], .square 3 1493⟩,
  ⟨137, [(1127219201, 0)], .square 3 1127219201⟩,
  ⟨139, [(87268786177, 0), (6233484727, 87268786177), (779185591, 6233484727), (5126221, 779185591), (89, 5126221)], .square 3 89⟩,
  ⟨157, [(1205862401, 0), (200977067, 1205862401)], .pair 3 1205862401 200977067⟩,
  ⟨173, [(399507457, 0), (175069, 399507457)], .pair 7 399507457 175069⟩,
  ⟨199, [(155189249, 0)], .square 3 155189249⟩,
  ⟨229, [(113246209, 0), (5, 113246209), (11, 113246209)], .pair 3 5 11⟩,
  ⟨331, [(81788929, 0), (5, 81788929), (47, 81788929)], .pair 3 5 47⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_7864320_checked :
    certificates33850_7864320.all (checkCertificate primesForFrontier 7864320) = true := by decide

def remainingAfter33850_7864320 : List ℕ := [13, 257]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_7864320 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_7864320.map Certificate.z ∨ q ∈ remainingAfter33850_7864320)) = true := by decide

theorem mem_remainingAfter33850_7864320 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 524288 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_7864320 := by
  have he : e % (2 * (15 * 524288)) = 15 * 524288 :=
    odd_multiple_residue (k := 524288) h.exponent h15 (by decide)
  have hb : PowerBalance 7864320 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForFrontier_sound hb hz certificates33850_7864320_checked coverage33850_7864320

private def certificates33850_15728640 : List Certificate := [
  ⟨11, [(880803841, 0), (233, 880803841)], .square 3 233⟩,
  ⟨13, [(8604614657, 0), (54179921921, 0)], .pair 3 8604614657 54179921921⟩,
  ⟨17, [(639631361, 0), (92459, 639631361)], .pair 3 639631361 92459⟩,
  ⟨19, [(230686721, 0)], .square 3 230686721⟩,
  ⟨23, [(136314881, 0)], .square 3 136314881⟩,
  ⟨37, [(582343458817, 0)], .square 11 582343458817⟩,
  ⟨41, [(989224501249, 0)], .square 5 989224501249⟩,
  ⟨53, [(786432001, 0)], .square 17 786432001⟩,
  ⟨61, [(5505024001, 0)], .square 43 5505024001⟩,
  ⟨71, [(4556524093441, 0), (17, 4556524093441)], .square 3 17⟩,
  ⟨79, [(23068673, 0)], .square 3 23068673⟩,
  ⟨97, [(597688321, 0), (1012924417, 0)], .pair 11 597688321 1012924417⟩,
  ⟨137, [(2212495361, 0)], .square 3 2212495361⟩,
  ⟨139, [(26902265857, 0), (1129, 26902265857), (5, 1129), (113, 1129)], .pair 3 5 113⟩,
  ⟨157, [(104857601, 0), (943718401, 0), (11, 943718401)], .pair 3 104857601 11⟩,
  ⟨173, [(3177185281, 0)], .square 59 3177185281⟩,
  ⟨199, [(23068673, 0)], .square 3 23068673⟩,
  ⟨257, [(715128833, 0)], .square 7 715128833⟩,
  ⟨331, [(639631361, 0), (103599308801, 0)], .pair 3 639631361 103599308801⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem certificates33850_15728640_checked :
    certificates33850_15728640.all (checkCertificate primesForFrontier 15728640) = true := by decide

def remainingAfter33850_15728640 : List ℕ := [83, 229]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage33850_15728640 :
    candidatesAfter33850.all
      (fun q => decide (q ∈ certificates33850_15728640.map Certificate.z ∨ q ∈ remainingAfter33850_15728640)) = true := by decide

theorem mem_remainingAfter33850_15728640 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 1048576 n a z e P) (hz : z ∈ candidatesAfter33850) (h15 : 15 ∣ e) :
    z ∈ remainingAfter33850_15728640 := by
  have he : e % (2 * (15 * 1048576)) = 15 * 1048576 :=
    odd_multiple_residue (k := 1048576) h.exponent h15 (by decide)
  have hb : PowerBalance 15728640 n a z e P := ⟨he, h.equation, h.simple, h.unique⟩
  exact mem_of_refinement primesForFrontier_sound hb hz certificates33850_15728640_checked coverage33850_15728640

private structure DivisorCertificate where
  divisor : ℕ
  certificate : Certificate

private def DivisorCertificate.pair (c : DivisorCertificate) : ℕ × ℕ :=
  (c.certificate.z, c.divisor)

private def checkDivisorCertificate (k : ℕ) (c : DivisorCertificate) : Bool :=
  decide (c.divisor.Coprime k) &&
    checkCertificate primesForFrontier (c.divisor * k) c.certificate

private theorem not_dvd_of_divisor_certificates {k n a z e d : ℕ} {P : Finset ℕ}
    {certificates : List DivisorCertificate}
    (checked : certificates.all (checkDivisorCertificate k) = true)
    (h : PowerBalance k n a z e P)
    (hmem : (z, d) ∈ certificates.map DivisorCertificate.pair) : ¬ d ∣ e := by
  intro hd
  obtain ⟨c, hcert, hpair⟩ := List.mem_map.mp hmem
  have hz : c.certificate.z = z := congrArg Prod.fst hpair
  have hd' : c.divisor = d := congrArg Prod.snd hpair
  subst z
  subst d
  have hc := (List.all_eq_true.mp checked) c hcert
  simp only [checkDivisorCertificate, Bool.and_eq_true, decide_eq_true_eq] at hc
  have he := odd_multiple_residue h.exponent hd hc.1
  have hb : PowerBalance (c.divisor * k) n a c.certificate.z e P :=
    ⟨he, h.equation, h.simple, h.unique⟩
  exact false_of_checked_certificate primesForFrontier_sound hb hc.2

private def divisorCertificatesAtValuation18 : List DivisorCertificate := [
  ⟨45, ⟨229, [(330301441, 0), (251, 330301441)], .square 3 251⟩⟩,
  ⟨75, ⟨229, [(117964801, 0), (17, 117964801)], .square 3 17⟩⟩,
  ⟨105, ⟨229, [(880803841, 0), (233, 880803841)], .square 3 233⟩⟩,
  ⟨165, ⟨229, [(101355151687681, 0), (36899, 101355151687681)], .square 3 36899⟩⟩,
  ⟨195, ⟨229, [(306708481, 0)], .square 181 306708481⟩⟩,
  ⟨285, ⟨229, [(215426793473, 0)], .square 3 215426793473⟩⟩,
  ⟨345, ⟨229, [(120586241, 0), (2871101, 120586241)], .pair 3 120586241 2871101⟩⟩,
  ⟨435, ⟨229, [(228065281, 0), (114032641, 228065281), (19, 114032641), (3000859, 114032641)], .pair 5 19 3000859⟩⟩,
  ⟨465, ⟨229, [(178782209, 0)], .square 3 178782209⟩⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 12000000 in
private theorem divisorCertificatesAtValuation18_checked :
    divisorCertificatesAtValuation18.all (checkDivisorCertificate 262144) = true := by decide

/-- Pairs of repeated prime and exponent divisor ruled out at valuation 18. -/
def forbiddenDivisorsAtValuation18 : List (ℕ × ℕ) :=
  divisorCertificatesAtValuation18.map DivisorCertificate.pair

theorem not_dvd_of_mem_forbiddenDivisorsAtValuation18 {n a z e d : ℕ} {P : Finset ℕ}
    (h : PowerBalance 262144 n a z e P)
    (hmem : (z,d) ∈ forbiddenDivisorsAtValuation18) : ¬ d ∣ e :=
  not_dvd_of_divisor_certificates divisorCertificatesAtValuation18_checked h hmem

private def divisorCertificatesAtValuation19 : List DivisorCertificate := [
  ⟨45, ⟨13, [(141557761, 0), (101, 141557761), (700781, 141557761)], .pair 3 101 700781⟩⟩,
  ⟨75, ⟨13, [(26214401, 0), (137, 26214401)], .pair 3 26214401 137⟩⟩,
  ⟨105, ⟨13, [(330301441, 0), (251, 330301441)], .square 3 251⟩⟩,
  ⟨165, ⟨13, [(69206017, 0), (17927910719489, 0), (19, 69206017)], .pair 5 17927910719489 19⟩⟩,
  ⟨195, ⟨13, [(11341398017, 0), (107, 11341398017)], .square 3 107⟩⟩,
  ⟨255, ⟨13, [(21497905153, 0), (17760799162369, 0)], .pair 11 21497905153 17760799162369⟩⟩,
  ⟨435, ⟨13, [(389231411201, 0)], .square 3 389231411201⟩⟩,
  ⟨465, ⟨13, [(18181858000897, 0), (285533, 18181858000897)], .square 3 285533⟩⟩,
  ⟨75, ⟨257, [(3774952243201, 0)], .square 7 3774952243201⟩⟩,
  ⟨105, ⟨257, [(24625807361, 0)], .square 3 24625807361⟩⟩,
  ⟨165, ⟨257, [(114535956481, 0), (970643699, 114535956481)], .square 3 970643699⟩⟩,
  ⟨195, ⟨257, [(13631489, 0)], .square 3 13631489⟩⟩,
  ⟨285, ⟨257, [(43571478529, 0), (166595657729, 0)], .pair 5 43571478529 166595657729⟩⟩,
  ⟨345, ⟨257, [(4946326978561, 0), (431, 4946326978561)], .square 3 431⟩⟩,
  ⟨435, ⟨257, [(520173115146241, 0), (19, 520173115146241), (13688766188059, 520173115146241)], .pair 5 19 13688766188059⟩⟩,
  ⟨465, ⟨257, [(3510632449, 0)], .square 5 3510632449⟩⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 12000000 in
private theorem divisorCertificatesAtValuation19_checked :
    divisorCertificatesAtValuation19.all (checkDivisorCertificate 524288) = true := by decide

/-- Pairs of repeated prime and exponent divisor ruled out at valuation 19. -/
def forbiddenDivisorsAtValuation19 : List (ℕ × ℕ) :=
  divisorCertificatesAtValuation19.map DivisorCertificate.pair

theorem not_dvd_of_mem_forbiddenDivisorsAtValuation19 {n a z e d : ℕ} {P : Finset ℕ}
    (h : PowerBalance 524288 n a z e P)
    (hmem : (z,d) ∈ forbiddenDivisorsAtValuation19) : ¬ d ∣ e :=
  not_dvd_of_divisor_certificates divisorCertificatesAtValuation19_checked h hmem

private def divisorCertificatesAtValuation20 : List DivisorCertificate := [
  ⟨45, ⟨83, [(132120577, 0), (29, 132120577), (2277941, 132120577)], .pair 3 29 2277941⟩⟩,
  ⟨75, ⟨83, [(607125504001, 0), (41, 607125504001), (49032911, 607125504001)], .pair 3 41 49032911⟩⟩,
  ⟨105, ⟨83, [(1131128291329, 0)], .square 2053 1131128291329⟩⟩,
  ⟨165, ⟨83, [(3414163457, 0), (569027243, 3414163457)], .pair 3 3414163457 569027243⟩⟩,
  ⟨195, ⟨83, [(136314881, 0)], .square 3 136314881⟩⟩,
  ⟨255, ⟨83, [(77007421441, 0), (4697293, 77007421441)], .pair 7 77007421441 4697293⟩⟩,
  ⟨345, ⟨83, [(5788139521, 0), (11, 5788139521), (29, 5788139521)], .pair 3 11 29⟩⟩,
  ⟨435, ⟨83, [(48349839361, 0), (953, 48349839361)], .square 3 953⟩⟩,
  ⟨465, ⟨83, [(140035227649, 0)], .square 5 140035227649⟩⟩,
  ⟨45, ⟨229, [(11135877121, 0), (12183673, 11135877121), (491, 12183673), (653, 12183673)], .pair 3 491 653⟩⟩,
  ⟨75, ⟨229, [(104857601, 0), (943718401, 0), (11, 943718401)], .pair 3 104857601 11⟩⟩,
  ⟨105, ⟨229, [(2451570689, 0), (5, 2451570689)], .pair 3 2451570689 5⟩⟩,
  ⟨165, ⟨229, [(138412033, 0)], .pair 69206017 0 138412033⟩⟩,
  ⟨195, ⟨229, [(136314881, 0)], .square 3 136314881⟩⟩,
  ⟨255, ⟨229, [(6952058881, 0), (3476029441, 6952058881), (19, 3476029441), (43, 3476029441), (5, 19), (11, 43)], .pair 3 5 11⟩⟩,
  ⟨285, ⟨229, [(199229441, 0), (349, 199229441)], .square 5 349⟩⟩,
  ⟨345, ⟨229, [(6511656961, 0), (3255828481, 6511656961), (33149, 3255828481)], .square 5 33149⟩⟩,
  ⟨435, ⟨229, [(54735667201, 0), (12113, 54735667201)], .square 3 12113⟩⟩,
  ⟨465, ⟨229, [(7863816683521, 0), (149, 7863816683521)], .square 5 149⟩⟩
]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 12000000 in
private theorem divisorCertificatesAtValuation20_checked :
    divisorCertificatesAtValuation20.all (checkDivisorCertificate 1048576) = true := by decide

/-- Pairs of repeated prime and exponent divisor ruled out at valuation 20. -/
def forbiddenDivisorsAtValuation20 : List (ℕ × ℕ) :=
  divisorCertificatesAtValuation20.map DivisorCertificate.pair

theorem not_dvd_of_mem_forbiddenDivisorsAtValuation20 {n a z e d : ℕ} {P : Finset ℕ}
    (h : PowerBalance 1048576 n a z e P)
    (hmem : (z,d) ∈ forbiddenDivisorsAtValuation20) : ¬ d ∣ e :=
  not_dvd_of_divisor_certificates divisorCertificatesAtValuation20_checked h hmem

/-- Both survivors at valuation 19 belong to the other branches of reduction 33850.
Its H2 branch excludes 13 and 257. -/
theorem no_valuation19_for_h2_candidates {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 524288 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hz13 : z ≠ 13) (hz257 : z ≠ 257) (h15 : 15 ∣ e) : False := by
  have hmem := mem_remainingAfter33850_7864320 h hz h15
  simp [remainingAfter33850_7864320, hz13, hz257] at hmem

/-- The 2-exponent in H2 forces 5 into the set of simple odd primes.
This is the forced prime also used in pull request 42629. -/
private theorem five_mem_of_mod_four_two {k n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (ha : a % 4 = 2) (h5z : 5 ≠ z) : 5 ∈ P := by
  have hseed : 5 ∣ 2 ^ a + 1 := by
    simpa using (root_factor_dvd (k := 2) (z := 2) ha)
  have hleft : 5 ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hseed _) _
  rw [h.equation] at hleft
  have hpow : 5 ^ 1 ∣ 2 * n := by simpa using hleft
  exact h.simple 5 (by decide) (by decide) h5z
    (by simpa using cancel_two (by decide : Nat.Prime 5) (by decide) hpow)

private theorem prime_root_for_37 : Nat.Prime 1212165617153 := by
  refine prime_of_lucas_data 1212165617153 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 37, 661, 13829]
    (by decide) ?_ (by decide) (by decide)
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) primes_nil

theorem excludes_z37_valuation6 {n a e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a 37 e P) (ha : a % 4 = 2) : False := by
  have hfive := five_mem_of_mod_four_two h ha (by decide)
  have hroot : 1212165617153 ∣ 37 ^ 64 + 1 := by
    simpa [sourceFactor] using
      (modularDvd_iff.mp (show modularDvd 64 37 0 1212165617153 from by decide))
  have hp := mem_of_root h prime_root_for_37 (by decide) (by decide) hroot
  exact two_successors h hfive hp (p := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem factorization_dvd512_with_exclusion_for_z37 {n : ℕ}
    (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 37)
    (hProd : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h32 : 32 ∣ n.factorization 37)
    (exclude : ∀ {P : Finset ℕ},
      PowerBalance 64 n (n.factorization 2) 37 (n.factorization 37) P → False) :
    512 ∣ n.factorization 37 := by
  obtain ⟨P, equation, simple, unique⟩ := sieve_balance_data hn h2 hUnique hProd
  let e := n.factorization 37
  have balance {k : ℕ} (he : e % (2 * k) = k) : PowerBalance k n (n.factorization 2) 37 e P :=
    ⟨he, equation, simple, unique⟩
  rcases (mod_two_mul_cases (Nat.mod_eq_zero_of_dvd h32)).symm with h64 | h64
  · have hmem := mem_remaining_of_balance (balance h64) (by decide) (by decide) (by decide)
    exact ((by decide : 37 ∉ remainingPrimes) hmem).elim
  rcases (mod_two_mul_cases h64).symm with h128 | h128
  · exact (exclude (balance h128)).elim
  rcases (mod_two_mul_cases h128).symm with h256 | h256
  · have hmem := mem_remaining128_of_balance (balance h256) (by decide) (by decide) (by decide)
    exact ((by decide : 37 ∉ remainingPrimes128) hmem).elim
  rcases (mod_two_mul_cases h256).symm with h512 | h512
  · have hmem := mem_remainingAfter33850_256 (balance h512) (by decide)
    exact ((by decide : 37 ∉ remainingAfter33850_256) hmem).elim
  exact Nat.dvd_of_mod_eq_zero h512

/-- Under the H2 residue condition on the 2-exponent, the remaining case z = 37
forces divisibility of its exponent by 512. -/
theorem factorization_dvd512_of_h2_z37 {n : ℕ}
    (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 37)
    (hProd : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h32 : 32 ∣ n.factorization 37) (ha : n.factorization 2 % 4 = 2) :
    512 ∣ n.factorization 37 :=
  factorization_dvd512_with_exclusion_for_z37 hn h2 hUnique hProd h32
    (fun h => excludes_z37_valuation6 h ha)

/-- The product argument for a prime factor congruent to 2 modulo 3
is the one used in reduction 33850. -/
private theorem prod_mod_three_eq_one_of_all (xs : List ℕ)
    (h : ∀ p ∈ xs, p % 3 = 1) : xs.prod % 3 = 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : x % 3 = 1 := h x (by simp)
    have hxs : xs.prod % 3 = 1 := ih (fun p hp => h p (by simp [hp]))
    rw [List.prod_cons, Nat.mul_mod, hx, hxs]

private theorem exists_prime_factor_two_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  by_contra hn
  have hm0 : m ≠ 0 := by
    intro hz
    simp [hz] at hm
  have hall : ∀ q ∈ m.primeFactorsList, q % 3 = 1 := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactorsList hq
    have hd := Nat.dvd_of_mem_primeFactorsList hq
    have hnot2 : q % 3 ≠ 2 := fun h => hn ⟨q, hp, hd, h⟩
    have hnot0 : q % 3 ≠ 0 := by
      intro h
      have hm3 : 3 ∣ m := (Nat.dvd_of_mod_eq_zero h).trans hd
      exact (by omega : ¬ m % 3 = 0) (Nat.mod_eq_zero_of_dvd hm3)
    omega
  have h := prod_mod_three_eq_one_of_all _ hall
  rw [Nat.prod_primeFactorsList hm0] at h
  omega

private theorem pow_add_one_mod_twelve {k z : ℕ}
    (hk : Even k) (hz2 : z % 2 = 1) (hz3 : z % 3 ≠ 0) : (z ^ k + 1) % 12 = 2 := by
  have hrem : z % 12 = 1 ∨ z % 12 = 5 ∨ z % 12 = 7 ∨ z % 12 = 11 := by omega
  have hs : z ^ 2 % 12 = 1 := by
    rw [Nat.pow_mod]
    rcases hrem with h | h | h | h <;> rw [h]
  obtain ⟨u, hu⟩ := hk
  have he : k = 2 * u := by omega
  have hp : z ^ k % 12 = 1 := by
    rw [he, pow_mul, Nat.pow_mod, hs, one_pow]
    decide
  rw [Nat.add_mod, hp]

/-- An odd prime divisor of the even-power root must be 1 modulo 3.
A prime 2 modulo 3 would force either a square at the root or two
simple successors supplying the prime 3. -/
theorem root_factor_mod_three_eq_one {k n a z e p : ℕ} {P : Finset ℕ}
    (h : PowerBalance k n a z e P) (hk : Even k) (hk0 : k ≠ 0)
    (hz : z.Prime) (hz2 : z ≠ 2) (hz3 : z ≠ 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ z ^ k + 1) : p % 3 = 1 := by
  have hzNotThree : z % 3 ≠ 0 := fun h0 =>
    hz3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hz).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
  have hzodd : z % 2 = 1 := Nat.odd_iff.mp (hz.odd_of_ne_two hz2)
  have hroot12 := pow_add_one_mod_twelve hk hzodd hzNotThree
  let u := (z ^ k + 1) / 2
  have hdecomp : z ^ k + 1 = 2 * u := by
    have heq := Nat.mod_add_div (z ^ k + 1) 2
    change z ^ k + 1 = 2 * ((z ^ k + 1) / 2)
    omega
  have hu6 : u % 6 = 1 := by
    rw [hdecomp] at hroot12
    change (2 * u) % (2 * 6) = 2 at hroot12
    rw [Nat.mul_mod_mul_left] at hroot12
    omega
  have hp3ne : p % 3 ≠ 0 := by
    intro hzero
    have hthree := (Nat.dvd_of_mod_eq_zero hzero).trans hd
    have hmod := Nat.mod_eq_zero_of_dvd hthree
    have hcheck := pow_add_one_mod_twelve hk hzodd hzNotThree
    omega
  by_contra hnotOne
  have hp3 : p % 3 = 2 := by omega
  have hpu : p ∣ u := by
    have hpTwo : ¬ p ∣ 2 := fun hd2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
    have hprod : p ∣ 2 * u := by rwa [← hdecomp]
    exact (hp.dvd_mul.mp hprod).resolve_left hpTwo
  obtain ⟨v, hv⟩ := hpu
  have hv3 : v % 3 = 2 := by
    have hu3 : u % 3 = 1 := by omega
    rw [hv, Nat.mul_mod, hp3] at hu3
    omega
  obtain ⟨q, hq, hqv, hq3⟩ := exists_prime_factor_two_mod_three hv3
  have hqu : q ∣ u := by
    rw [hv]
    exact dvd_mul_of_dvd_right hqv _
  have hq2 : q ≠ 2 := by
    intro heq
    have hzero := Nat.mod_eq_zero_of_dvd (heq ▸ hqu : 2 ∣ u)
    omega
  have hqd : q ∣ z ^ k + 1 := by
    rw [hdecomp]
    exact dvd_mul_of_dvd_right hqu _
  have avoid_z (r : ℕ) (hr : r ∣ z ^ k + 1) : r ≠ z := by
    intro hrz
    subst r
    have hone : z ∣ 1 := (Nat.dvd_add_right (dvd_pow_self z hk0)).mp hr
    exact hz.ne_one (Nat.dvd_one.mp hone)
  have hpz := avoid_z p hd
  have hqz := avoid_z q hqd
  by_cases heq : q = p
  · subst q
    have hsquare : p ^ 2 ∣ z ^ k + 1 := by
      rw [hdecomp, hv, pow_two]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl p) hqv) _
    exact root_square h hp hp2 hpz hsquare
  · have hpP := mem_of_root h hp hp2 hpz hd
    have hqP := mem_of_root h hq hq2 hqz hqd
    exact two_successors h hpP hqP (fun he => heq he.symm) (p := 3) (by decide) (by decide) hz3.symm
      (by omega) (by omega)

theorem excludes_z37_valuation6_all_two_exponents {n a e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 64 n a 37 e P) : False := by
  have hd : 1212165617153 ∣ 37 ^ 64 + 1 :=
    modularDvd_iff.mp (by decide : modularDvd 64 37 0 1212165617153)
  have hmod := root_factor_mod_three_eq_one h (by decide) (by decide)
    (by decide) (by decide) (by decide) prime_root_for_37 (by decide) hd
  exact (by decide : 1212165617153 % 3 ≠ 1) hmod

/-- For the repeated prime 37, the product equation forces divisibility of its
exponent by 512 once the exponent is divisible by 32. -/
theorem factorization_dvd512_of_z37 {n : ℕ}
    (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 37)
    (hProd : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h32 : 32 ∣ n.factorization 37) : 512 ∣ n.factorization 37 :=
  factorization_dvd512_with_exclusion_for_z37 hn h2 hUnique hProd h32
    (fun h => excludes_z37_valuation6_all_two_exponents h)

private def modThreeRootFactors : List ℕ := [2, 3, 5, 11, 13, 19, 127, 223, 269, 673, 971, 1009, 1483, 4283, 795763, 3950363, 6171749]

set_option maxRecDepth 8192 in
private theorem modThreeRootFactors_sound : ∀ p ∈ modThreeRootFactors, p.Prime := by
  unfold modThreeRootFactors
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private theorem modThreeRootFactors_coverage {factors : List ℕ}
    (ok : factors.all (fun q => decide (q ∈ modThreeRootFactors)) = true) :
    ∀ q ∈ factors, q.Prime :=
  fun q hq => modThreeRootFactors_sound q (of_decide_eq_true ((List.all_eq_true.mp ok) q hq))

set_option maxRecDepth 8192 in
private theorem prime_mod_three_root_3259445249 : Nat.Prime 3259445249 := by
  refine prime_of_lucas_data 3259445249 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 795763]
    (by decide) (modThreeRootFactors_coverage (by decide)) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_mod_three_root_9336856577 : Nat.Prime 9336856577 := by
  refine prime_of_lucas_data 9336856577 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 223, 269]
    (by decide) (modThreeRootFactors_coverage (by decide)) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_mod_three_root_11796422657 : Nat.Prime 11796422657 := by
  refine prime_of_lucas_data 11796422657 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 971, 1483]
    (by decide) (modThreeRootFactors_coverage (by decide)) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_mod_three_root_24507805697 : Nat.Prime 24507805697 := by
  refine prime_of_lucas_data 24507805697 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 127, 4283]
    (by decide) (modThreeRootFactors_coverage (by decide)) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_mod_three_root_117514888193 : Nat.Prime 117514888193 := by
  refine prime_of_lucas_data 117514888193 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 673, 1009]
    (by decide) (modThreeRootFactors_coverage (by decide)) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_mod_three_root_323613736961 : Nat.Prime 323613736961 := by
  refine prime_of_lucas_data 323613736961 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 3950363]
    (by decide) (modThreeRootFactors_coverage (by decide)) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_mod_three_root_473990323201 : Nat.Prime 473990323201 := by
  refine prime_of_lucas_data 473990323201 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 6171749]
    (by decide) (modThreeRootFactors_coverage (by decide)) (by decide) (by decide)

private def modThreeRootPrimes : List ℕ := [3259445249, 9336856577, 11796422657, 24507805697, 117514888193, 323613736961, 473990323201]

private theorem modThreeRootPrimes_sound : ∀ p ∈ modThreeRootPrimes, p.Prime := by
  unfold modThreeRootPrimes
  exact
    prime_cons prime_mod_three_root_3259445249 <|
    prime_cons prime_mod_three_root_9336856577 <|
    prime_cons prime_mod_three_root_11796422657 <|
    prime_cons prime_mod_three_root_24507805697 <|
    prime_cons prime_mod_three_root_117514888193 <|
    prime_cons prime_mod_three_root_323613736961 <|
    prime_cons prime_mod_three_root_473990323201 <|
    primes_nil

private def checkRootModThree (bank : List ℕ) (k : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (w.2 ∈ bank ∧ w.2 ≠ 2 ∧ w.2 % 3 = 2 ∧ modularDvd k w.1 0 w.2)

private theorem mem_of_root_mod_three_table {n a z e k : ℕ} {P : Finset ℕ}
    {bank before remaining : List ℕ} {witnesses : List (ℕ × ℕ)}
    (sound : ∀ p ∈ bank, p.Prime)
    (h : PowerBalance k n a z e P) (hk : Even k) (hk0 : k ≠ 0)
    (hp : z.Prime) (hlo : 7 ≤ z) (hz : z ∈ before)
    (checked : witnesses.all (checkRootModThree bank k) = true)
    (covered : before.all
      (fun q => decide (q ∈ witnesses.map Prod.fst ∨ q ∈ remaining)) = true) : z ∈ remaining := by
  have hcover := of_decide_eq_true ((List.all_eq_true.mp covered) z hz)
  rcases hcover with hbad | hremain
  · obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hbad
    have hvalid := (List.all_eq_true.mp checked) w hw
    simp only [checkRootModThree, decide_eq_true_eq] at hvalid
    have hd : w.2 ∣ z ^ k + 1 := by
      have hd' : w.2 ∣ w.1 ^ k + 1 := modularDvd_iff.mp hvalid.2.2.2
      exact hwz ▸ hd'
    have hmod := root_factor_mod_three_eq_one h hk hk0 hp (by omega) (by omega)
      (sound w.2 hvalid.1) hvalid.2.1 hd
    have hneq : (1 : ℕ) = 2 := hmod.symm.trans hvalid.2.2.1
    exact ((by decide : (1 : ℕ) ≠ 2) hneq).elim
  · exact hremain

private def rootModThreeWitnesses512 : List (ℕ × ℕ) := [(79, 3259445249), (97, 9336856577), (139, 117514888193), (157, 24507805697)]

set_option maxRecDepth 8192 in
private theorem rootModThreeWitnesses512_checked : rootModThreeWitnesses512.all (checkRootModThree modThreeRootPrimes 512) = true := by decide

def remainingAfter33850_512_modThree : List ℕ := [11, 13, 17, 19, 23, 37, 137, 229]

private theorem coverage_mod_three_512 :
    remainingAfter33850_512.all
      (fun q => decide (q ∈ rootModThreeWitnesses512.map Prod.fst ∨ q ∈ remainingAfter33850_512_modThree)) = true := by decide

theorem mem_remainingAfter33850_512_modThree {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 512 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_512_modThree :=
  mem_of_root_mod_three_table modThreeRootPrimes_sound h (by decide) (by decide) hp hlo
    (mem_remainingAfter33850_512 h hz) rootModThreeWitnesses512_checked coverage_mod_three_512

private def rootModThreeWitnesses4096 : List (ℕ × ℕ) := [(83, 11796422657), (173, 323613736961)]

set_option maxRecDepth 8192 in
private theorem rootModThreeWitnesses4096_checked : rootModThreeWitnesses4096.all (checkRootModThree modThreeRootPrimes 4096) = true := by decide

def remainingAfter33850_4096_modThree : List ℕ := [11, 19, 37, 53, 61, 79, 97, 137, 139]

private theorem coverage_mod_three_4096 :
    remainingAfter33850_4096.all
      (fun q => decide (q ∈ rootModThreeWitnesses4096.map Prod.fst ∨ q ∈ remainingAfter33850_4096_modThree)) = true := by decide

theorem mem_remainingAfter33850_4096_modThree {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 4096 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_4096_modThree :=
  mem_of_root_mod_three_table modThreeRootPrimes_sound h (by decide) (by decide) hp hlo
    (mem_remainingAfter33850_4096 h hz) rootModThreeWitnesses4096_checked coverage_mod_three_4096

theorem excludes_z71_valuation8_in_h2 {n a e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 256 n a 71 e P) (ha : a % 4 = 2) : False := by
  have hfive := five_mem_of_mod_four_two h ha (by decide)
  have hroot : 473990323201 ∣ 71 ^ 256 + 1 :=
    modularDvd_iff.mp (by decide : modularDvd 256 71 0 473990323201)
  have hp := mem_of_root h prime_mod_three_root_473990323201 (by decide) (by decide) hroot
  have heleven := mem_of_successor h hp (p := 11) (by decide) (by decide) (by decide) (by decide)
  exact two_successors h hfive heleven (p := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! Refinements for valuations 13 through 20 using factors of the even
powers plus one. The hypotheses impose the valuation through PowerBalance. -/

private def pureHighLucasSmallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 67, 83, 97, 127, 139, 151, 157, 163, 173, 199, 281, 293, 439, 569, 587, 659, 863, 1013, 1033, 1087, 1223, 2789, 3023, 8009, 9341, 23003, 56489, 84407, 166723, 701969, 840269]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 7500000 in
private theorem pureHighLucasSmallPrimes_sound : ∀ p ∈ pureHighLucasSmallPrimes, p.Prime := by
  unfold pureHighLucasSmallPrimes
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    primes_nil

private theorem pure_high_lucas_factor_members {factors : List ℕ}
    (h : factors.all (fun q => decide (q ∈ pureHighLucasSmallPrimes)) = true) :
    ∀ q ∈ factors, q.Prime :=
  fun q hq => pureHighLucasSmallPrimes_sound q (of_decide_eq_true ((List.all_eq_true.mp h) q hq))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1012133 : Nat.Prime 1012133 := by
  refine prime_of_lucas_data 1012133 2 [2, 2, 11, 23003]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1032193 : Nat.Prime 1032193 := by
  refine prime_of_lucas_data 1032193 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1179649 : Nat.Prime 1179649 := by
  refine prime_of_lucas_data 1179649 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1376257 : Nat.Prime 1376257 := by
  refine prime_of_lucas_data 1376257 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1678979 : Nat.Prime 1678979 := by
  refine prime_of_lucas_data 1678979 2 [2, 7, 43, 2789]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_2572289 : Nat.Prime 2572289 := by
  refine prime_of_lucas_data 2572289 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 157]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_2654209 : Nat.Prime 2654209 := by
  refine prime_of_lucas_data 2654209 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_2752513 : Nat.Prime 2752513 := by
  refine prime_of_lucas_data 2752513 20 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_2843429 : Nat.Prime 2843429 := by
  refine prime_of_lucas_data 2843429 2 [2, 2, 7, 173, 587]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_5126221 : Nat.Prime 5126221 := by
  refine prime_of_lucas_data 5126221 6 [2, 2, 3, 3, 3, 5, 11, 863]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_5767169 : Nat.Prime 5767169 := by
  refine prime_of_lucas_data 5767169 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_7340033 : Nat.Prime 7340033 := by
  refine prime_of_lucas_data 7340033 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_11272193 : Nat.Prime 11272193 := by
  refine prime_of_lucas_data 11272193 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 43]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_13631489 : Nat.Prime 13631489 := by
  refine prime_of_lucas_data 13631489 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_22806529 : Nat.Prime 22806529 := by
  refine prime_of_lucas_data 22806529 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 29]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_23068673 : Nat.Prime 23068673 := by
  refine prime_of_lucas_data 23068673 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_26214401 : Nat.Prime 26214401 := by
  refine prime_of_lucas_data 26214401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_28559899 : Nat.Prime 28559899 := by
  refine prime_of_lucas_data 28559899 2 [2, 3, 3, 3, 17, 53, 587]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_52166657 : Nat.Prime 52166657 := by
  refine prime_of_lucas_data 52166657 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 199]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_70254593 : Nat.Prime 70254593 := by
  refine prime_of_lucas_data 70254593 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 67]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_81788929 : Nat.Prime 81788929 := by
  refine prime_of_lucas_data 81788929 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_96010241 : Nat.Prime 96010241 := by
  refine prime_of_lucas_data 96010241 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 293]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_101711873 : Nat.Prime 101711873 := by
  refine prime_of_lucas_data 101711873 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 97]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_115081217 : Nat.Prime 115081217 := by
  refine prime_of_lucas_data 115081217 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 439]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_124665857 : Nat.Prime 124665857 := by
  refine prime_of_lucas_data 124665857 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 1087]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_147849217 : Nat.Prime 147849217 := by
  refine prime_of_lucas_data 147849217 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 47]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_155189249 : Nat.Prime 155189249 := by
  refine prime_of_lucas_data 155189249 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_163577857 : Nat.Prime 163577857 := by
  refine prime_of_lucas_data 163577857 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_254279681 : Nat.Prime 254279681 := by
  refine prime_of_lucas_data 254279681 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 97]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_330301441 : Nat.Prime 330301441 := by
  refine prime_of_lucas_data 330301441 22 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_391643137 : Nat.Prime 391643137 := by
  refine prime_of_lucas_data 391643137 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 83]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_399507457 : Nat.Prime 399507457 := by
  refine prime_of_lucas_data 399507457 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 127]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_409993217 : Nat.Prime 409993217 := by
  refine prime_of_lucas_data 409993217 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 23]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_497221633 : Nat.Prime 497221633 := by
  refine prime_of_lucas_data 497221633 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 281]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_715128833 : Nat.Prime 715128833 := by
  refine prime_of_lucas_data 715128833 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 31]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_779185591 : Nat.Prime 779185591 := by
  refine prime_of_lucas_data 779185591 3 [2, 3, 5, 37, 701969]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_880803841 : Nat.Prime 880803841 := by
  refine prime_of_lucas_data 880803841 26 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_949616641 : Nat.Prime 949616641 := by
  refine prime_of_lucas_data 949616641 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 23]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_957349889 : Nat.Prime 957349889 := by
  refine prime_of_lucas_data 957349889 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 83]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_983826433 : Nat.Prime 983826433 := by
  refine prime_of_lucas_data 983826433 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 139]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1363673089 : Nat.Prime 1363673089 := by
  refine prime_of_lucas_data 1363673089 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 17]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1835008001 : Nat.Prime 1835008001 := by
  refine prime_of_lucas_data 1835008001 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 7]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_1901592577 : Nat.Prime 1901592577 := by
  refine prime_of_lucas_data 1901592577 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 31]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_3195928577 : Nat.Prime 3195928577 := by
  refine prime_of_lucas_data 3195928577 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37, 659]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_6452150273 : Nat.Prime 6452150273 := by
  refine prime_of_lucas_data 6452150273 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 151, 163]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_7346061313 : Nat.Prime 7346061313 := by
  refine prime_of_lucas_data 7346061313 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 9341]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_10926358529 : Nat.Prime 10926358529 := by
  refine prime_of_lucas_data 10926358529 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 166723]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_12185763841 : Nat.Prime 12185763841 := by
  refine prime_of_lucas_data 12185763841 35 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 1033]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_14264303617 : Nat.Prime 14264303617 := by
  refine prime_of_lucas_data 14264303617 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3023]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_17787322369 : Nat.Prime 17787322369 := by
  refine prime_of_lucas_data 17787322369 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 53, 569]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_24371527681 : Nat.Prime 24371527681 := by
  refine prime_of_lucas_data 24371527681 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 1033]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_28394127361 : Nat.Prime 28394127361 := by
  refine prime_of_lucas_data 28394127361 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 29, 83]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_29616504833 : Nat.Prime 29616504833 := by
  refine prime_of_lucas_data 29616504833 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 56489]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_29918035969 : Nat.Prime 29918035969 := by
  refine prime_of_lucas_data 29918035969 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 19, 8009]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_77443760129 : Nat.Prime 77443760129 := by
  refine prime_of_lucas_data 77443760129 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 84407]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_110135738369 : Nat.Prime 110135738369 := by
  refine prime_of_lucas_data 110135738369 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 840269]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_550167838721 : Nat.Prime 550167838721 := by
  refine prime_of_lucas_data 550167838721 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 1678979]
    (by decide) ?_ (by decide) (by decide)
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons prime_pure_high_1678979 <|
    primes_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_815611772929 : Nat.Prime 815611772929 := by
  refine prime_of_lucas_data 815611772929 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 53, 1223]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem prime_pure_high_929431552001 : Nat.Prime 929431552001 := by
  refine prime_of_lucas_data 929431552001 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 7, 1013]
    (by decide) (pure_high_lucas_factor_members (by decide)) (by decide) (by decide)

private def pureHighPrimeBank : List ℕ := [
  3, 5, 7, 11, 13, 17, 23, 29, 37, 47,
  67, 89, 131, 173, 191, 233, 293, 761, 1181, 1231,
  1301, 3169, 35747, 65537, 147457, 163841, 175069, 278807, 557057, 786433,
  1012133, 1032193, 1179649, 1376257, 2572289, 2654209, 2752513, 2843429, 5126221, 5767169,
  7340033, 11272193, 13631489, 22806529, 23068673, 26214401, 28559899, 52166657, 70254593, 81788929,
  96010241, 101711873, 115081217, 124665857, 147849217, 155189249, 163577857, 254279681, 330301441, 391643137,
  399507457, 409993217, 497221633, 715128833, 779185591, 880803841, 949616641, 957349889, 983826433, 1085276161,
  1209139201, 1363673089, 1835008001, 1901592577, 2212495361, 3195928577, 4340580353, 5023203329, 6233484727, 6452150273,
  7346061313, 8604614657, 10926358529, 12185763841, 14264303617, 17787322369, 21342453761, 24371527681, 28394127361, 29616504833,
  29918035969, 30668259329, 37385666561, 77443760129, 78137786369, 87268786177, 110135738369, 149300051969, 243398606849, 550167838721,
  796870574081, 815611772929, 929431552001
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7500000 in
private theorem pureHighPrimeBank_sound : ∀ p ∈ pureHighPrimeBank, p.Prime := by
  unfold pureHighPrimeBank
  exact
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons (by norm_num) <|
    prime_cons prime_pure_high_1012133 <|
    prime_cons prime_pure_high_1032193 <|
    prime_cons prime_pure_high_1179649 <|
    prime_cons prime_pure_high_1376257 <|
    prime_cons prime_pure_high_2572289 <|
    prime_cons prime_pure_high_2654209 <|
    prime_cons prime_pure_high_2752513 <|
    prime_cons prime_pure_high_2843429 <|
    prime_cons prime_pure_high_5126221 <|
    prime_cons prime_pure_high_5767169 <|
    prime_cons prime_pure_high_7340033 <|
    prime_cons prime_pure_high_11272193 <|
    prime_cons prime_pure_high_13631489 <|
    prime_cons prime_pure_high_22806529 <|
    prime_cons prime_pure_high_23068673 <|
    prime_cons prime_pure_high_26214401 <|
    prime_cons prime_pure_high_28559899 <|
    prime_cons prime_pure_high_52166657 <|
    prime_cons prime_pure_high_70254593 <|
    prime_cons prime_pure_high_81788929 <|
    prime_cons prime_pure_high_96010241 <|
    prime_cons prime_pure_high_101711873 <|
    prime_cons prime_pure_high_115081217 <|
    prime_cons prime_pure_high_124665857 <|
    prime_cons prime_pure_high_147849217 <|
    prime_cons prime_pure_high_155189249 <|
    prime_cons prime_pure_high_163577857 <|
    prime_cons prime_pure_high_254279681 <|
    prime_cons prime_pure_high_330301441 <|
    prime_cons prime_pure_high_391643137 <|
    prime_cons prime_pure_high_399507457 <|
    prime_cons prime_pure_high_409993217 <|
    prime_cons prime_pure_high_497221633 <|
    prime_cons prime_pure_high_715128833 <|
    prime_cons prime_pure_high_779185591 <|
    prime_cons prime_pure_high_880803841 <|
    prime_cons prime_pure_high_949616641 <|
    prime_cons prime_pure_high_957349889 <|
    prime_cons prime_pure_high_983826433 <|
    prime_cons prime_frontier_1085276161 <|
    prime_cons prime_by_lucas_1209139201 <|
    prime_cons prime_pure_high_1363673089 <|
    prime_cons prime_pure_high_1835008001 <|
    prime_cons prime_pure_high_1901592577 <|
    prime_cons prime_frontier_2212495361 <|
    prime_cons prime_pure_high_3195928577 <|
    prime_cons prime_by_lucas_4340580353 <|
    prime_cons prime_by_lucas_5023203329 <|
    prime_cons prime_frontier_6233484727 <|
    prime_cons prime_pure_high_6452150273 <|
    prime_cons prime_pure_high_7346061313 <|
    prime_cons prime_frontier_8604614657 <|
    prime_cons prime_pure_high_10926358529 <|
    prime_cons prime_pure_high_12185763841 <|
    prime_cons prime_pure_high_14264303617 <|
    prime_cons prime_pure_high_17787322369 <|
    prime_cons prime_by_lucas_21342453761 <|
    prime_cons prime_pure_high_24371527681 <|
    prime_cons prime_pure_high_28394127361 <|
    prime_cons prime_pure_high_29616504833 <|
    prime_cons prime_pure_high_29918035969 <|
    prime_cons prime_by_lucas_30668259329 <|
    prime_cons prime_by_lucas_37385666561 <|
    prime_cons prime_pure_high_77443760129 <|
    prime_cons prime_frontier_78137786369 <|
    prime_cons prime_frontier_87268786177 <|
    prime_cons prime_pure_high_110135738369 <|
    prime_cons prime_by_lucas_149300051969 <|
    prime_cons prime_by_lucas_243398606849 <|
    prime_cons prime_pure_high_550167838721 <|
    prime_cons prime_frontier_796870574081 <|
    prime_cons prime_pure_high_815611772929 <|
    prime_cons prime_pure_high_929431552001 <|
    primes_nil

private def pureHighCerts8192 : List Certificate := [
  ⟨13, [(2654209, 0), (17, 2654209)], .square 3 17⟩,
  ⟨53, [(497221633, 0), (13, 497221633)], .pair 7 497221633 13⟩,
  ⟨97, [(147457, 0), (17, 147457)], .square 3 17⟩,
  ⟨157, [(147457, 0), (17, 147457)], .square 3 17⟩,
  ⟨229, [(1032193, 0), (23, 1032193), (1181, 1032193)], .pair 3 23 1181⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts8192_checked :
    pureHighCerts8192.all (checkCertificate pureHighPrimeBank 8192) = true := by decide

private def pureHighIntermediate8192 : List ℕ := [11, 17, 19, 23, 37, 41, 61, 71, 79, 83, 137, 139, 173, 199, 257, 331]

private theorem pureHighCoverageSimple8192 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts8192.map Certificate.z ∨ q ∈ pureHighIntermediate8192)) = true := by decide

private def pureHighModThree8192 : List (ℕ × ℕ) := [(17, 65537), (41, 30668259329), (71, 65537), (79, 65537), (137, 2572289), (257, 124665857)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree8192_checked :
    pureHighModThree8192.all (checkRootModThree pureHighPrimeBank 8192) = true := by decide

def remainingAfter33850_8192 : List ℕ := [11, 19, 23, 37, 61, 83, 139, 173, 199, 331]

private theorem pureHighCoverageModThree8192 :
    pureHighIntermediate8192.all (fun q =>
      decide (q ∈ pureHighModThree8192.map Prod.fst ∨ q ∈ remainingAfter33850_8192)) = true := by decide

theorem mem_remainingAfter33850_8192 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 8192 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_8192 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts8192_checked pureHighCoverageSimple8192)
    pureHighModThree8192_checked pureHighCoverageModThree8192

private def pureHighCerts16384 : List Certificate := [
  ⟨17, [(17787322369, 0), (29918035969, 0)], .pair 5 17787322369 29918035969⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts16384_checked :
    pureHighCerts16384.all (checkCertificate pureHighPrimeBank 16384) = true := by decide

private def pureHighIntermediate16384 : List ℕ := [11, 13, 19, 23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 257, 331]

private theorem pureHighCoverageSimple16384 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts16384.map Certificate.z ∨ q ∈ pureHighIntermediate16384)) = true := by decide

private def pureHighModThree16384 : List (ℕ × ℕ) := [(11, 163841), (13, 163841), (19, 65537), (37, 65537), (41, 110135738369), (53, 65537), (79, 163841), (83, 163841), (97, 65537), (139, 101711873), (157, 96010241), (173, 557057), (199, 65537), (229, 65537), (257, 163841), (331, 557057)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree16384_checked :
    pureHighModThree16384.all (checkRootModThree pureHighPrimeBank 16384) = true := by decide

def remainingAfter33850_16384 : List ℕ := [23, 61, 71, 137]

private theorem pureHighCoverageModThree16384 :
    pureHighIntermediate16384.all (fun q =>
      decide (q ∈ pureHighModThree16384.map Prod.fst ∨ q ∈ remainingAfter33850_16384)) = true := by decide

theorem mem_remainingAfter33850_16384 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 16384 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_16384 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts16384_checked pureHighCoverageSimple16384)
    pureHighModThree16384_checked pureHighCoverageModThree16384

private def pureHighCerts32768 : List Certificate := [
  ⟨19, [(1209139201, 0), (47, 1209139201), (761, 1209139201)], .pair 3 47 761⟩,
  ⟨53, [(2752513, 0), (1376257, 2752513), (13, 1376257), (1231, 1376257)], .pair 7 13 1231⟩,
  ⟨157, [(1179649, 0)], .square 5 1179649⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts32768_checked :
    pureHighCerts32768.all (checkCertificate pureHighPrimeBank 32768) = true := by decide

private def pureHighIntermediate32768 : List ℕ := [11, 13, 17, 23, 37, 41, 61, 71, 79, 83, 97, 137, 139, 173, 199, 229, 257, 331]

private theorem pureHighCoverageSimple32768 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts32768.map Certificate.z ∨ q ∈ pureHighIntermediate32768)) = true := by decide

private def pureHighModThree32768 : List (ℕ × ℕ) := [(11, 65537), (13, 10926358529), (23, 65537), (41, 65537), (61, 65537), (71, 550167838721), (83, 65537), (137, 65537), (139, 65537), (173, 65537), (257, 11272193), (331, 65537)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree32768_checked :
    pureHighModThree32768.all (checkRootModThree pureHighPrimeBank 32768) = true := by decide

def remainingAfter33850_32768 : List ℕ := [17, 37, 79, 97, 199, 229]

private theorem pureHighCoverageModThree32768 :
    pureHighIntermediate32768.all (fun q =>
      decide (q ∈ pureHighModThree32768.map Prod.fst ∨ q ∈ remainingAfter33850_32768)) = true := by decide

theorem mem_remainingAfter33850_32768 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 32768 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_32768 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts32768_checked pureHighCoverageSimple32768)
    pureHighModThree32768_checked pureHighCoverageModThree32768

private def pureHighCerts65536 : List Certificate := [
  ⟨37, [(24371527681, 0), (12185763841, 24371527681)], .square 7 12185763841⟩,
  ⟨53, [(983826433, 0), (173, 983826433), (2843429, 983826433)], .pair 3 173 2843429⟩,
  ⟨83, [(2752513, 0), (1376257, 2752513), (13, 1376257), (1231, 1376257)], .pair 7 13 1231⟩,
  ⟨137, [(949616641, 0), (131, 949616641), (278807, 949616641)], .pair 3 131 278807⟩,
  ⟨139, [(28394127361, 0), (17, 28394127361)], .square 3 17⟩,
  ⟨257, [(786433, 0), (35747, 786433)], .square 3 35747⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts65536_checked :
    pureHighCerts65536.all (checkCertificate pureHighPrimeBank 65536) = true := by decide

private def pureHighIntermediate65536 : List ℕ := [11, 13, 17, 19, 23, 41, 61, 71, 79, 97, 157, 173, 199, 229, 331]

private theorem pureHighCoverageSimple65536 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts65536.map Certificate.z ∨ q ∈ pureHighIntermediate65536)) = true := by decide

private def pureHighModThree65536 : List (ℕ × ℕ) := [(11, 149300051969), (13, 13631489), (19, 29616504833), (23, 77443760129), (61, 5023203329), (157, 26214401), (199, 3195928577), (331, 243398606849)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree65536_checked :
    pureHighModThree65536.all (checkRootModThree pureHighPrimeBank 65536) = true := by decide

def remainingAfter33850_65536 : List ℕ := [17, 41, 71, 79, 97, 173, 229]

private theorem pureHighCoverageModThree65536 :
    pureHighIntermediate65536.all (fun q =>
      decide (q ∈ pureHighModThree65536.map Prod.fst ∨ q ∈ remainingAfter33850_65536)) = true := by decide

theorem mem_remainingAfter33850_65536 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 65536 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_65536 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts65536_checked pureHighCoverageSimple65536)
    pureHighModThree65536_checked pureHighCoverageModThree65536

private def pureHighCerts131072 : List Certificate := [
  ⟨17, [(330301441, 0), (1901592577, 0)], .pair 37 330301441 1901592577⟩,
  ⟨23, [(22806529, 0), (5, 22806529), (1301, 22806529)], .pair 3 5 1301⟩,
  ⟨37, [(7346061313, 0), (191, 7346061313), (1012133, 7346061313)], .pair 3 191 1012133⟩,
  ⟨53, [(786433, 0), (147849217, 0)], .pair 11 786433 147849217⟩,
  ⟨229, [(391643137, 0)], .square 293 391643137⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts131072_checked :
    pureHighCerts131072.all (checkCertificate pureHighPrimeBank 131072) = true := by decide

private def pureHighIntermediate131072 : List ℕ := [11, 13, 19, 41, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 257, 331]

private theorem pureHighCoverageSimple131072 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts131072.map Certificate.z ∨ q ∈ pureHighIntermediate131072)) = true := by decide

private def pureHighModThree131072 : List (ℕ × ℕ) := [(19, 52166657), (41, 21342453761), (61, 254279681), (79, 7340033), (97, 37385666561), (137, 6452150273), (157, 115081217), (257, 409993217)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree131072_checked :
    pureHighModThree131072.all (checkRootModThree pureHighPrimeBank 131072) = true := by decide

def remainingAfter33850_131072 : List ℕ := [11, 13, 71, 83, 139, 173, 199, 331]

private theorem pureHighCoverageModThree131072 :
    pureHighIntermediate131072.all (fun q =>
      decide (q ∈ pureHighModThree131072.map Prod.fst ∨ q ∈ remainingAfter33850_131072)) = true := by decide

theorem mem_remainingAfter33850_131072 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 131072 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_131072 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts131072_checked pureHighCoverageSimple131072)
    pureHighModThree131072_checked pureHighCoverageModThree131072

private def pureHighCerts262144 : List Certificate := [
  ⟨71, [(14264303617, 0), (67, 14264303617), (17, 67)], .square 3 17⟩,
  ⟨137, [(1363673089, 0)], .square 29 1363673089⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts262144_checked :
    pureHighCerts262144.all (checkCertificate pureHighPrimeBank 262144) = true := by decide

private def pureHighIntermediate262144 : List ℕ := [11, 13, 17, 19, 23, 37, 41, 53, 61, 79, 83, 97, 139, 157, 173, 199, 229, 257, 331]

private theorem pureHighCoverageSimple262144 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts262144.map Certificate.z ∨ q ∈ pureHighIntermediate262144)) = true := by decide

private def pureHighModThree262144 : List (ℕ × ℕ) := [(23, 4340580353), (41, 7340033), (139, 5767169), (199, 101711873), (257, 26214401), (331, 1835008001)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree262144_checked :
    pureHighModThree262144.all (checkRootModThree pureHighPrimeBank 262144) = true := by decide

def remainingAfter33850_262144 : List ℕ := [11, 13, 17, 19, 37, 53, 61, 79, 83, 97, 157, 173, 229]

private theorem pureHighCoverageModThree262144 :
    pureHighIntermediate262144.all (fun q =>
      decide (q ∈ pureHighModThree262144.map Prod.fst ∨ q ∈ remainingAfter33850_262144)) = true := by decide

theorem mem_remainingAfter33850_262144 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 262144 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_262144 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts262144_checked pureHighCoverageSimple262144)
    pureHighModThree262144_checked pureHighCoverageModThree262144

private def pureHighCerts524288 : List Certificate := [
  ⟨41, [(1085276161, 0), (28559899, 1085276161)], .square 5 28559899⟩,
  ⟨97, [(163577857, 0), (81788929, 163577857), (5, 81788929), (47, 81788929)], .pair 3 5 47⟩,
  ⟨139, [(87268786177, 0), (6233484727, 87268786177), (779185591, 6233484727), (5126221, 779185591), (89, 5126221)], .square 3 89⟩,
  ⟨173, [(399507457, 0), (175069, 399507457)], .pair 7 399507457 175069⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts524288_checked :
    pureHighCerts524288.all (checkCertificate pureHighPrimeBank 524288) = true := by decide

private def pureHighIntermediate524288 : List ℕ := [11, 13, 17, 19, 23, 37, 53, 61, 71, 79, 83, 137, 157, 199, 229, 257, 331]

private theorem pureHighCoverageSimple524288 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts524288.map Certificate.z ∨ q ∈ pureHighIntermediate524288)) = true := by decide

private def pureHighModThree524288 : List (ℕ × ℕ) := [(11, 70254593), (17, 796870574081), (23, 957349889), (37, 13631489), (53, 78137786369), (71, 7340033), (137, 929431552001), (199, 155189249)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree524288_checked :
    pureHighModThree524288.all (checkRootModThree pureHighPrimeBank 524288) = true := by decide

def remainingAfter33850_524288 : List ℕ := [13, 19, 61, 79, 83, 157, 229, 257, 331]

private theorem pureHighCoverageModThree524288 :
    pureHighIntermediate524288.all (fun q =>
      decide (q ∈ pureHighModThree524288.map Prod.fst ∨ q ∈ remainingAfter33850_524288)) = true := by decide

theorem mem_remainingAfter33850_524288 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 524288 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_524288 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts524288_checked pureHighCoverageSimple524288)
    pureHighModThree524288_checked pureHighCoverageModThree524288

private def pureHighCerts1048576 : List Certificate := [
  ⟨23, [(880803841, 0), (233, 880803841)], .square 3 233⟩,
  ⟨53, [(815611772929, 0), (3169, 815611772929)], .pair 5 815611772929 3169⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighCerts1048576_checked :
    pureHighCerts1048576.all (checkCertificate pureHighPrimeBank 1048576) = true := by decide

private def pureHighIntermediate1048576 : List ℕ := [11, 13, 17, 19, 37, 41, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 257, 331]

private theorem pureHighCoverageSimple1048576 :
    candidatesAfter33850.all (fun q =>
      decide (q ∈ pureHighCerts1048576.map Certificate.z ∨ q ∈ pureHighIntermediate1048576)) = true := by decide

private def pureHighModThree1048576 : List (ℕ × ℕ) := [(13, 8604614657), (79, 23068673), (137, 2212495361), (199, 23068673), (257, 715128833)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pureHighModThree1048576_checked :
    pureHighModThree1048576.all (checkRootModThree pureHighPrimeBank 1048576) = true := by decide

def remainingAfter33850_1048576 : List ℕ := [11, 17, 19, 37, 41, 61, 71, 83, 97, 139, 157, 173, 229, 331]

private theorem pureHighCoverageModThree1048576 :
    pureHighIntermediate1048576.all (fun q =>
      decide (q ∈ pureHighModThree1048576.map Prod.fst ∨ q ∈ remainingAfter33850_1048576)) = true := by decide

theorem mem_remainingAfter33850_1048576 {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 1048576 n a z e P) (hz : z ∈ candidatesAfter33850)
    (hp : z.Prime) (hlo : 7 ≤ z) : z ∈ remainingAfter33850_1048576 :=
  mem_of_root_mod_three_table pureHighPrimeBank_sound h (by decide) (by decide) hp hlo
    (mem_of_refinement pureHighPrimeBank_sound h hz pureHighCerts1048576_checked pureHighCoverageSimple1048576)
    pureHighModThree1048576_checked pureHighCoverageModThree1048576

theorem excludes_z71_valuation8 {n a e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 256 n a 71 e P) : False := by
  have hroot : 473990323201 ∣ 71 ^ 256 + 1 :=
    modularDvd_iff.mp (by decide : modularDvd 256 71 0 473990323201)
  have hp := mem_of_root h prime_mod_three_root_473990323201 (by decide) (by decide) hroot
  have h11 := mem_of_successor h hp (p := 11) (by decide) (by decide) (by decide) (by decide)
  have h131 := mem_of_successor h hp (p := 131) (by decide) (by decide) (by decide) (by decide)
  exact two_successors h h11 h131 (p := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def remainingAfter33850_256_refined : List ℕ := [13, 17, 23, 173, 199, 331]

private theorem coverage_z71_valuation8 :
    remainingAfter33850_256.all
      (fun z => decide (z = 71 ∨ z ∈ remainingAfter33850_256_refined)) = true := by decide

theorem mem_remainingAfter33850_256_refined {n a z e : ℕ} {P : Finset ℕ}
    (h : PowerBalance 256 n a z e P) (hz : z ∈ candidatesAfter33850) :
    z ∈ remainingAfter33850_256_refined := by
  have hm := mem_remainingAfter33850_256 h hz
  rcases of_decide_eq_true ((List.all_eq_true.mp coverage_z71_valuation8) z hm) with h71 | hremain
  · subst z
    exact (excludes_z71_valuation8 h).elim
  · exact hremain

end Erdos1052Exponent32
