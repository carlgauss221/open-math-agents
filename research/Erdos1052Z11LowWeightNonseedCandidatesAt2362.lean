import Erdos1052Z11SingleNonseedCandidatesAt2362Base
import Erdos1052Z11OddPartBoundsAt2362
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11LowWeightNonseedCandidatesAt2362

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11ElevenTerminalOddPart (complement_eq_of_large_supplier)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 7000

/-- The residue bound falls below the general exterior floor after weight 4050. -/
theorem odd_part_limit_at_2362_below_4054 {w : ℕ}
    (hLo : 4050 ≤ w) (hHi : w ≤ 4053) :
    0 < elevenSeed2362 % 2 ^ w ∧ oddPartLimit2362 w ≤ 50722769906982450951 ∧
      (4051 ≤ w → oddPartLimit2362 w < 25364273089539473407) := by
  have hChecked : ((List.range' 4050 4).all fun a =>
      decide (0 < elevenSeed2362 % 2 ^ a ∧ oddPartLimit2362 a ≤ 50722769906982450951 ∧
        (4051 ≤ a → oddPartLimit2362 a < 25364273089539473407))) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4050 4 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

private def boundedOddParts : List ℕ :=
  [1, 907039141, 2147477503, 2147483647, 2618044087, 3429742051, 16240345087, 27437936767, 165030587263, 1965081755647, 2078764168447, 237406436816383, 599713149831883, 28770761984442367, 57541523965341613, 57541523968855453, 870315433021320703, 1947846149637944923, 1947851722486427227, 2179742219647188991, 2374668459772609267, 3110910283790618191, 4611672819992893441, 5622190778694674761, 5622206863957545289, 7365293895615578653, 7365314967950739997, 8979215896555802437, 14730628657256050267, 24887282595951997147, 34875775715289077761, 34875875495969292289, 42517939425859850569, 11, 9977430551, 23622252533, 23622320117, 28798484957, 37727162561, 178643795957, 301817304437, 1815336459893, 21615899312117, 22866405852917, 2611470804980213, 6596844648150713, 316478381828866037, 632956763618757743, 632956763657409983, 9573469763234527733, 21426307646017394153, 21426368947350699497, 23977164416119078901, 26121353057498701937, 34220013121696800101, 121, 109751736061, 259844777863, 259845521287, 316783334527, 414998788171, 1965081755527, 3319990348807, 19968701058823, 237774892433287, 251530464382087, 28726178854782343, 72565291129657843, 3481262200117526407, 6962524399806335173, 6962524400231509813, 1331, 1207269096671, 2858292556493, 2858300734157, 3484616679797, 4564986669881, 21615899310797, 36519893836877, 219655711647053, 2615523816766157, 2766835108202957, 315987967402605773, 798218202426236273, 38293884201292790477, 14641, 13279960063381, 31441218121423, 31441308075727, 38330783477767, 50214853368691, 237774892418767, 401718832205647, 2416212828117583, 28770761984427727, 30435186190232527, 3475867641428663503, 8780400226688599003, 161051, 146079560697191, 345853399335653, 345854388832997, 421638618255437, 552363387055601, 2615523816606437, 4418907154262117, 26578341109293413, 316478381828704997, 334787048092557797, 38234544055715298533, 1771561, 1606875167669101, 3804387392692183, 3804398277162967, 4638024800809807, 6075997257611611, 28770761982670807, 48607978696883287, 292361752202227543, 3481262200115754967, 3682657529018135767, 19487171, 17675626844360111, 41848261319614013, 41848381048792637, 51018272808907877, 66835969833727721, 316478381809378877, 534687765665716157, 3215979274224502973, 38293884201273304637, 40509232819199493437, 214358881, 194431895287961221, 460330874515754143, 460332191536719007, 561201000897986647, 735195668171004931, 3481262199903167647, 5881565422322877727, 35375772016469532703, 2357947691, 2138750848167573431, 5063639619673295573, 5063654106903909077, 6173211009877853117, 8087152349881054241, 38293884198934844117, 25937424601, 23526259329843307741, 285311670611, 3138428376721, 34522712143931, 379749833583241, 4177248169415651, 45949729863572161, 505447028499293771, 5559917313492231481]

private def divisorRows : ℕ → List (ℕ × ℕ)
  | 4050 => [(11, 53), (1331, 7), (19487171, 229), (2357947691, 7)]
  | 4051 => [(14641, 7), (1771561, 113), (214358881, 233), (907039141, 47), (2147477503, 11), (2147483647, 5)]
  | 4052 => [(11, 5), (1331, 5), (161051, 5), (19487171, 5)]
  | 4053 => [(1, 7), (14641, 257), (1771561, 7)]
  | _ => []

private def fermatRows : ℕ → List (ℕ × ℕ)
  | 4050 => [(161051, 2)]
  | 4051 => [(1, 3), (121, 2)]
  | 4052 => []
  | 4053 => [(121, 2), (214358881, 2)]
  | _ => []

private def boundedOddPartExpressions : List ℕ :=
  ((List.range 19).flatMap fun j => farTwoFreeMultiplierList.map (11 ^ j * ·)).filter
    (fun q => decide (q ≤ 50722769906982450951))

private theorem bounded_odd_part_expressions_eq :
    boundedOddPartExpressions = boundedOddParts := by
  decide +kernel

private def candidateOddParts (w : ℕ) : List ℕ :=
  boundedOddParts.filter fun q =>
    decide (q ≤ oddPartLimit2362 w ∧ nonseedValue2362 w q % 3 = 1)

private theorem odd_part_mem_candidates {w j A : ℕ}
    (hLo : 4050 ≤ w) (hHi : w ≤ 4053) (hj : j ≤ 18)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hMod : nonseedValue2362 w (11 ^ j * A) % 3 = 1) :
    11 ^ j * A ∈ candidateOddParts w := by
  have hBound := hQ.trans (odd_part_limit_at_2362_below_4054 hLo hHi).2.1
  have hMem : 11 ^ j * A ∈ boundedOddPartExpressions :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨A, hA, rfl⟩⟩, decide_eq_true hBound⟩
  rw [bounded_odd_part_expressions_eq] at hMem
  exact List.mem_filter.mpr ⟨hMem, decide_eq_true ⟨hQ, hMod⟩⟩

private def complementCheck (r : ℕ) : Bool :=
  let Y := elevenSeed2362
  decide (0 < r ∧ 0 < Y % r ∧ Y < r * r ∧ ¬ (r - Y % r) ∣ Y)

private def divisorCheck (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (divisorRows w).any fun (s, d) => decide (s = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

private def FermatRow (w q s a : ℕ) : Prop :=
  let r := nonseedValue2362 w q
  s = q ∧ 0 < a ∧ a < r ∧ FermatCheck r a 4148

private instance (w q s a : ℕ) : Decidable (FermatRow w q s a) := by
  unfold FermatRow FermatCheck
  infer_instance

private def fermatCheck (w q : ℕ) : Bool :=
  (fermatRows w).any fun (s, a) => decide (FermatRow w q s a)

private def terminalCheck (w q : ℕ) : Bool :=
  complementCheck (nonseedValue2362 w q) || (divisorCheck w q || fermatCheck w q)

private theorem check_of_mem {w q : ℕ}
    (hLo : 4050 ≤ w) (hHi : w ≤ 4053) (hq : q ∈ candidateOddParts w) :
    terminalCheck w q = true := by
  have h4050 : (candidateOddParts 4050).all (terminalCheck 4050) = true := by decide +kernel
  have h4051 : (candidateOddParts 4051).all (terminalCheck 4051) = true := by decide +kernel
  have h4052 : (candidateOddParts 4052).all (terminalCheck 4052) = true := by decide +kernel
  have h4053 : (candidateOddParts 4053).all (terminalCheck 4053) = true := by decide +kernel
  interval_cases w
  · exact List.all_eq_true.mp h4050 q hq
  · exact List.all_eq_true.mp h4051 q hq
  · exact List.all_eq_true.mp h4052 q hq
  · exact List.all_eq_true.mp h4053 q hq

/-- Every candidate in this weight window is composite or fails to have a
larger supplier dividing the normalized eleven seed. -/
theorem no_terminal_of_low_weight_nonseed_at_2362 {w j A r y : ℕ}
    (hLo : 4050 ≤ w) (hHi : w ≤ 4053) (hj : j ≤ 18)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False := by
  subst r
  let q := 11 ^ j * A
  let r := nonseedValue2362 w q
  have hMem := odd_part_mem_candidates hLo hHi hj hA hQ hrMod
  have hCheck := check_of_mem hLo hHi hMem
  change (complementCheck r || (divisorCheck w q || fermatCheck w q)) = true at hCheck
  rcases Bool.or_eq_true_iff.mp hCheck with hComp | hComposite
  · change decide (0 < r ∧ 0 < elevenSeed2362 % r ∧ elevenSeed2362 < r * r ∧
      ¬ (r - elevenSeed2362 % r) ∣ elevenSeed2362) = true at hComp
    obtain ⟨hPos, hRem, hSquare, hNotDvd⟩ := of_decide_eq_true hComp
    obtain ⟨d, hd⟩ := hSeed
    have hEq := complement_eq_of_large_supplier hPos hRem hSquare hy hDvd hd
    apply hNotDvd
    rw [← hEq, hd]
    exact dvd_mul_left d y
  rcases Bool.or_eq_true_iff.mp hComposite with hSmall | hFermat
  · obtain ⟨⟨s, d⟩, _, hs⟩ := List.any_eq_true.mp hSmall
    obtain ⟨_, hOne, hLess, hDiv⟩ := of_decide_eq_true hs
    exact (hrPrime.eq_one_or_self_of_dvd d hDiv).elim (fun hEq => hOne.ne hEq.symm) hLess.ne
  · obtain ⟨⟨s, a⟩, _, hs⟩ := List.any_eq_true.mp hFermat
    obtain ⟨_, hPos, hLess, hBad⟩ : FermatRow w q s a := of_decide_eq_true hs
    exact not_prime_of_fermat_check hPos hLess hBad hrPrime

#print axioms odd_part_limit_at_2362_below_4054
#print axioms no_terminal_of_low_weight_nonseed_at_2362

end OMA.Erdos1052Z11LowWeightNonseedCandidatesAt2362
