import Erdos1052Z11TerminalWindowNumericBase

namespace OMA.Erdos1052Z11TerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

private def rows4194 : List TerminalResidueRow :=
  [(11, .factor 229), (1331, .factor 7),
   (161051, .factor 641), (19487171, .fermat),
   (2357947691, .interval 4879), (285311670611, .interval 8227),
   (34522712143931, .interval 2011), (4177248169415651, .interval 5071),
   (505447028499293771, .interval 3559), (61159090448414546291, .interval 5755),
   (9977430551, .interval 2959), (1207269096671, .interval 7795),
   (146079560697191, .interval 5299), (17675626844360111, .interval 6811),
   (2138750848167573431, .interval 4855), (258788852628276385151, .interval 811),
   (23622252533, .interval 13159), (2858292556493, .interval 7615),
   (345853399335653, .interval 11515), (41848261319614013, .interval 7951),
   (5063639619673295573, .interval 10363), (23622320117, .interval 7447),
   (2858300734157, .interval 5935), (345854388832997, .interval 8995),
   (41848381048792637, .interval 2779), (5063654106903909077, .interval 6127),
   (28798484957, .interval 6283), (3484616679797, .interval 8647),
   (421638618255437, .interval 5203), (51018272808907877, .interval 9475),
   (6173211009877853117, .interval 13195), (37727162561, .interval 1747),
   (4564986669881, .interval 6295), (552363387055601, .interval 8719),
   (66835969833727721, .interval 9967), (8087152349881054241, .interval 3763),
   (178643795957, .interval 8611), (21615899310797, .interval 1639),
   (2615523816606437, .interval 1123), (316478381809378877, .interval 8275),
   (38293884198934844117, .interval 6163), (301817304437, .interval 2575),
   (36519893836877, .interval 9919), (4418907154262117, .interval 7063),
   (534687765665716157, .interval 9739), (64697219645551654997, .interval 2503),
   (1815336459893, .interval 10207), (219655711647053, .interval 3595),
   (26578341109293413, .interval 5683), (3215979274224502973, .interval 6823),
   (21615899312117, .interval 14599), (2615523816766157, .interval 13543),
   (316478381828704997, .interval 9271), (38293884201273304637, .interval 9151),
   (22866405852917, .interval 11527), (2766835108202957, .interval 7639),
   (334787048092557797, .interval 1699), (40509232819199493437, .interval 5155),
   (2611470804980213, .interval 13387), (315987967402605773, .interval 13867),
   (38234544055715298533, .interval 7723), (6596844648150713, .interval 3331),
   (798218202426236273, .interval 1747), (96584402493574589033, .interval 6295),
   (316478381828866037, .interval 8671), (38293884201292790477, .interval 5095),
   (632956763618757743, .interval 6487), (76587768397869686903, .interval 9319),
   (632956763657409983, .interval 4675), (76587768402546607943, .interval 12091),
   (9573469763234527733, .interval 3739), (21426307646017394153, .interval 775),
   (21426368947350699497, .interval 14587), (23977164416119078901, .interval 13195),
   (26121353057498701937, .interval 14311), (34220013121696800101, .interval 7735),
   (50728401019921827851, .interval 5191), (61844098565641422371, .interval 3415),
   (61844275503532998179, .interval 12607), (81018232851771365183, .interval 4339),
   (81018464647458139967, .interval 6343), (98771374862113826807, .interval 2131),
   (162036915229816552937, .interval 4351), (273760108555471968617, .interval 2215),
   (279007003984934207477, .interval 13843)]

theorem no_terminal_candidate_4194 {j A r y d : ℕ}
    (hj : j ≤ 25) (hA : A ∈ terminalMultiplierBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4194)
    (hr : r = 2 ^ 4194 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hCapEq : oddPartLimit2446 4194 = 288689645376270298433 := by decide +kernel
  have hCoverage : terminalAdmissibleParts 4194 288689645376270298433 = rows4194.map Prod.fst := by
    decide +kernel
  have hRows : (rows4194.all fun row => decide (TerminalRowCheck 4194 row)) = true := by
    decide +kernel
  exact terminal_window_of_checked_rows hCapEq hCoverage hRows hj hA hCap hr hPrime hMod
    hOrder hLink hProduct hdMod

#print axioms no_terminal_candidate_4194

end OMA.Erdos1052Z11TerminalWindow
