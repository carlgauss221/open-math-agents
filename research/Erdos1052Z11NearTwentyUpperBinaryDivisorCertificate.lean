import Erdos1052Z11FarHighBinaryDivisorKernel

namespace OMA.Erdos1052Z11NearTwentyUpperBinaryDivisorCertificate

open private witnessCheck witness_divides hasTrialDivisor not_prime_of_trial_divisor
  from Erdos1052Z11FarHighBinaryDivisorKernel

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private def upperSliceData : ℕ → List ℕ × List (ℕ × ℕ)
  | 0 =>
      ([54851, 55057, 55201, 55217, 55249],
       [(54833, 3289981), (54881, 4390481), (54907, 219629),
       (54979, 219917), (55001, 660013), (55009, 14522377),
       (55049, 440393), (55051, 2642449), (55073, 1321753),
       (55147, 220589), (55163, 9046733), (55171, 1544789),
       (55219, 220877), (55243, 220973), (55259, 125990521),
       (55291, 464002073), (55313, 47790433)])
  | 1 =>
      ([55619, 55681, 55691],
       [(55331, 663973), (55337, 134800933), (55339, 18487210409),
       (55411, 664933), (55441, 887057), (55457, 19742693),
       (55529, 587446177553), (55547, 171329611177), (55579, 222317),
       (55603, 1814891928541), (55609, 222437), (55633, 222533),
       (55667, 1336009), (55673, 1113461), (55697, 1336729),
       (55721, 173626637), (55763, 24089617), (55787, 1107706673),
       (55793, 8034193), (55817, 1349431793), (55819, 223277)])
  | 2 =>
      ([56171, 56299],
       [(55843, 893489), (55849, 30828649), (55889, 670669),
       (55897, 223589), (55921, 11263160453), (55931, 447449),
       (55987, 646537877), (56003, 9184493), (56009, 448073),
       (56041, 1569149), (56081, 588850501), (56099, 448793),
       (56113, 2449669129), (56123, 98776481), (56131, 24250612717),
       (56179, 224717), (56209, 6295409), (56249, 16199713),
       (56267, 450137)])
  | 3 =>
      ([56713, 56779, 56809, 56843, 56857],
       [(56369, 3780556093), (56377, 225509), (56393, 39700673),
       (56401, 1828971629), (56417, 451337), (56443, 174973301),
       (56467, 142296841), (56473, 22363309), (56489, 1922401110337),
       (56531, 185873929), (56569, 15160493), (56611, 679333),
       (56633, 679597), (56659, 226637), (56681, 1410988246777),
       (56731, 64673341), (56737, 907793), (56747, 453977),
       (56827, 7265218297)])
  | 4 =>
      ([56963, 57059, 57097, 57131, 57241, 57329, 57331],
       [(56873, 8872189), (56891, 356820353), (56897, 455177),
       (56921, 1525027433), (56923, 227693), (56929, 58295297),
       (56993, 509289449), (57041, 456329), (57073, 36007583993),
       (57089, 260782553), (57107, 64416697), (57139, 9180637409),
       (57163, 1371913), (57179, 10211025821), (57193, 228773),
       (57203, 26542193), (57251, 687013), (57259, 229037),
       (57283, 229133), (57347, 4587761)])
  | 5 =>
      ([57467],
       [(57427, 22741093), (57457, 1378969), (57529, 230117),
       (57571, 138170401), (57587, 460697), (57593, 2073349),
       (57601, 7603333), (57641, 3227897), (57649, 230597),
       (57667, 6228037), (57689, 71072849), (57697, 2769457),
       (57713, 31165021), (57731, 17781149), (57737, 4618961),
       (57787, 91765757), (57793, 2442856015753), (57803, 117918121),
       (57809, 3468541), (57859, 4165849), (57881, 391738609)])
  | 6 =>
      ([58153, 58193, 58313, 58393],
       [(57899, 100049473), (57923, 3327262548089), (57947, 8112581),
       (57977, 13682573), (58027, 232109), (58043, 696517),
       (58049, 458157537401), (58057, 1152315337), (58067, 59228341),
       (58073, 70849061), (58099, 2489658349), (58129, 8603093),
       (58147, 9070933), (58169, 909995837), (58171, 698053),
       (58211, 4131816781), (58217, 192116101), (58243, 29354473),
       (58321, 20528993), (58337, 188778533), (58363, 14240573),
       (58369, 233477), (58379, 1167581)])
  | 7 =>
      ([58603],
       [(58403, 4205017), (58411, 5521942297), (58417, 233669),
       (58427, 79694429), (58441, 3003166109), (58451, 838187341),
       (58481, 18713921), (58537, 234149), (58579, 234317),
       (58601, 1875233), (58657, 234629), (58699, 7748269),
       (58763, 357984197), (58771, 67704193), (58787, 5643553),
       (58889, 140626933), (58897, 1973285089), (58907, 1178141)])
  | 8 =>
      ([59009, 59123, 59393, 59417],
       [(58913, 6833909), (58921, 707053), (58937, 2360780473),
       (58963, 137501717), (58979, 203123677), (59011, 8219524169),
       (59051, 29053093), (59083, 236333), (59107, 236429),
       (59113, 1785806094521), (59209, 2368361), (59219, 4974397),
       (59233, 947729), (59243, 710917), (59273, 52927943897),
       (59281, 624110369), (59369, 2849713), (59377, 237509),
       (59387, 677550321317), (59419, 1426057)])
  | 9 =>
      ([59443, 59467, 59651, 59753, 59771, 59921],
       [(59441, 475529), (59473, 105111152849), (59497, 2855857),
       (59513, 106885349), (59539, 238157), (59561, 1191221),
       (59611, 9804578837), (59617, 5723233), (59627, 477017),
       (59659, 715909), (59699, 477593), (59707, 238829),
       (59723, 146852406917), (59729, 176320009), (59747, 477977),
       (59779, 174949699633), (59809, 239237), (59833, 239333),
       (59929, 37635413)])
  | 10 =>
      ([60107, 60257, 60289, 60331, 60337],
       [(59971, 3905791289), (60017, 38170813), (60041, 480329),
       (60083, 15861913), (60089, 480713), (60091, 56245177),
       (60139, 75294029), (60161, 90722789), (60169, 240677),
       (60209, 481673), (60217, 240869), (60251, 10604177),
       (60259, 241037), (60353, 3621181), (60427, 20545181),
       (60443, 725317)])
  | 11 =>
      ([60793, 60889, 60923],
       [(60449, 1024247857), (60457, 222965417), (60497, 21052957),
       (60521, 4671010781), (60539, 726469), (60601, 31512521),
       (60611, 1212221), (60617, 31763309), (60649, 10916821),
       (60659, 6551173), (60689, 728269), (60737, 169820653),
       (60761, 9478717), (60763, 3645781), (60779, 6321017),
       (60811, 279487357), (60859, 243437), (60899, 730789),
       (60913, 5719974353), (60937, 1218983749), (60953, 184310900461)])
  | 12 =>
      ([61001, 61121],
       [(60961, 4389193), (61027, 244109), (61043, 167564988377),
       (61051, 463254989), (61057, 29551589), (61091, 488729),
       (61099, 7331881), (61129, 1711613), (61153, 1127025328801),
       (61169, 1223381), (61211, 8079853), (61283, 71333413),
       (61291, 1716149), (61297, 16427597), (61331, 110886449),
       (61339, 56677237), (61363, 736357), (61379, 1473097),
       (61403, 117648149), (61409, 491273), (61417, 49624937),
       (61441, 5406809)])
  | 13 =>
      ([61603, 61609, 61729, 61961],
       [(61483, 9837281), (61507, 26817053), (61547, 141558101),
       (61553, 100946921), (61561, 52536649889), (61627, 246509),
       (61643, 7150589), (61651, 739813), (61657, 137125169),
       (61667, 20720113), (61673, 109531249), (61681, 32814293),
       (61723, 382929493), (61819, 122401621), (61843, 9647509),
       (61979, 35132176361)])
  | 14 =>
      ([62099, 62129, 62299, 62323, 62401, 62459, 62473],
       [(61987, 35952461), (62003, 3472169), (62011, 8433497),
       (62017, 1730362860277), (62057, 7198613), (62081, 119940493),
       (62131, 126369483521), (62137, 19635293), (62171, 661002073),
       (62201, 746413), (62219, 1244381), (62233, 101813189),
       (62273, 9714589), (62297, 132318829), (62347, 997553),
       (62417, 2996017), (62467, 723367861), (62483, 8997553)])
  | 15 =>
      ([62683, 62873, 62921, 62971],
       [(62497, 249989), (62507, 500057), (62539, 422763641),
       (62563, 250253), (62603, 751237), (62617, 44332837),
       (62627, 3507113), (62633, 465989521), (62659, 751909),
       (62723, 1505353), (62731, 398216389), (62753, 6526313),
       (62761, 4518793), (62801, 502409), (62819, 502553),
       (62827, 16586329), (62851, 738373549), (62897, 9811933),
       (62929, 2821232929), (62939, 1258781), (62969, 947654736137),
       (62987, 117128357669)])
  | 16 =>
      ([63467],
       [(63059, 504473), (63067, 1513609), (63073, 252293),
       (63097, 1766717), (63113, 1514713), (63131, 1262621),
       (63179, 7581481), (63211, 911929926361), (63241, 6830029),
       (63281, 289826981), (63299, 25825993), (63313, 1013009),
       (63331, 6333101), (63337, 253349), (63347, 1520329),
       (63353, 2027297), (63361, 22809961), (63377, 8872781),
       (63409, 253637), (63419, 92084389), (63443, 48980026177),
       (63473, 484425937), (63499, 7619881)])
  | 17 =>
      ([63521, 63611, 63659, 63809, 63841, 63907, 63929],
       [(63577, 37383277), (63587, 31587732469), (63601, 1029064181),
       (63617, 2290213), (63649, 3660326693), (63667, 4074689),
       (63689, 509513), (63691, 158463209), (63697, 5605337),
       (63737, 6118753), (63761, 169604261), (63793, 255173),
       (63803, 1550157689), (63857, 4059738149221), (63913, 255653),
       (63977, 1279541), (64019, 69140521)])
  | 18 =>
      ([64513],
       [(64033, 256133), (64067, 512537), (64081, 1794269),
       (64091, 1281821), (64123, 256493), (64153, 769837),
       (64171, 770053), (64187, 10675325093), (64217, 1541209),
       (64283, 4394643013), (64403, 1288061), (64433, 1546393),
       (64451, 11601181), (64483, 1031729), (64489, 773869),
       (64499, 515993)])
  | 19 =>
      ([64627, 64747, 64937, 65027, 65033],
       [(64553, 6713513), (64577, 166608661), (64579, 258317),
       (64601, 144706241), (64609, 258437), (64633, 922442177),
       (64667, 49683397433), (64763, 14506913), (64793, 1555033),
       (64811, 5962613), (64817, 16852421), (64849, 259397),
       (64891, 778693), (64921, 13858556029), (64969, 2288987809),
       (65003, 2860133), (65011, 33025589)])
  | 20 =>
      ([],
       [(65089, 2603561), (65099, 20310889), (65123, 1302461),
       (65129, 3648005549), (65147, 2866469), (65171, 521369),
       (65179, 260717), (65203, 8085173), (65257, 1827197),
       (65267, 3916021)])
  | _ => ([], [])

def nearTwentyUpperBinarySurvivors : List ℕ :=
  (List.range 21).flatMap (fun i => (upperSliceData i).1)

private def upperIndexCheck (survivors witnesses : List ℕ) (s : ℕ) : Bool :=
  if s < 65268 ∧ (s % 8 = 1 ∨ s % 8 = 3) then
    decide (hasTrialDivisor s = true ∨ (229 ∣ s ∨ 233 ∣ s ∨ 239 ∣ s ∨ 241 ∣ s ∨ 251 ∣ s) ∨
      s ∈ survivors ∨ s ∈ witnesses)
  else true

private def upperSliceCheck (i : ℕ) : Bool :=
  let (survivors, rows) := upperSliceData i
  rows.all witnessCheck &&
    (List.range 512).all (fun offset =>
      upperIndexCheck survivors (rows.map Prod.fst) (54816 + 512 * i + offset))

private theorem upper_slice_0_checked : upperSliceCheck 0 = true := by
  decide +kernel

private theorem upper_slice_1_checked : upperSliceCheck 1 = true := by
  decide +kernel

private theorem upper_slice_2_checked : upperSliceCheck 2 = true := by
  decide +kernel

private theorem upper_slice_3_checked : upperSliceCheck 3 = true := by
  decide +kernel

private theorem upper_slice_4_checked : upperSliceCheck 4 = true := by
  decide +kernel

private theorem upper_slice_5_checked : upperSliceCheck 5 = true := by
  decide +kernel

private theorem upper_slice_6_checked : upperSliceCheck 6 = true := by
  decide +kernel

private theorem upper_slice_7_checked : upperSliceCheck 7 = true := by
  decide +kernel

private theorem upper_slice_8_checked : upperSliceCheck 8 = true := by
  decide +kernel

private theorem upper_slice_9_checked : upperSliceCheck 9 = true := by
  decide +kernel

private theorem upper_slice_10_checked : upperSliceCheck 10 = true := by
  decide +kernel

private theorem upper_slice_11_checked : upperSliceCheck 11 = true := by
  decide +kernel

private theorem upper_slice_12_checked : upperSliceCheck 12 = true := by
  decide +kernel

private theorem upper_slice_13_checked : upperSliceCheck 13 = true := by
  decide +kernel

private theorem upper_slice_14_checked : upperSliceCheck 14 = true := by
  decide +kernel

private theorem upper_slice_15_checked : upperSliceCheck 15 = true := by
  decide +kernel

private theorem upper_slice_16_checked : upperSliceCheck 16 = true := by
  decide +kernel

private theorem upper_slice_17_checked : upperSliceCheck 17 = true := by
  decide +kernel

private theorem upper_slice_18_checked : upperSliceCheck 18 = true := by
  decide +kernel

private theorem upper_slice_19_checked : upperSliceCheck 19 = true := by
  decide +kernel

private theorem upper_slice_20_checked : upperSliceCheck 20 = true := by
  decide +kernel

private theorem upper_slice_checked {i : ℕ} (hi : i < 21) : upperSliceCheck i = true := by
  interval_cases i
  · exact upper_slice_0_checked
  · exact upper_slice_1_checked
  · exact upper_slice_2_checked
  · exact upper_slice_3_checked
  · exact upper_slice_4_checked
  · exact upper_slice_5_checked
  · exact upper_slice_6_checked
  · exact upper_slice_7_checked
  · exact upper_slice_8_checked
  · exact upper_slice_9_checked
  · exact upper_slice_10_checked
  · exact upper_slice_11_checked
  · exact upper_slice_12_checked
  · exact upper_slice_13_checked
  · exact upper_slice_14_checked
  · exact upper_slice_15_checked
  · exact upper_slice_16_checked
  · exact upper_slice_17_checked
  · exact upper_slice_18_checked
  · exact upper_slice_19_checked
  · exact upper_slice_20_checked

theorem near_twenty_upper_binary_survivor_count : nearTwentyUpperBinarySurvivors.length = 77 := by
  decide +kernel

theorem near_twenty_upper_binary_survivor_le {s : ℕ} (hs : s ∈ nearTwentyUpperBinarySurvivors) :
    s ≤ 65033 :=
  of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : nearTwentyUpperBinarySurvivors.all (fun x => decide (x ≤ 65033)) = true) s hs)

/-- In the upper window, a candidate either remains in the catalog or has a small divisor
of its normalized binary seed. -/
theorem near_twenty_upper_binary_half_index_cases {s : ℕ} (hs : s.Prime) (hLo : 54816 ≤ s)
    (hHi : s < 65268) (hMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ nearTwentyUpperBinarySurvivors ∨
      ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  let i := (s - 54816) / 512
  have hi : i < 21 := by dsimp only [i]; omega
  have hStart : 54816 + 512 * i ≤ s := by dsimp only [i]; omega
  have hOffset : s - (54816 + 512 * i) < 512 := by dsimp only [i]; omega
  obtain ⟨hWitnesses, hCovered⟩ := Bool.and_eq_true_iff.mp (upper_slice_checked hi)
  have hCandidate := List.all_eq_true.mp hCovered _ (List.mem_range.mpr hOffset)
  rw [Nat.add_sub_of_le hStart, upperIndexCheck, if_pos ⟨hHi, hMod⟩] at hCandidate
  rcases of_decide_eq_true hCandidate with hComposite | hNew | hKeep | hFound
  · exact (not_prime_of_trial_divisor (by omega) hComposite hs).elim
  · rcases hNew with hd | hd | hd | hd | hd <;>
      rcases (Nat.dvd_prime hs).mp hd with hOne | hEq <;> omega
  · exact Or.inl (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hKeep⟩)
  · obtain ⟨⟨s', d⟩, hRow, hEq⟩ := List.mem_map.mp hFound
    change s' = s at hEq
    subst s'
    exact Or.inr ⟨d, witness_divides (List.all_eq_true.mp hWitnesses (s, d) hRow)⟩

#print axioms near_twenty_upper_binary_survivor_count
#print axioms near_twenty_upper_binary_survivor_le
#print axioms near_twenty_upper_binary_half_index_cases

end OMA.Erdos1052Z11NearTwentyUpperBinaryDivisorCertificate
