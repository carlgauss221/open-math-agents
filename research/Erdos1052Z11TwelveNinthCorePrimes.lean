import Erdos1052Z11TwelveNinthSourcePrimes
import Erdos1052Z11PureSuccessorsTo32Primes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveNinthCorePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_47 prime_53 from Erdos1052Z11Core46CandidatePrimes
open private prime_59 prime_61 prime_67 prime_71 from Erdos1052Z11Core46CandidatePrimes
open private prime_73 prime_79 prime_83 prime_89 from Erdos1052Z11Core46CandidatePrimes
open private prime_97 prime_101 prime_103 prime_107 from Erdos1052Z11Core46CandidatePrimes
open private prime_109 prime_113 prime_127 prime_131 from Erdos1052Z11Core46CandidatePrimes
open private prime_137 prime_139 prime_149 prime_151 from Erdos1052Z11Core46CandidatePrimes
open private prime_157 prime_163 prime_167 prime_181 from Erdos1052Z11Core46CandidatePrimes
open private prime_191 prime_193 prime_197 prime_223 from Erdos1052Z11Core46CandidatePrimes
open private prime_227 prime_229 prime_233 prime_239 from Erdos1052Z11Core46CandidatePrimes
open private prime_251 prime_311 prime_313 prime_317 from Erdos1052Z11Core46CandidatePrimes
open private prime_337 prime_349 prime_359 prime_367 from Erdos1052Z11Core46CandidatePrimes
open private prime_383 prime_397 prime_421 prime_431 from Erdos1052Z11Core46CandidatePrimes
open private prime_439 prime_443 prime_461 prime_499 from Erdos1052Z11Core46CandidatePrimes
open private prime_521 prime_571 prime_617 prime_683 from Erdos1052Z11Core46CandidatePrimes
open private prime_839 prime_863 prime_919 prime_1013 from Erdos1052Z11Core46CandidatePrimes
open private prime_1087 prime_1103 prime_1117 prime_1171 from Erdos1052Z11Core46CandidatePrimes
open private prime_1181 prime_1549 prime_1559 prime_1607 from Erdos1052Z11Core46CandidatePrimes
open private prime_1847 prime_2801 prime_7309 prime_314422407899058274303 from Erdos1052Z11Core46CandidatePrimes
open private prime_342821937246779184127 prime_383634630657928331263 prime_421232720687428272127 prime_487300670404803166207 from Erdos1052Z11Core46CandidatePrimes
open private prime_498650091216252698623 prime_527497616439822516223 prime_574669824898593973831 prime_648147725985517666303 from Erdos1052Z11Core46CandidatePrimes
open private prime_842465452428012702013 prime_891203123142730227457 prime_921302829984080986111 prime_935394667426513682431 from Erdos1052Z11Core46CandidatePrimes
open private prime_942757631008264484863 prime_1197513616878056488663 prime_1360574061077725959937 prime_1371287748987116736511 from Erdos1052Z11Core46CandidatePrimes
open private prime_1534538522631621049663 prime_1545350439897193424527 prime_1684930904856882839551 prime_1729323243444820508671 from Erdos1052Z11Core46CandidatePrimes
open private prime_1994594657339799240703 prime_2190080839788595206463 prime_2450808588881491496767 prime_2721148123422585257983 from Erdos1052Z11Core46CandidatePrimes
open private prime_3011361496229313396223 prime_4380161736887551497871 prime_4633559988187553595391 prime_5185181805469602894847 from Erdos1052Z11Core46CandidatePrimes
open private prime_6493253910922105192447 prime_6586324892829310687651 prime_7542082625862726303871 prime_8439961874473915773151 from Erdos1052Z11Core46CandidatePrimes
open private prime_9803234355525965987071 prime_9803234355530954362111 prime_10884592478940280645777 prime_10953302443211727306751 from Erdos1052Z11Core46CandidatePrimes
open private prime_10970302006087645134847 prime_13479447061990845223993 prime_17383762203182467708417 prime_18505519322966204489971 from Erdos1052Z11Core46CandidatePrimes
open private prime_19606468684492554823507 from Erdos1052Z11Core46CandidatePrimes
open private prime_907 prime_1447 prime_1481 prime_1571 from Erdos1052Z11EighthSourcePrimes
open private prime_1801 prime_2711 prime_2909 prime_3083 from Erdos1052Z11EighthSourcePrimes
open private prime_3221 prime_3331 prime_4273 prime_179461 from Erdos1052Z11EighthSourcePrimes
open private prime_449 prime_541 prime_613 prime_1153 from Erdos1052Z11FifthCorePrimes
open private prime_2287 prime_3851 prime_4159 prime_6079 from Erdos1052Z11FifthCorePrimes
open private prime_228147346695684972445471 prime_241345950371531281301503 prime_249497943131077687665343 prime_264999785091355018394623 from Erdos1052Z11FifthCorePrimes
open private prime_296547835363798594927867 prime_313703467884924846486031 prime_331851631195988541304831 prime_331851635704416170934271 from Erdos1052Z11FifthCorePrimes
open private prime_371358322303947430166527 prime_407753232717003907530751 prime_415567061348713106505727 prime_442706750321874050220031 from Erdos1052Z11FifthCorePrimes
open private prime_456295952696918576534533 prime_540157559966330609481727 prime_560660694985880372854783 prime_593095678509320931910591 from Erdos1052Z11FifthCorePrimes
open private prime_627406998753661823172607 prime_658515961526949865406407 prime_742716643947270102843391 prime_742716644607516903211183 from Erdos1052Z11FifthCorePrimes
open private prime_753362440862735168443087 prime_785683723539058710806527 prime_836992449827293126197247 prime_884853459267654991628287 from Erdos1052Z11FifthCorePrimes
open private prime_1159193297435673647611903 prime_1176923785993362137022463 prime_1176923801435214492729343 prime_1184353236669837087358207 from Erdos1052Z11FifthCorePrimes
open private prime_347 prime_353 prime_379 prime_389 from Erdos1052Z11FifthSourcePrimes
open private prime_827 prime_941 prime_1789 prime_2903 from Erdos1052Z11FifthSourcePrimes
open private prime_257 prime_271 prime_277 prime_293 from Erdos1052Z11FourthHighCorePrimes
open private prime_307 prime_331 prime_467 prime_491 from Erdos1052Z11FourthHighCorePrimes
open private prime_503 prime_547 prime_607 prime_787 from Erdos1052Z11FourthHighCorePrimes
open private prime_887 prime_6569 prime_34961 prime_11514279657385052751871 from Erdos1052Z11FourthHighCorePrimes
open private prime_17856397159012483403551 prime_27869410607018449829887 prime_28518499930082815921663 prime_30168330516741023596543 from Erdos1052Z11FourthHighCorePrimes
open private prime_39212932150208625594367 prime_43881208024350580539391 prime_45363262387468670484607 prime_45546842034530097485311 from Erdos1052Z11FourthHighCorePrimes
open private prime_45546842632128360292351 prime_52312028114205820387327 prime_60336654983836014215167 prime_71425588636049933614207 from Erdos1052Z11FourthHighCorePrimes
open private prime_87762156118087246450687 prime_96363567882850084585471 prime_101141889185838745468927 prime_103892062574753683079167 from Erdos1052Z11FourthHighCorePrimes
open private prime_107835577906855462346497 prime_114073671855294082177663 prime_148273919618275713844207 prime_156608692452209862791167 from Erdos1052Z11FourthHighCorePrimes
open private prime_165925815675259499577343 from Erdos1052Z11FourthHighCorePrimes
open private prime_1578820696192615785848373247 prime_4104317083266350802664423423 prime_4182980144379515772210249727 prime_6436321063628285726135681023 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_10874114398767842759398129663 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_1279 from Erdos1052Z11PureSuccessorsTo32Primes
open private prime_1283 prime_1433 prime_5081 prime_8377 from Erdos1052Z11SeventhCorePrimes
open private prime_102009008835928015839936511 prime_116811775605461243066058751 prime_116811775713619214015135743 prime_116811775763756626869223423 from Erdos1052Z11SeventhCorePrimes
open private prime_116811775767954492168863743 prime_123569128211515238265139201 prime_143529139799562334590992383 prime_160616189563761246288478207 from Erdos1052Z11SeventhCorePrimes
open private prime_160616191606226419270811647 prime_166040881230966515980370431 prime_178333163416622547467239423 prime_186559864973435279299837951 from Erdos1052Z11SeventhCorePrimes
open private prime_197352584434708387771749433 prime_201135032872158596089032703 prime_226665207563033707534554223 prime_228306211678637175461031103 from Erdos1052Z11SeventhCorePrimes
open private prime_231798281745511544021725183 prime_261436258901845949930336767 prime_276560670199218069622419967 prime_303664114478792846756941567 from Erdos1052Z11SeventhCorePrimes
open private prime_318228745278909756353188351 prime_321232379147302391181737983 prime_359473791459685361462018047 prime_359474856157593020610089983 from Erdos1052Z11SeventhCorePrimes
open private prime_362007607898828796187717807 prime_364627421377563821526454591 prime_379958262726868532398648681 prime_433388237735534888167321003 from Erdos1052Z11SeventhCorePrimes
open private prime_522872517338612070588186751 prime_553121341147707133736910847 prime_553121341405555804589785087 prime_574116609229254982155666367 from Erdos1052Z11SeventhCorePrimes
open private prime_602584986334523174009601991 prime_607329913862301809446691071 prime_607329974756457323905875967 prime_618970019642690137449562111 from Erdos1052Z11SeventhCorePrimes
open private prime_659391581263272725359258111 prime_679632149001998848483131391 prime_679632149881141779582943231 prime_702586207232184862086268927 from Erdos1052Z11SeventhCorePrimes
open private prime_789410258540119564979535871 prime_803878638496515242099620351 prime_816071999521122911442833407 prime_835078714922249829600861511 from Erdos1052Z11SeventhCorePrimes
open private prime_883389053016300650687069311 prime_933046115322072966024729601 prime_934494193883061501619601407 prime_934494204877748416664305663 from Erdos1052Z11SeventhCorePrimes
open private prime_988553025691618863810990871 prime_988553025692121940480753663 prime_1044121563403414393511217151 from Erdos1052Z11SeventhCorePrimes
open private prime_523 prime_631 prime_797 prime_1423 from Erdos1052Z11SeventhSourcePrimes
open private prime_1579 prime_2063 prime_2447 prime_2521 from Erdos1052Z11SeventhSourcePrimes
open private prime_3389 prime_10601 prime_11903 from Erdos1052Z11SeventhSourcePrimes
open private prime_751 prime_823 prime_1033 prime_1487 from Erdos1052Z11SixthCorePrimes
open private prime_1931 prime_2693 prime_3319 prime_7369 from Erdos1052Z11SixthCorePrimes
open private prime_1254813997384964160260863 prime_1377791971544535448930687 prime_1571367447174874444857343 prime_1631012930868015630123007 from Erdos1052Z11SixthCorePrimes
open private prime_1686099172564303536038911 prime_1725364309386117604118881 prime_1725369245707127747109217 prime_2242643034364510981495027 from Erdos1052Z11SixthCorePrimes
open private prime_2509627993847287801106431 prime_3450738447869656377342463 prime_3831376557779000043241471 prime_3991967090097243002645503 from Erdos1052Z11SixthCorePrimes
open private prime_4351706402159323605860023 prime_4571237672707195751309311 prime_4571250749223168055967743 prime_4603458474050112194084863 from Erdos1052Z11SixthCorePrimes
open private prime_4744764790175243696918527 prime_5019255989722787800875007 prime_5488954748883709128637567 prime_5829995856699950735089663 from Erdos1052Z11SixthCorePrimes
open private prime_5941733159264131500474367 prime_8016244302962432260748287 prime_8766399196837563861244543 prime_9142501494189027094956031 from Erdos1052Z11SixthCorePrimes
open private prime_10038511966094325575989423 prime_11233557110137749323644927 prime_12751124992517545491294271 prime_13048104926408262818290303 from Erdos1052Z11SixthCorePrimes
open private prime_14601470505189229218258943 prime_14601471969570492046671871 prime_16032488606509182822907903 prime_16339717793622061884637183 from Erdos1052Z11SixthCorePrimes
open private prime_18830780822963431883669503 prime_19479097012963031910017641 prime_20077023960127395231432703 prime_23137787189699336612500591 from Erdos1052Z11SixthCorePrimes
open private prime_23766864597505683662305483 prime_29202859994955285037481983 prime_32909782966851204869084521 prime_34813654710003973467766783 from Erdos1052Z11SixthCorePrimes
open private prime_36570005976756108379824127 prime_44089343087818259057983903 prime_47533865212625286581977087 prime_50283614423194285887193087 from Erdos1052Z11SixthCorePrimes
open private prime_55211815162542928411664383 prime_57949404614371588155763903 prime_64848423030392617098543103 prime_67839944983386884709023743 from Erdos1052Z11SixthCorePrimes
open private prime_73139802792869920004636671 prime_75916245853132440301534207 prime_84954017586173066574036991 prime_89868713992021607878971823 from Erdos1052Z11SixthCorePrimes
open private prime_90501903162139235714057791 from Erdos1052Z11SixthCorePrimes
open private prime_487 prime_509 prime_577 prime_641 from Erdos1052Z11SixthSourcePrimes
open private prime_691 prime_1019 prime_1151 prime_1201 from Erdos1052Z11SixthSourcePrimes
open private prime_1277 prime_1361 prime_1367 prime_1741 from Erdos1052Z11SixthSourcePrimes
open private prime_1811 prime_1987 prime_2389 prime_3191 from Erdos1052Z11SixthSourcePrimes
open private prime_12149 prime_61909 from Erdos1052Z11SixthSourcePrimes
open private prime_35353 from Erdos1052Z11TwelveNinthSourcePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_1373 : Nat.Prime 1373 := by norm_num
private theorem prime_1399 : Nat.Prime 1399 := by norm_num
private theorem prime_1723 : Nat.Prime 1723 := by norm_num
private theorem prime_2069 : Nat.Prime 2069 := by norm_num
private theorem prime_2281 : Nat.Prime 2281 := by norm_num
private theorem prime_2357 : Nat.Prime 2357 := by norm_num
private theorem prime_2683 : Nat.Prime 2683 := by norm_num
private theorem prime_2707 : Nat.Prime 2707 := by norm_num
private theorem prime_2753 : Nat.Prime 2753 := by norm_num
private theorem prime_3803 : Nat.Prime 3803 := by norm_num
private theorem prime_3917 : Nat.Prime 3917 := by norm_num
private theorem prime_4073 : Nat.Prime 4073 := by norm_num
private theorem prime_4099 : Nat.Prime 4099 := by norm_num
private theorem prime_4219 : Nat.Prime 4219 := by norm_num
private theorem prime_4231 : Nat.Prime 4231 := by norm_num
private theorem prime_4261 : Nat.Prime 4261 := by norm_num
private theorem prime_4391 : Nat.Prime 4391 := by norm_num
private theorem prime_4793 : Nat.Prime 4793 := by norm_num
private theorem prime_5039 : Nat.Prime 5039 := by norm_num
private theorem prime_5701 : Nat.Prime 5701 := by norm_num
private theorem prime_6173 : Nat.Prime 6173 := by norm_num
private theorem prime_6571 : Nat.Prime 6571 := by norm_num
private theorem prime_6703 : Nat.Prime 6703 := by norm_num
private theorem prime_7457 : Nat.Prime 7457 := by norm_num
private theorem prime_7591 : Nat.Prime 7591 := by norm_num
private theorem prime_9377 : Nat.Prime 9377 := by norm_num
private theorem prime_9491 : Nat.Prime 9491 := by norm_num
private theorem prime_9533 : Nat.Prime 9533 := by norm_num
private theorem prime_9781 : Nat.Prime 9781 := by norm_num
private theorem prime_9967 : Nat.Prime 9967 := by norm_num

private theorem prime_34359709759 : Nat.Prime 34359709759 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 3, 11, 59, 941, 9377] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_59
  · exact prime_941
  · exact prime_9377

private theorem prime_904103 : Nat.Prime 904103 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 251, 1801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_251
  · exact prime_1801

private theorem prime_841697301274237 : Nat.Prime 841697301274237 := by
  apply prime_of_lucas_list (a := 5) (fuel := 50) (by decide +kernel)
    [2, 2, 3, 3, 3, 11, 17, 31, 1487, 904103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_31
  · exact prime_1487
  · exact prime_904103

private theorem prime_1214659949022087295735513087 : Nat.Prime 1214659949022087295735513087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 7, 34359709759, 841697301274237] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_34359709759
  · exact prime_841697301274237

private theorem prime_23689 : Nat.Prime 23689 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_47

private theorem prime_161047 : Nat.Prime 161047 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 23, 389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_23
  · exact prime_389

private theorem prime_75369997 : Nat.Prime 75369997 := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide +kernel)
    [2, 2, 3, 3, 13, 161047] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_161047

private theorem prime_27691 : Nat.Prime 27691 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 5, 13, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_71

private theorem prime_31189 : Nat.Prime 31189 := by
  apply prime_of_lucas_list (a := 13) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 23, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_113

private theorem prime_651195567647 : Nat.Prime 651195567647 := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide +kernel)
    [2, 13, 29, 27691, 31189] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_29
  · exact prime_27691
  · exact prime_31189

private theorem prime_23443040435293 : Nat.Prime 23443040435293 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 2, 3, 3, 651195567647] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_651195567647

private theorem prime_1255684164232504465035671071 : Nat.Prime 1255684164232504465035671071 := by
  apply prime_of_lucas_list (a := 6) (fuel := 91) (by decide +kernel)
    [2, 3, 5, 23689, 75369997, 23443040435293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23689
  · exact prime_75369997
  · exact prime_23443040435293

private theorem prime_73361 : Nat.Prime 73361 := by
  apply prime_of_lucas_list (a := 11) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 5, 7, 131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_131

private theorem prime_134837519 : Nat.Prime 134837519 := by
  apply prime_of_lucas_list (a := 11) (fuel := 28) (by decide +kernel)
    [2, 919, 73361] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_919
  · exact prime_73361

private theorem prime_686111819 : Nat.Prime 686111819 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 7, 7, 7, 53, 113, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_53
  · exact prime_113
  · exact prime_167

private theorem prime_3330490155499334197 : Nat.Prime 3330490155499334197 := by
  apply prime_of_lucas_list (a := 5) (fuel := 62) (by decide +kernel)
    [2, 2, 3, 3, 134837519, 686111819] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_134837519
  · exact prime_686111819

private theorem prime_1274890549522460819826132991 : Nat.Prime 1274890549522460819826132991 := by
  apply prime_of_lucas_list (a := 7) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 5, 7, 349, 1741, 3330490155499334197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_349
  · exact prime_1741
  · exact prime_3330490155499334197

private theorem prime_204517 : Nat.Prime 204517 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 3, 13, 19, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_19
  · exact prime_23

private theorem prime_175066553 : Nat.Prime 175066553 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 107, 204517] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_107
  · exact prime_204517

private theorem prime_3501331061 : Nat.Prime 3501331061 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 5, 175066553] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_175066553

private theorem prime_19913 : Nat.Prime 19913 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 19, 131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_131

private theorem prime_19069 : Nat.Prime 19069 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 7, 227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_227

private theorem prime_1487383 : Nat.Prime 1487383 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 13, 19069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_19069

private theorem prime_5331286382221 : Nat.Prime 5331286382221 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 2, 3, 3, 5, 19913, 1487383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_19913
  · exact prime_1487383

private theorem prime_1410858855774954112567566943 : Nat.Prime 1410858855774954112567566943 := by
  apply prime_of_lucas_list (a := 5) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 13, 17, 19, 3501331061, 5331286382221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_17
  · exact prime_19
  · exact prime_3501331061
  · exact prime_5331286382221

private theorem prime_3493210801 : Nat.Prime 3493210801 := by
  apply prime_of_lucas_list (a := 14) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 5, 19, 349, 439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_19
  · exact prime_349
  · exact prime_439

private theorem prime_478417 : Nat.Prime 478417 := by
  apply prime_of_lucas_list (a := 10) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 3, 9967] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_9967

private theorem prime_48091 : Nat.Prime 48091 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 3, 5, 7, 229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_229

private theorem prime_480911 : Nat.Prime 480911 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 5, 48091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_48091

private theorem prime_5582564012730169 : Nat.Prime 5582564012730169 := by
  apply prime_of_lucas_list (a := 7) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 3, 3, 337, 478417, 480911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_337
  · exact prime_478417
  · exact prime_480911

private theorem prime_1521083686710348372249718783 : Nat.Prime 1521083686710348372249718783 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 13, 3493210801, 5582564012730169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_3493210801
  · exact prime_5582564012730169

private theorem prime_26573 : Nat.Prime 26573 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 7, 13, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_73

private theorem prime_17093 : Nat.Prime 17093 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 4273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4273

private theorem prime_102559 : Nat.Prime 102559 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 17093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17093

private theorem prime_6737503 : Nat.Prime 6737503 := by
  apply prime_of_lucas_list (a := 13) (fuel := 23) (by decide +kernel)
    [2, 3, 491, 2287] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_491
  · exact prime_2287

private theorem prime_33988493353866277 : Nat.Prime 33988493353866277 := by
  apply prime_of_lucas_list (a := 2) (fuel := 55) (by decide +kernel)
    [2, 2, 3, 4099, 102559, 6737503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4099
  · exact prime_102559
  · exact prime_6737503

private theorem prime_233019468344210453310019 : Nat.Prime 233019468344210453310019 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 3, 43, 26573, 33988493353866277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_26573
  · exact prime_33988493353866277

private theorem prime_1620417382865639492317872127 : Nat.Prime 1620417382865639492317872127 := by
  apply prime_of_lucas_list (a := 6) (fuel := 91) (by decide +kernel)
    [2, 3, 19, 61, 233019468344210453310019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_61
  · exact prime_233019468344210453310019

private theorem prime_1399357 : Nat.Prime 1399357 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 7, 617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_617

private theorem prime_303361 : Nat.Prime 303361 := by
  apply prime_of_lucas_list (a := 23) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 79] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_79

private theorem prime_3640333 : Nat.Prime 3640333 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 303361] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_303361

private theorem prime_997451243 : Nat.Prime 997451243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 137, 3640333] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_137
  · exact prime_3640333

private theorem prime_10568299144762873 : Nat.Prime 10568299144762873 := by
  apply prime_of_lucas_list (a := 5) (fuel := 54) (by decide +kernel)
    [2, 2, 2, 3, 3, 31, 47, 101, 997451243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_47
  · exact prime_101
  · exact prime_997451243

private theorem prime_88732940317907638035967 : Nat.Prime 88732940317907638035967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 77) (by decide +kernel)
    [2, 3, 1399357, 10568299144762873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1399357
  · exact prime_10568299144762873

private theorem prime_1726565552705846820903845887 : Nat.Prime 1726565552705846820903845887 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 23, 47, 88732940317907638035967] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_23
  · exact prime_47
  · exact prime_88732940317907638035967

private theorem prime_4609321 : Nat.Prime 4609321 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 5, 71, 541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_71
  · exact prime_541

private theorem prime_228167647 : Nat.Prime 228167647 := by
  apply prime_of_lucas_list (a := 7) (fuel := 28) (by decide +kernel)
    [2, 3, 7, 827, 6569] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_827
  · exact prime_6569

private theorem prime_271063164637 : Nat.Prime 271063164637 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 2, 3, 3, 3, 11, 228167647] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_228167647

private theorem prime_1974047978606152618779037471 : Nat.Prime 1974047978606152618779037471 := by
  apply prime_of_lucas_list (a := 14) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 5, 7, 7, 23, 37, 421, 4609321, 271063164637] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_23
  · exact prime_37
  · exact prime_421
  · exact prime_4609321
  · exact prime_271063164637

private theorem prime_740303 : Nat.Prime 740303 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 89, 4159] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_89
  · exact prime_4159

private theorem prime_74149 : Nat.Prime 74149 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 37, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_167

private theorem prime_8559167369 : Nat.Prime 8559167369 := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 47, 307, 74149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_307
  · exact prime_74149

private theorem prime_1977105853028269488041099263 : Nat.Prime 1977105853028269488041099263 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 431, 4219, 9533, 740303, 8559167369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_431
  · exact prime_4219
  · exact prime_9533
  · exact prime_740303
  · exact prime_8559167369

private theorem prime_64679 : Nat.Prime 64679 := by
  apply prime_of_lucas_list (a := 17) (fuel := 16) (by decide +kernel)
    [2, 73, 443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_73
  · exact prime_443

private theorem prime_16529 : Nat.Prime 16529 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 1033] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1033

private theorem prime_132233 : Nat.Prime 132233 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 16529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_16529

private theorem prime_4259243707087 : Nat.Prime 4259243707087 := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide +kernel)
    [2, 3, 83, 64679, 132233] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_64679
  · exact prime_132233

private theorem prime_71767645879 : Nat.Prime 71767645879 := by
  apply prime_of_lucas_list (a := 3) (fuel := 37) (by decide +kernel)
    [2, 3, 53, 163, 607, 2281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_163
  · exact prime_607
  · exact prime_2281

private theorem prime_77365522257563 : Nat.Prime 77365522257563 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 7, 7, 11, 71767645879] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_11
  · exact prime_71767645879

private theorem prime_1977111682926146648054693887 : Nat.Prime 1977111682926146648054693887 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 4259243707087, 77365522257563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4259243707087
  · exact prime_77365522257563

private theorem prime_77983 : Nat.Prime 77983 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 41, 317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_317

private theorem prime_19373 : Nat.Prime 19373 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 29, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_167

private theorem prime_253863793 : Nat.Prime 253863793 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 7, 13, 19373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_19373

private theorem prime_222659 : Nat.Prime 222659 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 163, 683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_163
  · exact prime_683

private theorem prime_46586497253 : Nat.Prime 46586497253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 2, 19, 2753, 222659] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_2753
  · exact prime_222659

private theorem prime_2296466466119883793499954431 : Nat.Prime 2296466466119883793499954431 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 5, 83, 77983, 253863793, 46586497253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_83
  · exact prime_77983
  · exact prime_253863793
  · exact prime_46586497253

private theorem prime_44641 : Nat.Prime 44641 := by
  apply prime_of_lucas_list (a := 19) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 5, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_31

private theorem prime_3481999 : Nat.Prime 3481999 := by
  apply prime_of_lucas_list (a := 11) (fuel := 22) (by decide +kernel)
    [2, 3, 13, 44641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_44641

private theorem prime_83567977 : Nat.Prime 83567977 := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 3, 3481999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3481999

private theorem prime_87221 : Nat.Prime 87221 := by
  apply prime_of_lucas_list (a := 10) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 7, 7, 89] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_89

private theorem prime_353711 : Nat.Prime 353711 := by
  apply prime_of_lucas_list (a := 13) (fuel := 19) (by decide +kernel)
    [2, 5, 7, 31, 163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_31
  · exact prime_163

private theorem prime_31776557944931 : Nat.Prime 31776557944931 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 5, 103, 87221, 353711] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_103
  · exact prime_87221
  · exact prime_353711

private theorem prime_2340480382512390936308744191 : Nat.Prime 2340480382512390936308744191 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 5, 7, 1399, 83567977, 31776557944931] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1399
  · exact prime_83567977
  · exact prime_31776557944931

private theorem prime_14489 : Nat.Prime 14489 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 1811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1811

private theorem prime_37802867 : Nat.Prime 37802867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 17, 383, 2903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_383
  · exact prime_2903

private theorem prime_13145417759113 : Nat.Prime 13145417759113 := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 3, 14489, 37802867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_14489
  · exact prime_37802867

private theorem prime_41011 : Nat.Prime 41011 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 5, 1367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1367

private theorem prime_65863667 : Nat.Prime 65863667 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 11, 73, 41011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_73
  · exact prime_41011

private theorem prime_30559951123997 : Nat.Prime 30559951123997 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 2, 7, 73, 227, 65863667] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_73
  · exact prime_227
  · exact prime_65863667

private theorem prime_2410339945338092696038407967 : Nat.Prime 2410339945338092696038407967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 13145417759113, 30559951123997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13145417759113
  · exact prime_30559951123997

private theorem prime_154412939 : Nat.Prime 154412939 := by
  apply prime_of_lucas_list (a := 6) (fuel := 28) (by decide +kernel)
    [2, 17, 23, 379, 521] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_23
  · exact prime_379
  · exact prime_521

private theorem prime_390101 : Nat.Prime 390101 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 5, 5, 47, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_47
  · exact prime_83

private theorem prime_4557277692503 : Nat.Prime 4557277692503 := by
  apply prime_of_lucas_list (a := 5) (fuel := 43) (by decide +kernel)
    [2, 19, 29, 10601, 390101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29
  · exact prime_10601
  · exact prime_390101

private theorem prime_14993443608334871 : Nat.Prime 14993443608334871 := by
  apply prime_of_lucas_list (a := 7) (fuel := 54) (by decide +kernel)
    [2, 5, 7, 47, 4557277692503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_47
  · exact prime_4557277692503

private theorem prime_2569851679556065083298414591 : Nat.Prime 2569851679556065083298414591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 5, 37, 154412939, 14993443608334871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_154412939
  · exact prime_14993443608334871

private theorem prime_353687 : Nat.Prime 353687 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 89, 1987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_89
  · exact prime_1987

private theorem prime_2122123 : Nat.Prime 2122123 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 3, 353687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_353687

private theorem prime_6782305109 : Nat.Prime 6782305109 := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide +kernel)
    [2, 2, 17, 47, 2122123] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_47
  · exact prime_2122123

private theorem prime_10163 : Nat.Prime 10163 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 5081] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5081

private theorem prime_46471 : Nat.Prime 46471 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 5, 1549] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1549

private theorem prime_18288755549653 : Nat.Prime 18288755549653 := by
  apply prime_of_lucas_list (a := 5) (fuel := 45) (by decide +kernel)
    [2, 2, 3, 7, 461, 10163, 46471] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_461
  · exact prime_10163
  · exact prime_46471

private theorem prime_2569859066738067398708953087 : Nat.Prime 2569859066738067398708953087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 1151, 6782305109, 18288755549653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1151
  · exact prime_6782305109
  · exact prime_18288755549653

private theorem prime_3563099 : Nat.Prime 3563099 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 7, 11, 17, 1361] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_17
  · exact prime_1361

private theorem prime_28504793 : Nat.Prime 28504793 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 3563099] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3563099

private theorem prime_1675339 : Nat.Prime 1675339 := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide +kernel)
    [2, 3, 7, 113, 353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_113
  · exact prime_353

private theorem prime_10571389091 : Nat.Prime 10571389091 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 5, 631, 1675339] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_631
  · exact prime_1675339

private theorem prime_1749369897396561408001223 : Nat.Prime 1749369897396561408001223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 81) (by decide +kernel)
    [2, 7, 29, 79, 181, 28504793, 10571389091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29
  · exact prime_79
  · exact prime_181
  · exact prime_28504793
  · exact prime_10571389091

private theorem prime_2718520820554256428033900543 : Nat.Prime 2718520820554256428033900543 := by
  apply prime_of_lucas_list (a := 5) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 37, 1749369897396561408001223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_1749369897396561408001223

private theorem prime_29527 : Nat.Prime 29527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 7, 19, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_37

private theorem prime_1484827 : Nat.Prime 1484827 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 7, 35353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_35353

private theorem prime_264299207 : Nat.Prime 264299207 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 89, 1484827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_89
  · exact prime_1484827

private theorem prime_843365554576651 : Nat.Prime 843365554576651 := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide +kernel)
    [2, 3, 3, 5, 5, 7, 1013, 264299207] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_1013
  · exact prime_264299207

private theorem prime_36855041000377465633961 : Nat.Prime 36855041000377465633961 := by
  apply prime_of_lucas_list (a := 3) (fuel := 75) (by decide +kernel)
    [2, 2, 2, 5, 37, 29527, 843365554576651] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_29527
  · exact prime_843365554576651

private theorem prime_2875798849259453643417976831 : Nat.Prime 2875798849259453643417976831 := by
  apply prime_of_lucas_list (a := 6) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 3, 5, 17, 17, 36855041000377465633961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_17
  · exact prime_36855041000377465633961

private theorem prime_17579129653 : Nat.Prime 17579129653 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 7, 7, 347, 3191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_347
  · exact prime_3191

private theorem prime_133241 : Nat.Prime 133241 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 5, 3331] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_3331

private theorem prime_91079 : Nat.Prime 91079 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 13, 31, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_31
  · exact prime_113

private theorem prime_182159 : Nat.Prime 182159 := by
  apply prime_of_lucas_list (a := 19) (fuel := 18) (by decide +kernel)
    [2, 91079] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_91079

private theorem prime_1457273 : Nat.Prime 1457273 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 182159] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_182159

private theorem prime_10096762613237 : Nat.Prime 10096762613237 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 2, 13, 133241, 1457273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_133241
  · exact prime_1457273

private theorem prime_2961636502009309305741674047 : Nat.Prime 2961636502009309305741674047 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 3, 3, 103, 17579129653, 10096762613237] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_103
  · exact prime_17579129653
  · exact prime_10096762613237

private theorem prime_1201513 : Nat.Prime 1201513 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 3, 13, 3851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_3851

private theorem prime_285673 : Nat.Prime 285673 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 11903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11903

private theorem prime_2596883 : Nat.Prime 2596883 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 19, 37, 1847] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_37
  · exact prime_1847

private theorem prime_5193767 : Nat.Prime 5193767 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2596883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2596883

private theorem prime_6172271040794561 : Nat.Prime 6172271040794561 := by
  apply prime_of_lucas_list (a := 3) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 13, 285673, 5193767] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_285673
  · exact prime_5193767

private theorem prime_3157641349484942977757726713 : Nat.Prime 3157641349484942977757726713 := by
  apply prime_of_lucas_list (a := 5) (fuel := 92) (by decide +kernel)
    [2, 2, 2, 3, 113, 157, 1201513, 6172271040794561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_113
  · exact prime_157
  · exact prime_1201513
  · exact prime_6172271040794561

private theorem prime_329761 : Nat.Prime 329761 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 5, 229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_229

private theorem prime_3650501 : Nat.Prime 3650501 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 5, 5, 5, 7, 7, 149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_149

private theorem prime_2124591583 : Nat.Prime 2124591583 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 3, 97, 3650501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_97
  · exact prime_3650501

private theorem prime_90137922500359 : Nat.Prime 90137922500359 := by
  apply prime_of_lucas_list (a := 3) (fuel := 47) (by decide +kernel)
    [2, 3, 3, 2357, 2124591583] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2357
  · exact prime_2124591583

private theorem prime_66882338495266379 : Nat.Prime 66882338495266379 := by
  apply prime_of_lucas_list (a := 2) (fuel := 56) (by decide +kernel)
    [2, 7, 53, 90137922500359] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_53
  · exact prime_90137922500359

private theorem prime_3218160530315570087060307967 : Nat.Prime 3218160530315570087060307967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 83, 293, 329761, 66882338495266379] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_293
  · exact prime_329761
  · exact prime_66882338495266379

private theorem prime_66431 : Nat.Prime 66431 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 5, 7, 13, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_73

private theorem prime_15352868411 : Nat.Prime 15352868411 := by
  apply prime_of_lucas_list (a := 10) (fuel := 34) (by decide +kernel)
    [2, 5, 11, 11, 191, 66431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_11
  · exact prime_191
  · exact prime_66431

private theorem prime_111422807 : Nat.Prime 111422807 := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide +kernel)
    [2, 11, 47, 197, 547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_47
  · exact prime_197
  · exact prime_547

private theorem prime_708649052521 : Nat.Prime 708649052521 := by
  apply prime_of_lucas_list (a := 13) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 3, 5, 53, 111422807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_53
  · exact prime_111422807

private theorem prime_7086490525211 : Nat.Prime 7086490525211 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 5, 708649052521] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_708649052521

private theorem prime_3340314861364495488520454143 : Nat.Prime 3340314861364495488520454143 := by
  apply prime_of_lucas_list (a := 7) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 17, 43, 15352868411, 7086490525211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_43
  · exact prime_15352868411
  · exact prime_7086490525211

private theorem prime_40509811 : Nat.Prime 40509811 := by
  apply prime_of_lucas_list (a := 10) (fuel := 26) (by decide +kernel)
    [2, 3, 3, 5, 11, 17, 29, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_17
  · exact prime_29
  · exact prime_83

private theorem prime_1620392441 : Nat.Prime 1620392441 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 5, 40509811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_40509811

private theorem prime_21589 : Nat.Prime 21589 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 7, 257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_257

private theorem prime_30649 : Nat.Prime 30649 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 1277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1277

private theorem prime_2151787460773 : Nat.Prime 2151787460773 := by
  apply prime_of_lucas_list (a := 5) (fuel := 41) (by decide +kernel)
    [2, 2, 3, 271, 21589, 30649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_271
  · exact prime_21589
  · exact prime_30649

private theorem prime_3849549394194317209723584223 : Nat.Prime 3849549394194317209723584223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 97, 271, 1620392441, 2151787460773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_97
  · exact prime_271
  · exact prime_1620392441
  · exact prime_2151787460773

private theorem prime_70019 : Nat.Prime 70019 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 13, 2693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_2693

private theorem prime_123289 : Nat.Prime 123289 := by
  apply prime_of_lucas_list (a := 14) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 3, 11, 467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_467

private theorem prime_1763651 : Nat.Prime 1763651 := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide +kernel)
    [2, 5, 5, 7, 5039] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_5039

private theorem prime_30689 : Nat.Prime 30689 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 7, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_137

private theorem prime_43286834501 : Nat.Prime 43286834501 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 5, 5, 5, 7, 13, 31, 30689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_31
  · exact prime_30689

private theorem prime_3954212102525006900071434847 : Nat.Prime 3954212102525006900071434847 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 70019, 123289, 1763651, 43286834501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_70019
  · exact prime_123289
  · exact prime_1763651
  · exact prime_43286834501

private theorem prime_253733 : Nat.Prime 253733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 229, 277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_229
  · exact prime_277

private theorem prime_615048793 : Nat.Prime 615048793 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 3, 101, 253733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_101
  · exact prime_253733

private theorem prime_1157381 : Nat.Prime 1157381 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 5, 7, 7, 1181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_1181

private theorem prime_51981719 : Nat.Prime 51981719 := by
  apply prime_of_lucas_list (a := 11) (fuel := 26) (by decide +kernel)
    [2, 47, 97, 5701] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_97
  · exact prime_5701

private theorem prime_1082927770522903 : Nat.Prime 1082927770522903 := by
  apply prime_of_lucas_list (a := 5) (fuel := 50) (by decide +kernel)
    [2, 3, 3, 1157381, 51981719] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1157381
  · exact prime_51981719

private theorem prime_4072250598668712155503167007 : Nat.Prime 4072250598668712155503167007 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 1019, 615048793, 1082927770522903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1019
  · exact prime_615048793
  · exact prime_1082927770522903

private theorem prime_14897 : Nat.Prime 14897 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 7, 7, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_19

private theorem prime_1702121 : Nat.Prime 1702121 := by
  apply prime_of_lucas_list (a := 12) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 5, 7, 6079] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_6079

private theorem prime_2566798469 : Nat.Prime 2566798469 := by
  apply prime_of_lucas_list (a := 10) (fuel := 32) (by decide +kernel)
    [2, 2, 13, 29, 1702121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_29
  · exact prime_1702121

private theorem prime_38366634885326569 : Nat.Prime 38366634885326569 := by
  apply prime_of_lucas_list (a := 7) (fuel := 56) (by decide +kernel)
    [2, 2, 2, 3, 3, 53, 3917, 2566798469] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_53
  · exact prime_3917
  · exact prime_2566798469

private theorem prime_534968703253960464895849 : Nat.Prime 534968703253960464895849 := by
  apply prime_of_lucas_list (a := 31) (fuel := 79) (by decide +kernel)
    [2, 2, 2, 3, 3, 13, 14897, 38366634885326569] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_14897
  · exact prime_38366634885326569

private theorem prime_4150287199844225286661996543 : Nat.Prime 4150287199844225286661996543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 431, 534968703253960464895849] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_431
  · exact prime_534968703253960464895849

private theorem prime_26293 : Nat.Prime 26293 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 7, 313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_313

private theorem prime_59123 : Nat.Prime 59123 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 7, 41, 103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_41
  · exact prime_103

private theorem prime_61007 : Nat.Prime 61007 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 11, 47, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_47
  · exact prime_59

private theorem prime_488057 : Nat.Prime 488057 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 61007] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_61007

private theorem prime_8785027 : Nat.Prime 8785027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 3, 488057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_488057

private theorem prime_60601 : Nat.Prime 60601 := by
  apply prime_of_lucas_list (a := 11) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 5, 5, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_101

private theorem prime_1090819 : Nat.Prime 1090819 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 60601] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_60601

private theorem prime_4363277 : Nat.Prime 4363277 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 1090819] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_1090819

private theorem prime_1151905129 : Nat.Prime 1151905129 := by
  apply prime_of_lucas_list (a := 13) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 3, 11, 4363277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_4363277

private theorem prime_465497812346360219 : Nat.Prime 465497812346360219 := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 23, 8785027, 1151905129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_8785027
  · exact prime_1151905129

private theorem prime_4341756857405345493048885247 : Nat.Prime 4341756857405345493048885247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 26293, 59123, 465497812346360219] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_26293
  · exact prime_59123
  · exact prime_465497812346360219

private theorem prime_23030411 : Nat.Prime 23030411 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 5, 13, 17, 17, 613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_17
  · exact prime_17
  · exact prime_613

private theorem prime_56598631 : Nat.Prime 56598631 := by
  apply prime_of_lucas_list (a := 15) (fuel := 26) (by decide +kernel)
    [2, 3, 5, 11, 23, 7457] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_23
  · exact prime_7457

private theorem prime_16607 : Nat.Prime 16607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 19, 19, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_19
  · exact prime_23

private theorem prime_4616747 : Nat.Prime 4616747 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 139, 16607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_139
  · exact prime_16607

private theorem prime_47450925667 : Nat.Prime 47450925667 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 3, 3, 571, 4616747] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_571
  · exact prime_4616747

private theorem prime_10742629729739847509 : Nat.Prime 10742629729739847509 := by
  apply prime_of_lucas_list (a := 2) (fuel := 64) (by decide +kernel)
    [2, 2, 56598631, 47450925667] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_56598631
  · exact prime_47450925667

private theorem prime_4453329202141097001772731583 : Nat.Prime 4453329202141097001772731583 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 23030411, 10742629729739847509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_23030411
  · exact prime_10742629729739847509

private theorem prime_17669 : Nat.Prime 17669 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 7, 631] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_631

private theorem prime_35339 : Nat.Prime 35339 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 17669] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_17669

private theorem prime_403001 : Nat.Prime 403001 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 5, 5, 5, 13, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_13
  · exact prime_31

private theorem prime_2418007 : Nat.Prime 2418007 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 3, 403001] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_403001

private theorem prime_11616105629 : Nat.Prime 11616105629 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 1201, 2418007] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_1201
  · exact prime_2418007

private theorem prime_24439 : Nat.Prime 24439 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 3, 4073] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4073

private theorem prime_18104460079 : Nat.Prime 18104460079 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 3, 311, 397, 24439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_311
  · exact prime_397
  · exact prime_24439

private theorem prime_4592919791585845062164463883 : Nat.Prime 4592919791585845062164463883 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 103, 35339, 11616105629, 18104460079] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103
  · exact prime_35339
  · exact prime_11616105629
  · exact prime_18104460079

private theorem prime_20792773 : Nat.Prime 20792773 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 3, 7, 11, 13, 577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_577

private theorem prime_83171093 : Nat.Prime 83171093 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 20792773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_20792773

private theorem prime_517606980176201 : Nat.Prime 517606980176201 := by
  apply prime_of_lucas_list (a := 6) (fuel := 49) (by decide +kernel)
    [2, 2, 2, 5, 5, 29, 29, 37, 83171093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_29
  · exact prime_29
  · exact prime_37
  · exact prime_83171093

private theorem prime_4592932934095708512038187007 : Nat.Prime 4592932934095708512038187007 := by
  apply prime_of_lucas_list (a := 21) (fuel := 92) (by decide +kernel)
    [2, 3, 23, 61, 461, 907, 2521, 517606980176201] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_61
  · exact prime_461
  · exact prime_907
  · exact prime_2521
  · exact prime_517606980176201

private theorem prime_11909 : Nat.Prime 11909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 13, 229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_229

private theorem prime_23819 : Nat.Prime 23819 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 11909] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11909

private theorem prime_47639 : Nat.Prime 47639 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 23819] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_23819

private theorem prime_1524449 : Nat.Prime 1524449 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 2, 47639] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_47639

private theorem prime_12195593 : Nat.Prime 12195593 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 1524449] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1524449

private theorem prime_4268457551 : Nat.Prime 4268457551 := by
  apply prime_of_lucas_list (a := 7) (fuel := 32) (by decide +kernel)
    [2, 5, 5, 7, 12195593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_12195593

private theorem prime_8536915103 : Nat.Prime 8536915103 := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide +kernel)
    [2, 4268457551] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_4268457551

private theorem prime_2230042684897 : Nat.Prime 2230042684897 := by
  apply prime_of_lucas_list (a := 7) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 13, 3319, 179461] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_3319
  · exact prime_179461

private theorem prime_62441195177117 : Nat.Prime 62441195177117 := by
  apply prime_of_lucas_list (a := 3) (fuel := 46) (by decide +kernel)
    [2, 2, 7, 2230042684897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_2230042684897

private theorem prime_5139718066356838258907807743 : Nat.Prime 5139718066356838258907807743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 1607, 8536915103, 62441195177117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1607
  · exact prime_8536915103
  · exact prime_62441195177117

private theorem prime_433351 : Nat.Prime 433351 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 5, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_107

private theorem prime_1165303 : Nat.Prime 1165303 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 41, 1579] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_41
  · exact prime_1579

private theorem prime_57793 : Nat.Prime 57793 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 7, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43

private theorem prime_44773 : Nat.Prime 44773 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 7, 13, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_41

private theorem prime_1880467 : Nat.Prime 1880467 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 7, 44773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_44773

private theorem prime_19562009279581 : Nat.Prime 19562009279581 := by
  apply prime_of_lucas_list (a := 10) (fuel := 45) (by decide +kernel)
    [2, 2, 3, 3, 5, 57793, 1880467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_57793
  · exact prime_1880467

private theorem prime_5275132652562606864585457663 : Nat.Prime 5275132652562606864585457663 := by
  apply prime_of_lucas_list (a := 5) (fuel := 93) (by decide +kernel)
    [2, 3, 89, 433351, 1165303, 19562009279581] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89
  · exact prime_433351
  · exact prime_1165303
  · exact prime_19562009279581

private theorem prime_76283 : Nat.Prime 76283 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 43, 887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_887

private theorem prime_9611659 : Nat.Prime 9611659 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 3, 7, 76283] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_76283

private theorem prime_38446637 : Nat.Prime 38446637 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 9611659] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_9611659

private theorem prime_242617 : Nat.Prime 242617 := by
  apply prime_of_lucas_list (a := 10) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 3, 11, 919] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_919

private theorem prime_1455703 : Nat.Prime 1455703 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 3, 242617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_242617

private theorem prime_2669759303 : Nat.Prime 2669759303 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 7, 131, 1455703] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_131
  · exact prime_1455703

private theorem prime_36655795230191 : Nat.Prime 36655795230191 := by
  apply prime_of_lucas_list (a := 7) (fuel := 46) (by decide +kernel)
    [2, 5, 1373, 2669759303] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1373
  · exact prime_2669759303

private theorem prime_5437057196849327395468192003 : Nat.Prime 5437057196849327395468192003 := by
  apply prime_of_lucas_list (a := 2) (fuel := 93) (by decide +kernel)
    [2, 3, 61, 83, 127, 38446637, 36655795230191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_83
  · exact prime_127
  · exact prime_38446637
  · exact prime_36655795230191

private theorem prime_27541 : Nat.Prime 27541 := by
  apply prime_of_lucas_list (a := 19) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 5, 17] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_17

private theorem prime_180448633 : Nat.Prime 180448633 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 13, 27541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_27541

private theorem prime_24251 : Nat.Prime 24251 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 5, 5, 5, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_97

private theorem prime_93141931247 : Nat.Prime 93141931247 := by
  apply prime_of_lucas_list (a := 7) (fuel := 37) (by decide +kernel)
    [2, 7, 13, 47, 449, 24251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_47
  · exact prime_449
  · exact prime_24251

private theorem prime_6315282701910668628199473151 : Nat.Prime 6315282701910668628199473151 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 5, 7, 449, 797, 180448633, 93141931247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_449
  · exact prime_797
  · exact prime_180448633
  · exact prime_93141931247

private theorem prime_32533 : Nat.Prime 32533 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 2711] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2711

private theorem prime_21666979 : Nat.Prime 21666979 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 3, 3, 37, 32533] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_37
  · exact prime_32533

private theorem prime_260003749 : Nat.Prime 260003749 := by
  apply prime_of_lucas_list (a := 6) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 21666979] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_21666979

private theorem prime_67080967243 : Nat.Prime 67080967243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 3, 43, 260003749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_260003749

private theorem prime_14611264492534514537 : Nat.Prime 14611264492534514537 := by
  apply prime_of_lucas_list (a := 3) (fuel := 64) (by decide +kernel)
    [2, 2, 2, 149, 359, 509, 67080967243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_149
  · exact prime_359
  · exact prime_509
  · exact prime_67080967243

private theorem prime_22179899499667393067167 : Nat.Prime 22179899499667393067167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 75) (by decide +kernel)
    [2, 3, 11, 23, 14611264492534514537] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_23
  · exact prime_14611264492534514537

private theorem prime_6315282784540296828014459911 : Nat.Prime 6315282784540296828014459911 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 9491, 22179899499667393067167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_9491
  · exact prime_22179899499667393067167

private theorem prime_56237 : Nat.Prime 56237 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 17, 827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_827

private theorem prime_15797 : Nat.Prime 15797 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 11, 359] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_359

private theorem prime_217739655577 : Nat.Prime 217739655577 := by
  apply prime_of_lucas_list (a := 7) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 3, 89, 239, 15797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_89
  · exact prime_239
  · exact prime_15797

private theorem prime_18990564388569212649121 : Nat.Prime 18990564388569212649121 := by
  apply prime_of_lucas_list (a := 17) (fuel := 75) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 3, 5, 359, 56237, 217739655577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_359
  · exact prime_56237
  · exact prime_217739655577

private theorem prime_6481669531462557969271488511 : Nat.Prime 6481669531462557969271488511 := by
  apply prime_of_lucas_list (a := 6) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 31, 367, 18990564388569212649121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_367
  · exact prime_18990564388569212649121

private theorem prime_243953 : Nat.Prime 243953 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 79, 193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_79
  · exact prime_193

private theorem prime_1463719 : Nat.Prime 1463719 := by
  apply prime_of_lucas_list (a := 11) (fuel := 21) (by decide +kernel)
    [2, 3, 243953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_243953

private theorem prime_295199 : Nat.Prime 295199 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 103, 1433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_1433

private theorem prime_23025523 : Nat.Prime 23025523 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 3, 13, 295199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_295199

private theorem prime_268385496089 : Nat.Prime 268385496089 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 31, 47, 23025523] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_47
  · exact prime_23025523

private theorem prime_7038924141202218448739 : Nat.Prime 7038924141202218448739 := by
  apply prime_of_lucas_list (a := 2) (fuel := 73) (by decide +kernel)
    [2, 17, 17, 31, 1463719, 268385496089] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_17
  · exact prime_31
  · exact prime_1463719
  · exact prime_268385496089

private theorem prime_6680628824566743125261287423 : Nat.Prime 6680628824566743125261287423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 317, 499, 7038924141202218448739] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_317
  · exact prime_499
  · exact prime_7038924141202218448739

private theorem prime_166363 : Nat.Prime 166363 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 7, 17, 233] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_233

private theorem prime_51133 : Nat.Prime 51133 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 4261] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4261

private theorem prime_15544433 : Nat.Prime 15544433 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 19, 51133] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_51133

private theorem prime_112429 : Nat.Prime 112429 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_347

private theorem prime_33503843 : Nat.Prime 33503843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 149, 112429] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_149
  · exact prime_112429

private theorem prime_5450137148497 : Nat.Prime 5450137148497 := by
  apply prime_of_lucas_list (a := 5) (fuel := 43) (by decide +kernel)
    [2, 2, 2, 2, 3, 3389, 33503843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3389
  · exact prime_33503843

private theorem prime_6680629722488909273407422463 : Nat.Prime 6680629722488909273407422463 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 79, 166363, 15544433, 5450137148497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_166363
  · exact prime_15544433
  · exact prime_5450137148497

private theorem prime_742909 : Nat.Prime 742909 := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 61909] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_61909

private theorem prime_12956747 : Nat.Prime 12956747 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 11, 19, 139, 223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_19
  · exact prime_139
  · exact prime_223

private theorem prime_365772541 : Nat.Prime 365772541 := by
  apply prime_of_lucas_list (a := 11) (fuel := 29) (by decide +kernel)
    [2, 2, 3, 5, 7, 229, 3803] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_229
  · exact prime_3803

private theorem prime_4075731155024349221 : Nat.Prime 4075731155024349221 := by
  apply prime_of_lucas_list (a := 2) (fuel := 62) (by decide +kernel)
    [2, 2, 5, 43, 12956747, 365772541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_12956747
  · exact prime_365772541

private theorem prime_7067112430416395252159356927 : Nat.Prime 7067112430416395252159356927 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 389, 742909, 4075731155024349221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_389
  · exact prime_742909
  · exact prime_4075731155024349221

private theorem prime_1820419 : Nat.Prime 1820419 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 127, 2389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_127
  · exact prime_2389

private theorem prime_8152016699 : Nat.Prime 8152016699 := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide +kernel)
    [2, 7, 17, 61, 487, 1153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_61
  · exact prime_487
  · exact prime_1153

private theorem prime_38477257954745633 : Nat.Prime 38477257954745633 := by
  apply prime_of_lucas_list (a := 3) (fuel := 56) (by decide +kernel)
    [2, 2, 2, 2, 2, 11, 11, 23, 53, 8152016699] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_23
  · exact prime_53
  · exact prime_8152016699

private theorem prime_76954515909491267 : Nat.Prime 76954515909491267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 57) (by decide +kernel)
    [2, 38477257954745633] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_38477257954745633

private theorem prime_7335364456235762850772072027 : Nat.Prime 7335364456235762850772072027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 2909, 1820419, 76954515909491267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2909
  · exact prime_1820419
  · exact prime_76954515909491267

private theorem prime_2329399 : Nat.Prime 2329399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 4793] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_4793

private theorem prime_3685477 : Nat.Prime 3685477 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 197, 1559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_197
  · exact prime_1559

private theorem prime_50273 : Nat.Prime 50273 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 1571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1571

private theorem prime_100547 : Nat.Prime 100547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 50273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_50273

private theorem prime_5630633 : Nat.Prime 5630633 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 7, 100547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_100547

private theorem prime_11261267 : Nat.Prime 11261267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 5630633] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5630633

private theorem prime_189752358454509349 : Nat.Prime 189752358454509349 := by
  apply prime_of_lucas_list (a := 2) (fuel := 58) (by decide +kernel)
    [2, 2, 3, 3, 127, 3685477, 11261267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_127
  · exact prime_3685477
  · exact prime_11261267

private theorem prime_26944834900540327559 : Nat.Prime 26944834900540327559 := by
  apply prime_of_lucas_list (a := 17) (fuel := 65) (by decide +kernel)
    [2, 71, 189752358454509349] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_189752358454509349

private theorem prime_7908424205532951047926487167 : Nat.Prime 7908424205532951047926487167 := by
  apply prime_of_lucas_list (a := 6) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 7, 2329399, 26944834900540327559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_2329399
  · exact prime_26944834900540327559

private theorem prime_167099 : Nat.Prime 167099 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 29, 43, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_43
  · exact prime_67

private theorem prime_1385843 : Nat.Prime 1385843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 23, 47, 641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_47
  · exact prime_641

private theorem prime_675247 : Nat.Prime 675247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 11, 13, 787] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_787

private theorem prime_59614964681521 : Nat.Prime 59614964681521 := by
  apply prime_of_lucas_list (a := 11) (fuel := 46) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 19, 19, 1019, 675247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_19
  · exact prime_1019
  · exact prime_675247

private theorem prime_8365960284863327706791542783 : Nat.Prime 8365960284863327706791542783 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 101, 167099, 1385843, 59614964681521] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101
  · exact prime_167099
  · exact prime_1385843
  · exact prime_59614964681521

private theorem prime_1711891 : Nat.Prime 1711891 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 5, 23, 827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_827

private theorem prime_17118911 : Nat.Prime 17118911 := by
  apply prime_of_lucas_list (a := 19) (fuel := 25) (by decide +kernel)
    [2, 5, 1711891] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1711891

private theorem prime_63708649 : Nat.Prime 63708649 := by
  apply prime_of_lucas_list (a := 17) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 1283, 2069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1283
  · exact prime_2069

private theorem prime_189239 : Nat.Prime 189239 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 7, 7, 1931] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_1931

private theorem prime_36785033777 : Nat.Prime 36785033777 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 2, 12149, 189239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_12149
  · exact prime_189239

private theorem prime_8424904439513908446485637631 : Nat.Prime 8424904439513908446485637631 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 7, 17118911, 63708649, 36785033777] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17118911
  · exact prime_63708649
  · exact prime_36785033777

private theorem prime_30697 : Nat.Prime 30697 := by
  apply prime_of_lucas_list (a := 10) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 1279] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1279

private theorem prime_148153 : Nat.Prime 148153 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 3, 6173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_6173

private theorem prime_221071 : Nat.Prime 221071 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 7369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7369

private theorem prime_26361701 : Nat.Prime 26361701 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 5, 5, 239, 1103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_239
  · exact prime_1103

private theorem prime_217536756653 : Nat.Prime 217536756653 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 2, 2063, 26361701] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2063
  · exact prime_26361701

private theorem prime_9185865868757036980203634687 : Nat.Prime 9185865868757036980203634687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 7, 30697, 148153, 221071, 217536756653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_30697
  · exact prime_148153
  · exact prime_221071
  · exact prime_217536756653

private theorem prime_40201937 : Nat.Prime 40201937 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 331, 7591] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_331
  · exact prime_7591

private theorem prime_8948917 : Nat.Prime 8948917 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 3, 3, 331, 751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_331
  · exact prime_751

private theorem prime_140927544917 : Nat.Prime 140927544917 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 2, 31, 127, 8948917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_127
  · exact prime_8948917

private theorem prime_9641358814074155126566682623 : Nat.Prime 9641358814074155126566682623 := by
  apply prime_of_lucas_list (a := 5) (fuel := 93) (by decide +kernel)
    [2, 3, 17, 23, 421, 1723, 40201937, 140927544917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_23
  · exact prime_421
  · exact prime_1723
  · exact prime_40201937
  · exact prime_140927544917

private theorem prime_40867367 : Nat.Prime 40867367 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 19, 19, 23, 23, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_19
  · exact prime_23
  · exact prime_23
  · exact prime_107

private theorem prime_2264052131801 : Nat.Prime 2264052131801 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 5, 5, 277, 40867367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_277
  · exact prime_40867367

private theorem prime_854646883 : Nat.Prime 854646883 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 3, 17, 131, 167, 383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_131
  · exact prime_167
  · exact prime_383

private theorem prime_20438025560063 : Nat.Prime 20438025560063 := by
  apply prime_of_lucas_list (a := 5) (fuel := 45) (by decide +kernel)
    [2, 11, 1087, 854646883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1087
  · exact prime_854646883

private theorem prime_9717278621203432044751327231 : Nat.Prime 9717278621203432044751327231 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 7, 2264052131801, 20438025560063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_2264052131801
  · exact prime_20438025560063

private theorem prime_90403 : Nat.Prime 90403 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 13, 19, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_19
  · exact prime_61

private theorem prime_26347 : Nat.Prime 26347 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 4391] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4391

private theorem prime_3887394463 : Nat.Prime 3887394463 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 3, 3, 7, 1171, 26347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_1171
  · exact prime_26347

private theorem prime_93297467113 : Nat.Prime 93297467113 := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide +kernel)
    [2, 2, 2, 3, 3887394463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3887394463

private theorem prime_61576328294581 : Nat.Prime 61576328294581 := by
  apply prime_of_lucas_list (a := 6) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 5, 11, 93297467113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_93297467113

private theorem prime_24014768034886591 : Nat.Prime 24014768034886591 := by
  apply prime_of_lucas_list (a := 7) (fuel := 55) (by decide +kernel)
    [2, 3, 5, 13, 61576328294581] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_61576328294581

private theorem prime_10279436267585226001205952511 : Nat.Prime 10279436267585226001205952511 := by
  apply prime_of_lucas_list (a := 13) (fuel := 94) (by decide +kernel)
    [2, 3, 5, 7, 7, 3221, 90403, 24014768034886591] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_3221
  · exact prime_90403
  · exact prime_24014768034886591

private theorem prime_288839 : Nat.Prime 288839 := by
  apply prime_of_lucas_list (a := 11) (fuel := 19) (by decide +kernel)
    [2, 11, 19, 691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_19
  · exact prime_691

private theorem prime_3466069 : Nat.Prime 3466069 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 288839] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_288839

private theorem prime_2510623 : Nat.Prime 2510623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 3, 3, 19, 2447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_2447

private theorem prime_15922371067 : Nat.Prime 15922371067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 3, 7, 151, 2510623] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_151
  · exact prime_2510623

private theorem prime_3152629471267 : Nat.Prime 3152629471267 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 3, 3, 11, 15922371067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_15922371067

private theorem prime_10669620096798090476292225013 : Nat.Prime 10669620096798090476292225013 := by
  apply prime_of_lucas_list (a := 2) (fuel := 94) (by decide +kernel)
    [2, 2, 3, 293, 331, 839, 3466069, 3152629471267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_293
  · exact prime_331
  · exact prime_839
  · exact prime_3466069
  · exact prime_3152629471267

private theorem prime_166289 : Nat.Prime 166289 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 19, 547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_547

private theorem prime_42166147 : Nat.Prime 42166147 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 3, 11, 151, 4231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_151
  · exact prime_4231

private theorem prime_1125254747 : Nat.Prime 1125254747 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 7, 11, 11, 19, 34961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_11
  · exact prime_19
  · exact prime_34961

private theorem prime_4363737908867 : Nat.Prime 4363737908867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 7, 277, 1125254747] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_277
  · exact prime_1125254747

private theorem prime_11198688999814478920450286527 : Nat.Prime 11198688999814478920450286527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 61, 166289, 42166147, 4363737908867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_166289
  · exact prime_42166147
  · exact prime_4363737908867

private theorem prime_152959 : Nat.Prime 152959 := by
  apply prime_of_lucas_list (a := 15) (fuel := 18) (by decide +kernel)
    [2, 3, 13, 37, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_37
  · exact prime_53

private theorem prime_29629 : Nat.Prime 29629 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 823] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_823

private theorem prime_1007387 : Nat.Prime 1007387 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 17, 29629] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_29629

private theorem prime_5651441071 : Nat.Prime 5651441071 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 3, 5, 11, 17, 1007387] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_17
  · exact prime_1007387

private theorem prime_836413278509 : Nat.Prime 836413278509 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 2, 37, 5651441071] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_37
  · exact prime_5651441071

private theorem prime_40147837368433 : Nat.Prime 40147837368433 := by
  apply prime_of_lucas_list (a := 5) (fuel := 46) (by decide +kernel)
    [2, 2, 2, 2, 3, 836413278509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_836413278509

private theorem prime_10450806202334608788036553 : Nat.Prime 10450806202334608788036553 := by
  apply prime_of_lucas_list (a := 7) (fuel := 84) (by decide +kernel)
    [2, 2, 2, 3, 23, 3083, 152959, 40147837368433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_3083
  · exact prime_152959
  · exact prime_40147837368433

private theorem prime_1881145116420229581846579541 : Nat.Prime 1881145116420229581846579541 := by
  apply prime_of_lucas_list (a := 6) (fuel := 91) (by decide +kernel)
    [2, 2, 3, 3, 5, 10450806202334608788036553] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_10450806202334608788036553

private theorem prime_11286870698521377491079477247 : Nat.Prime 11286870698521377491079477247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 1881145116420229581846579541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1881145116420229581846579541

private theorem prime_14411 : Nat.Prime 14411 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 5, 11, 131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_131

private theorem prime_10733 : Nat.Prime 10733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 2683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2683

private theorem prime_64399 : Nat.Prime 64399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 10733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_10733

private theorem prime_55640737 : Nat.Prime 55640737 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 3, 64399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_64399

private theorem prime_77551 : Nat.Prime 77551 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 3, 5, 5, 11, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_11
  · exact prime_47

private theorem prime_1808489321 : Nat.Prime 1808489321 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 5, 11, 53, 77551] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_53
  · exact prime_77551

private theorem prime_1885151652039824576391101 : Nat.Prime 1885151652039824576391101 := by
  apply prime_of_lucas_list (a := 7) (fuel := 81) (by decide +kernel)
    [2, 2, 5, 5, 13, 14411, 55640737, 1808489321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_13
  · exact prime_14411
  · exact prime_55640737
  · exact prime_1808489321

private theorem prime_11503195380747009565138498303 : Nat.Prime 11503195380747009565138498303 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 3, 113, 1885151652039824576391101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_113
  · exact prime_1885151652039824576391101

private theorem prime_370451 : Nat.Prime 370451 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 5, 5, 31, 239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_31
  · exact prime_239

private theorem prime_69457 : Nat.Prime 69457 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 3, 1447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1447

private theorem prime_233716276043 : Nat.Prime 233716276043 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 251, 6703, 69457] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_251
  · exact prime_6703
  · exact prime_69457

private theorem prime_467432552087 : Nat.Prime 467432552087 := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide +kernel)
    [2, 233716276043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_233716276043

private theorem prime_26176222916873 : Nat.Prime 26176222916873 := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 7, 467432552087] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_467432552087

private theorem prime_7150820576431366141 : Nat.Prime 7150820576431366141 := by
  apply prime_of_lucas_list (a := 6) (fuel := 63) (by decide +kernel)
    [2, 2, 3, 5, 29, 157, 26176222916873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_157
  · exact prime_26176222916873

private theorem prime_12254406457921398660653907967 : Nat.Prime 12254406457921398660653907967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 257, 370451, 7150820576431366141] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_257
  · exact prime_370451
  · exact prime_7150820576431366141

private theorem prime_1524293 : Nat.Prime 1524293 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 7, 7, 7, 11, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_11
  · exact prime_101

private theorem prime_25445801 : Nat.Prime 25445801 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 5, 5, 47, 2707] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_47
  · exact prime_2707

private theorem prime_60142575628357 : Nat.Prime 60142575628357 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 13, 109, 139, 25445801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_109
  · exact prime_139
  · exact prime_25445801

private theorem prime_12343090231095052999771553791 : Nat.Prime 12343090231095052999771553791 := by
  apply prime_of_lucas_list (a := 6) (fuel := 94) (by decide +kernel)
    [2, 3, 5, 683, 6571, 1524293, 60142575628357] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_683
  · exact prime_6571
  · exact prime_1524293
  · exact prime_60142575628357

private theorem prime_146011 : Nat.Prime 146011 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 31, 157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_157

private theorem prime_253507981 : Nat.Prime 253507981 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 5, 11, 101, 3803] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_101
  · exact prime_3803

private theorem prime_6376566093501775571 : Nat.Prime 6376566093501775571 := by
  apply prime_of_lucas_list (a := 2) (fuel := 63) (by decide +kernel)
    [2, 5, 7, 23, 107, 146011, 253507981] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_107
  · exact prime_146011
  · exact prime_253507981

private theorem prime_5738909484151598013901 : Nat.Prime 5738909484151598013901 := by
  apply prime_of_lucas_list (a := 17) (fuel := 73) (by decide +kernel)
    [2, 2, 3, 3, 5, 5, 6376566093501775571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_6376566093501775571

private theorem prime_12531884473257320035015196671 : Nat.Prime 12531884473257320035015196671 := by
  apply prime_of_lucas_list (a := 6) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 5, 19, 1277, 5738909484151598013901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_1277
  · exact prime_5738909484151598013901

private theorem prime_24337 : Nat.Prime 24337 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 13, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_13

private theorem prime_268897 : Nat.Prime 268897 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 2801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2801

private theorem prime_11171 : Nat.Prime 11171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 5, 1117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1117

private theorem prime_737287 : Nat.Prime 737287 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 11, 11171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_11171

private theorem prime_173830155991 : Nat.Prime 173830155991 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 3, 5, 29, 271, 737287] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_271
  · exact prime_737287

private theorem prime_88155245612946384083461 : Nat.Prime 88155245612946384083461 := by
  apply prime_of_lucas_list (a := 2) (fuel := 77) (by decide +kernel)
    [2, 2, 3, 5, 17, 43, 43, 268897, 173830155991] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_43
  · exact prime_43
  · exact prime_268897
  · exact prime_173830155991

private theorem prime_12872605274893656896635142143 : Nat.Prime 12872605274893656896635142143 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 24337, 88155245612946384083461] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_24337
  · exact prime_88155245612946384083461

private theorem prime_73091 : Nat.Prime 73091 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 5, 7309] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7309

private theorem prime_59642257 : Nat.Prime 59642257 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 3, 17, 73091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_73091

private theorem prime_31307 : Nat.Prime 31307 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 11, 1423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1423

private theorem prime_58687 : Nat.Prime 58687 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 3, 9781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9781

private theorem prime_957362092253335987 : Nat.Prime 957362092253335987 := by
  apply prime_of_lucas_list (a := 3) (fuel := 60) (by decide +kernel)
    [2, 3, 7, 1481, 8377, 31307, 58687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1481
  · exact prime_8377
  · exact prime_31307
  · exact prime_58687

private theorem prime_13361221211886094726296622207 : Nat.Prime 13361221211886094726296622207 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 13, 59642257, 957362092253335987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_59642257
  · exact prime_957362092253335987

private theorem prime_22611863 : Nat.Prime 22611863 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 7, 13, 13, 19, 503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_13
  · exact prime_19
  · exact prime_503

private theorem prime_32203 : Nat.Prime 32203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 1789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1789

private theorem prime_128813 : Nat.Prime 128813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 32203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_32203

private theorem prime_686177 : Nat.Prime 686177 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 2, 41, 523] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_523

private theorem prime_22823329538324617 : Nat.Prime 22823329538324617 := by
  apply prime_of_lucas_list (a := 15) (fuel := 55) (by decide +kernel)
    [2, 2, 2, 3, 7, 29, 53, 128813, 686177] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_53
  · exact prime_128813
  · exact prime_686177

private theorem prime_13361259438755997273613784191 : Nat.Prime 13361259438755997273613784191 := by
  apply prime_of_lucas_list (a := 19) (fuel := 94) (by decide +kernel)
    [2, 3, 5, 863, 22611863, 22823329538324617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_863
  · exact prime_22611863
  · exact prime_22823329538324617

private def group1 : Finset ℕ :=
  {314422407899058274303, 342821937246779184127, 383634630657928331263,
    421232720687428272127, 487300670404803166207, 498650091216252698623,
    527497616439822516223, 574669824898593973831, 648147725985517666303,
    842465452428012702013, 891203123142730227457, 921302829984080986111,
    935394667426513682431, 942757631008264484863, 1197513616878056488663,
    1360574061077725959937, 1371287748987116736511, 1534538522631621049663,
    1545350439897193424527, 1684930904856882839551, 1729323243444820508671,
    1994594657339799240703, 2190080839788595206463, 2450808588881491496767,
    2721148123422585257983, 3011361496229313396223, 4380161736887551497871,
    4633559988187553595391}

private theorem prime_of_mem_group1 {p : ℕ} (hp : p ∈ group1) : p.Prime := by
  simp only [group1, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_314422407899058274303
  · exact prime_342821937246779184127
  · exact prime_383634630657928331263
  · exact prime_421232720687428272127
  · exact prime_487300670404803166207
  · exact prime_498650091216252698623
  · exact prime_527497616439822516223
  · exact prime_574669824898593973831
  · exact prime_648147725985517666303
  · exact prime_842465452428012702013
  · exact prime_891203123142730227457
  · exact prime_921302829984080986111
  · exact prime_935394667426513682431
  · exact prime_942757631008264484863
  · exact prime_1197513616878056488663
  · exact prime_1360574061077725959937
  · exact prime_1371287748987116736511
  · exact prime_1534538522631621049663
  · exact prime_1545350439897193424527
  · exact prime_1684930904856882839551
  · exact prime_1729323243444820508671
  · exact prime_1994594657339799240703
  · exact prime_2190080839788595206463
  · exact prime_2450808588881491496767
  · exact prime_2721148123422585257983
  · exact prime_3011361496229313396223
  · exact prime_4380161736887551497871
  · exact prime_4633559988187553595391

private def group2 : Finset ℕ :=
  {5185181805469602894847, 6493253910922105192447, 6586324892829310687651,
    7542082625862726303871, 8439961874473915773151, 9803234355525965987071,
    9803234355530954362111, 10884592478940280645777, 10953302443211727306751,
    10970302006087645134847, 11514279657385052751871, 13479447061990845223993,
    17383762203182467708417, 17856397159012483403551, 18505519322966204489971,
    19606468684492554823507, 27869410607018449829887, 28518499930082815921663,
    30168330516741023596543, 39212932150208625594367, 43881208024350580539391,
    45363262387468670484607, 45546842034530097485311, 45546842632128360292351,
    52312028114205820387327, 60336654983836014215167, 71425588636049933614207,
    87762156118087246450687}

private theorem prime_of_mem_group2 {p : ℕ} (hp : p ∈ group2) : p.Prime := by
  simp only [group2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_5185181805469602894847
  · exact prime_6493253910922105192447
  · exact prime_6586324892829310687651
  · exact prime_7542082625862726303871
  · exact prime_8439961874473915773151
  · exact prime_9803234355525965987071
  · exact prime_9803234355530954362111
  · exact prime_10884592478940280645777
  · exact prime_10953302443211727306751
  · exact prime_10970302006087645134847
  · exact prime_11514279657385052751871
  · exact prime_13479447061990845223993
  · exact prime_17383762203182467708417
  · exact prime_17856397159012483403551
  · exact prime_18505519322966204489971
  · exact prime_19606468684492554823507
  · exact prime_27869410607018449829887
  · exact prime_28518499930082815921663
  · exact prime_30168330516741023596543
  · exact prime_39212932150208625594367
  · exact prime_43881208024350580539391
  · exact prime_45363262387468670484607
  · exact prime_45546842034530097485311
  · exact prime_45546842632128360292351
  · exact prime_52312028114205820387327
  · exact prime_60336654983836014215167
  · exact prime_71425588636049933614207
  · exact prime_87762156118087246450687

private def group3 : Finset ℕ :=
  {96363567882850084585471, 101141889185838745468927, 103892062574753683079167,
    107835577906855462346497, 114073671855294082177663, 148273919618275713844207,
    156608692452209862791167, 165925815675259499577343, 228147346695684972445471,
    241345950371531281301503, 249497943131077687665343, 264999785091355018394623,
    296547835363798594927867, 313703467884924846486031, 331851631195988541304831,
    331851635704416170934271, 371358322303947430166527, 407753232717003907530751,
    415567061348713106505727, 442706750321874050220031, 456295952696918576534533,
    540157559966330609481727, 560660694985880372854783, 593095678509320931910591,
    627406998753661823172607, 658515961526949865406407, 742716643947270102843391,
    742716644607516903211183}

private theorem prime_of_mem_group3 {p : ℕ} (hp : p ∈ group3) : p.Prime := by
  simp only [group3, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_96363567882850084585471
  · exact prime_101141889185838745468927
  · exact prime_103892062574753683079167
  · exact prime_107835577906855462346497
  · exact prime_114073671855294082177663
  · exact prime_148273919618275713844207
  · exact prime_156608692452209862791167
  · exact prime_165925815675259499577343
  · exact prime_228147346695684972445471
  · exact prime_241345950371531281301503
  · exact prime_249497943131077687665343
  · exact prime_264999785091355018394623
  · exact prime_296547835363798594927867
  · exact prime_313703467884924846486031
  · exact prime_331851631195988541304831
  · exact prime_331851635704416170934271
  · exact prime_371358322303947430166527
  · exact prime_407753232717003907530751
  · exact prime_415567061348713106505727
  · exact prime_442706750321874050220031
  · exact prime_456295952696918576534533
  · exact prime_540157559966330609481727
  · exact prime_560660694985880372854783
  · exact prime_593095678509320931910591
  · exact prime_627406998753661823172607
  · exact prime_658515961526949865406407
  · exact prime_742716643947270102843391
  · exact prime_742716644607516903211183

private def group4 : Finset ℕ :=
  {753362440862735168443087, 785683723539058710806527, 836992449827293126197247,
    884853459267654991628287, 1159193297435673647611903, 1176923785993362137022463,
    1176923801435214492729343, 1184353236669837087358207, 1254813997384964160260863,
    1377791971544535448930687, 1571367447174874444857343, 1631012930868015630123007,
    1686099172564303536038911, 1725364309386117604118881, 1725369245707127747109217,
    2242643034364510981495027, 2509627993847287801106431, 3450738447869656377342463,
    3831376557779000043241471, 3991967090097243002645503, 4351706402159323605860023,
    4571237672707195751309311, 4571250749223168055967743, 4603458474050112194084863,
    4744764790175243696918527, 5019255989722787800875007, 5488954748883709128637567,
    5829995856699950735089663}

private theorem prime_of_mem_group4 {p : ℕ} (hp : p ∈ group4) : p.Prime := by
  simp only [group4, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_753362440862735168443087
  · exact prime_785683723539058710806527
  · exact prime_836992449827293126197247
  · exact prime_884853459267654991628287
  · exact prime_1159193297435673647611903
  · exact prime_1176923785993362137022463
  · exact prime_1176923801435214492729343
  · exact prime_1184353236669837087358207
  · exact prime_1254813997384964160260863
  · exact prime_1377791971544535448930687
  · exact prime_1571367447174874444857343
  · exact prime_1631012930868015630123007
  · exact prime_1686099172564303536038911
  · exact prime_1725364309386117604118881
  · exact prime_1725369245707127747109217
  · exact prime_2242643034364510981495027
  · exact prime_2509627993847287801106431
  · exact prime_3450738447869656377342463
  · exact prime_3831376557779000043241471
  · exact prime_3991967090097243002645503
  · exact prime_4351706402159323605860023
  · exact prime_4571237672707195751309311
  · exact prime_4571250749223168055967743
  · exact prime_4603458474050112194084863
  · exact prime_4744764790175243696918527
  · exact prime_5019255989722787800875007
  · exact prime_5488954748883709128637567
  · exact prime_5829995856699950735089663

private def group5 : Finset ℕ :=
  {5941733159264131500474367, 8016244302962432260748287, 8766399196837563861244543,
    9142501494189027094956031, 10038511966094325575989423, 11233557110137749323644927,
    12751124992517545491294271, 13048104926408262818290303, 14601470505189229218258943,
    14601471969570492046671871, 16032488606509182822907903, 16339717793622061884637183,
    18830780822963431883669503, 19479097012963031910017641, 20077023960127395231432703,
    23137787189699336612500591, 23766864597505683662305483, 29202859994955285037481983,
    32909782966851204869084521, 34813654710003973467766783, 36570005976756108379824127,
    44089343087818259057983903, 47533865212625286581977087, 50283614423194285887193087,
    55211815162542928411664383, 57949404614371588155763903, 64848423030392617098543103,
    67839944983386884709023743}

private theorem prime_of_mem_group5 {p : ℕ} (hp : p ∈ group5) : p.Prime := by
  simp only [group5, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_5941733159264131500474367
  · exact prime_8016244302962432260748287
  · exact prime_8766399196837563861244543
  · exact prime_9142501494189027094956031
  · exact prime_10038511966094325575989423
  · exact prime_11233557110137749323644927
  · exact prime_12751124992517545491294271
  · exact prime_13048104926408262818290303
  · exact prime_14601470505189229218258943
  · exact prime_14601471969570492046671871
  · exact prime_16032488606509182822907903
  · exact prime_16339717793622061884637183
  · exact prime_18830780822963431883669503
  · exact prime_19479097012963031910017641
  · exact prime_20077023960127395231432703
  · exact prime_23137787189699336612500591
  · exact prime_23766864597505683662305483
  · exact prime_29202859994955285037481983
  · exact prime_32909782966851204869084521
  · exact prime_34813654710003973467766783
  · exact prime_36570005976756108379824127
  · exact prime_44089343087818259057983903
  · exact prime_47533865212625286581977087
  · exact prime_50283614423194285887193087
  · exact prime_55211815162542928411664383
  · exact prime_57949404614371588155763903
  · exact prime_64848423030392617098543103
  · exact prime_67839944983386884709023743

private def group6 : Finset ℕ :=
  {73139802792869920004636671, 75916245853132440301534207, 84954017586173066574036991,
    89868713992021607878971823, 90501903162139235714057791, 102009008835928015839936511,
    116811775605461243066058751, 116811775713619214015135743, 116811775763756626869223423,
    116811775767954492168863743, 123569128211515238265139201, 143529139799562334590992383,
    160616189563761246288478207, 160616191606226419270811647, 166040881230966515980370431,
    178333163416622547467239423, 186559864973435279299837951, 197352584434708387771749433,
    201135032872158596089032703, 226665207563033707534554223, 228306211678637175461031103,
    231798281745511544021725183, 261436258901845949930336767, 276560670199218069622419967,
    303664114478792846756941567, 318228745278909756353188351, 321232379147302391181737983,
    359473791459685361462018047}

private theorem prime_of_mem_group6 {p : ℕ} (hp : p ∈ group6) : p.Prime := by
  simp only [group6, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_73139802792869920004636671
  · exact prime_75916245853132440301534207
  · exact prime_84954017586173066574036991
  · exact prime_89868713992021607878971823
  · exact prime_90501903162139235714057791
  · exact prime_102009008835928015839936511
  · exact prime_116811775605461243066058751
  · exact prime_116811775713619214015135743
  · exact prime_116811775763756626869223423
  · exact prime_116811775767954492168863743
  · exact prime_123569128211515238265139201
  · exact prime_143529139799562334590992383
  · exact prime_160616189563761246288478207
  · exact prime_160616191606226419270811647
  · exact prime_166040881230966515980370431
  · exact prime_178333163416622547467239423
  · exact prime_186559864973435279299837951
  · exact prime_197352584434708387771749433
  · exact prime_201135032872158596089032703
  · exact prime_226665207563033707534554223
  · exact prime_228306211678637175461031103
  · exact prime_231798281745511544021725183
  · exact prime_261436258901845949930336767
  · exact prime_276560670199218069622419967
  · exact prime_303664114478792846756941567
  · exact prime_318228745278909756353188351
  · exact prime_321232379147302391181737983
  · exact prime_359473791459685361462018047

private def group7 : Finset ℕ :=
  {359474856157593020610089983, 362007607898828796187717807, 364627421377563821526454591,
    379958262726868532398648681, 433388237735534888167321003, 522872517338612070588186751,
    553121341147707133736910847, 553121341405555804589785087, 574116609229254982155666367,
    602584986334523174009601991, 607329913862301809446691071, 607329974756457323905875967,
    618970019642690137449562111, 659391581263272725359258111, 679632149001998848483131391,
    679632149881141779582943231, 702586207232184862086268927, 789410258540119564979535871,
    803878638496515242099620351, 816071999521122911442833407, 835078714922249829600861511,
    883389053016300650687069311, 933046115322072966024729601, 934494193883061501619601407,
    934494204877748416664305663, 988553025691618863810990871, 988553025692121940480753663,
    1044121563403414393511217151}

private theorem prime_of_mem_group7 {p : ℕ} (hp : p ∈ group7) : p.Prime := by
  simp only [group7, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_359474856157593020610089983
  · exact prime_362007607898828796187717807
  · exact prime_364627421377563821526454591
  · exact prime_379958262726868532398648681
  · exact prime_433388237735534888167321003
  · exact prime_522872517338612070588186751
  · exact prime_553121341147707133736910847
  · exact prime_553121341405555804589785087
  · exact prime_574116609229254982155666367
  · exact prime_602584986334523174009601991
  · exact prime_607329913862301809446691071
  · exact prime_607329974756457323905875967
  · exact prime_618970019642690137449562111
  · exact prime_659391581263272725359258111
  · exact prime_679632149001998848483131391
  · exact prime_679632149881141779582943231
  · exact prime_702586207232184862086268927
  · exact prime_789410258540119564979535871
  · exact prime_803878638496515242099620351
  · exact prime_816071999521122911442833407
  · exact prime_835078714922249829600861511
  · exact prime_883389053016300650687069311
  · exact prime_933046115322072966024729601
  · exact prime_934494193883061501619601407
  · exact prime_934494204877748416664305663
  · exact prime_988553025691618863810990871
  · exact prime_988553025692121940480753663
  · exact prime_1044121563403414393511217151

private def group8 : Finset ℕ :=
  {1214659949022087295735513087, 1255684164232504465035671071, 1274890549522460819826132991,
    1410858855774954112567566943, 1521083686710348372249718783, 1578820696192615785848373247,
    1620417382865639492317872127, 1726565552705846820903845887, 1974047978606152618779037471,
    1977105853028269488041099263, 1977111682926146648054693887, 2296466466119883793499954431,
    2340480382512390936308744191, 2410339945338092696038407967, 2569851679556065083298414591,
    2569859066738067398708953087, 2718520820554256428033900543, 2875798849259453643417976831,
    2961636502009309305741674047, 3157641349484942977757726713, 3218160530315570087060307967,
    3340314861364495488520454143, 3849549394194317209723584223, 3954212102525006900071434847,
    4072250598668712155503167007, 4104317083266350802664423423, 4150287199844225286661996543,
    4182980144379515772210249727}

private theorem prime_of_mem_group8 {p : ℕ} (hp : p ∈ group8) : p.Prime := by
  simp only [group8, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_1214659949022087295735513087
  · exact prime_1255684164232504465035671071
  · exact prime_1274890549522460819826132991
  · exact prime_1410858855774954112567566943
  · exact prime_1521083686710348372249718783
  · exact prime_1578820696192615785848373247
  · exact prime_1620417382865639492317872127
  · exact prime_1726565552705846820903845887
  · exact prime_1974047978606152618779037471
  · exact prime_1977105853028269488041099263
  · exact prime_1977111682926146648054693887
  · exact prime_2296466466119883793499954431
  · exact prime_2340480382512390936308744191
  · exact prime_2410339945338092696038407967
  · exact prime_2569851679556065083298414591
  · exact prime_2569859066738067398708953087
  · exact prime_2718520820554256428033900543
  · exact prime_2875798849259453643417976831
  · exact prime_2961636502009309305741674047
  · exact prime_3157641349484942977757726713
  · exact prime_3218160530315570087060307967
  · exact prime_3340314861364495488520454143
  · exact prime_3849549394194317209723584223
  · exact prime_3954212102525006900071434847
  · exact prime_4072250598668712155503167007
  · exact prime_4104317083266350802664423423
  · exact prime_4150287199844225286661996543
  · exact prime_4182980144379515772210249727

private def group9 : Finset ℕ :=
  {4341756857405345493048885247, 4453329202141097001772731583, 4592919791585845062164463883,
    4592932934095708512038187007, 5139718066356838258907807743, 5275132652562606864585457663,
    5437057196849327395468192003, 6315282701910668628199473151, 6315282784540296828014459911,
    6436321063628285726135681023, 6481669531462557969271488511, 6680628824566743125261287423,
    6680629722488909273407422463, 7067112430416395252159356927, 7335364456235762850772072027,
    7908424205532951047926487167, 8365960284863327706791542783, 8424904439513908446485637631,
    9185865868757036980203634687, 9641358814074155126566682623, 9717278621203432044751327231,
    10279436267585226001205952511, 10669620096798090476292225013, 10874114398767842759398129663,
    11198688999814478920450286527, 11286870698521377491079477247, 11503195380747009565138498303,
    12254406457921398660653907967}

private theorem prime_of_mem_group9 {p : ℕ} (hp : p ∈ group9) : p.Prime := by
  simp only [group9, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_4341756857405345493048885247
  · exact prime_4453329202141097001772731583
  · exact prime_4592919791585845062164463883
  · exact prime_4592932934095708512038187007
  · exact prime_5139718066356838258907807743
  · exact prime_5275132652562606864585457663
  · exact prime_5437057196849327395468192003
  · exact prime_6315282701910668628199473151
  · exact prime_6315282784540296828014459911
  · exact prime_6436321063628285726135681023
  · exact prime_6481669531462557969271488511
  · exact prime_6680628824566743125261287423
  · exact prime_6680629722488909273407422463
  · exact prime_7067112430416395252159356927
  · exact prime_7335364456235762850772072027
  · exact prime_7908424205532951047926487167
  · exact prime_8365960284863327706791542783
  · exact prime_8424904439513908446485637631
  · exact prime_9185865868757036980203634687
  · exact prime_9641358814074155126566682623
  · exact prime_9717278621203432044751327231
  · exact prime_10279436267585226001205952511
  · exact prime_10669620096798090476292225013
  · exact prime_10874114398767842759398129663
  · exact prime_11198688999814478920450286527
  · exact prime_11286870698521377491079477247
  · exact prime_11503195380747009565138498303
  · exact prime_12254406457921398660653907967

private def group10 : Finset ℕ :=
  {12343090231095052999771553791, 12531884473257320035015196671, 12872605274893656896635142143,
    13361221211886094726296622207, 13361259438755997273613784191}

private theorem prime_of_mem_group10 {p : ℕ} (hp : p ∈ group10) : p.Prime := by
  simp only [group10, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact prime_12343090231095052999771553791
  · exact prime_12531884473257320035015196671
  · exact prime_12872605274893656896635142143
  · exact prime_13361221211886094726296622207
  · exact prime_13361259438755997273613784191

/-- Ninth-prime candidates supported by the core. -/
def ninthCorePrimes : Finset ℕ :=
  group1 ∪ group2 ∪ group3 ∪ group4 ∪ group5 ∪ group6 ∪ group7 ∪ group8 ∪ group9 ∪ group10

theorem prime_of_mem_ninthCorePrimes {p : ℕ} (hp : p ∈ ninthCorePrimes) : p.Prime := by
  simp only [ninthCorePrimes, Finset.mem_union] at hp
  rcases hp with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · exact prime_of_mem_group1 h1
  · exact prime_of_mem_group2 h2
  · exact prime_of_mem_group3 h3
  · exact prime_of_mem_group4 h4
  · exact prime_of_mem_group5 h5
  · exact prime_of_mem_group6 h6
  · exact prime_of_mem_group7 h7
  · exact prime_of_mem_group8 h8
  · exact prime_of_mem_group9 h9
  · exact prime_of_mem_group10 h10

end OMA.Erdos1052Z11TwelveNinthCorePrimes
