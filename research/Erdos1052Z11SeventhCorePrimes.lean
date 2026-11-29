import Erdos1052Z11PureSuccessorsTo29Primes
import Erdos1052Z11SeventhSourcePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhCorePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_29 prime_37 prime_47 prime_59 from Erdos1052Z11Core46CandidatePrimes
open private prime_61 prime_79 prime_83 prime_89 from Erdos1052Z11Core46CandidatePrimes
open private prime_97 prime_101 prime_107 prime_109 from Erdos1052Z11Core46CandidatePrimes
open private prime_131 prime_157 prime_163 prime_179 from Erdos1052Z11Core46CandidatePrimes
open private prime_181 prime_191 prime_193 prime_197 from Erdos1052Z11Core46CandidatePrimes
open private prime_223 prime_229 prime_233 prime_251 from Erdos1052Z11Core46CandidatePrimes
open private prime_283 prime_311 prime_313 prime_359 from Erdos1052Z11Core46CandidatePrimes
open private prime_367 prime_383 prime_397 prime_409 from Erdos1052Z11Core46CandidatePrimes
open private prime_419 prime_421 prime_439 prime_443 from Erdos1052Z11Core46CandidatePrimes
open private prime_461 prime_499 prime_587 prime_599 from Erdos1052Z11Core46CandidatePrimes
open private prime_619 prime_643 prime_661 prime_683 from Erdos1052Z11Core46CandidatePrimes
open private prime_947 prime_983 prime_1013 prime_1069 from Erdos1052Z11Core46CandidatePrimes
open private prime_1087 prime_2161 prime_2203 prime_2221 from Erdos1052Z11Core46CandidatePrimes
open private prime_2801 from Erdos1052Z11Core46CandidatePrimes
open private prime_373 prime_613 prime_719 prime_1153 from Erdos1052Z11FifthCorePrimes
open private prime_1483 prime_1663 prime_1973 prime_2851 from Erdos1052Z11FifthCorePrimes
open private prime_4943 prime_44273 from Erdos1052Z11FifthCorePrimes
open private prime_199 prime_347 prime_353 prime_677 from Erdos1052Z11FifthSourcePrimes
open private prime_701 prime_827 prime_883 prime_1093 from Erdos1052Z11FifthSourcePrimes
open private prime_1187 prime_1789 from Erdos1052Z11FifthSourcePrimes
open private prime_173 prime_271 prime_307 prime_491 from Erdos1052Z11FourthHighCorePrimes
open private prime_503 prime_607 prime_1619 prime_1699 from Erdos1052Z11FourthHighCorePrimes
open private prime_1867 prime_2617 prime_5077 prime_6569 from Erdos1052Z11FourthHighCorePrimes
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_23 prime_31 prime_41 prime_43 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_53 prime_67 prime_71 prime_73 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_103 prime_113 prime_149 prime_151 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_167 prime_211 prime_227 prime_241 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_257 prime_277 prime_433 prime_479 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_659 prime_797 prime_1051 prime_1307 from Erdos1052Z11SeventhSourcePrimes
open private prime_1489 prime_2521 prime_8609 prime_18379 from Erdos1052Z11SeventhSourcePrimes
open private prime_757 prime_1033 prime_1319 prime_3881 from Erdos1052Z11SixthCorePrimes
open private prime_8707 prime_10253 from Erdos1052Z11SixthCorePrimes
open private prime_263 prime_487 prime_509 prime_569 from Erdos1052Z11SixthSourcePrimes
open private prime_647 prime_691 prime_743 prime_1031 from Erdos1052Z11SixthSourcePrimes
open private prime_1097 prime_1277 prime_1741 prime_1913 from Erdos1052Z11SixthSourcePrimes
open private prime_1987 prime_2297 prime_2633 prime_6367 from Erdos1052Z11SixthSourcePrimes
open private prime_9907 prime_24709 prime_24767 from Erdos1052Z11SixthSourcePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_1283 : Nat.Prime 1283 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1433 : Nat.Prime 1433 := by norm_num
private theorem prime_1693 : Nat.Prime 1693 := by norm_num
private theorem prime_1747 : Nat.Prime 1747 := by norm_num
private theorem prime_2113 : Nat.Prime 2113 := by norm_num
private theorem prime_2129 : Nat.Prime 2129 := by norm_num
private theorem prime_2267 : Nat.Prime 2267 := by norm_num
private theorem prime_2339 : Nat.Prime 2339 := by norm_num
private theorem prime_2539 : Nat.Prime 2539 := by norm_num
private theorem prime_2797 : Nat.Prime 2797 := by norm_num
private theorem prime_3011 : Nat.Prime 3011 := by norm_num
private theorem prime_3407 : Nat.Prime 3407 := by norm_num
private theorem prime_3499 : Nat.Prime 3499 := by norm_num
private theorem prime_3613 : Nat.Prime 3613 := by norm_num
private theorem prime_3847 : Nat.Prime 3847 := by norm_num
private theorem prime_4493 : Nat.Prime 4493 := by norm_num
private theorem prime_5081 : Nat.Prime 5081 := by norm_num
private theorem prime_5441 : Nat.Prime 5441 := by norm_num
private theorem prime_5443 : Nat.Prime 5443 := by norm_num
private theorem prime_5879 : Nat.Prime 5879 := by norm_num
private theorem prime_6221 : Nat.Prime 6221 := by norm_num
private theorem prime_6301 : Nat.Prime 6301 := by norm_num
private theorem prime_6781 : Nat.Prime 6781 := by norm_num
private theorem prime_7069 : Nat.Prime 7069 := by norm_num
private theorem prime_7207 : Nat.Prime 7207 := by norm_num
private theorem prime_7901 : Nat.Prime 7901 := by norm_num
private theorem prime_7933 : Nat.Prime 7933 := by norm_num
private theorem prime_8377 : Nat.Prime 8377 := by norm_num
private theorem prime_8429 : Nat.Prime 8429 := by norm_num
private theorem prime_8689 : Nat.Prime 8689 := by norm_num
private theorem prime_8713 : Nat.Prime 8713 := by norm_num
private theorem prime_8747 : Nat.Prime 8747 := by norm_num
private theorem prime_9001 : Nat.Prime 9001 := by norm_num
private theorem prime_9067 : Nat.Prime 9067 := by norm_num
private theorem prime_9181 : Nat.Prime 9181 := by norm_num
private theorem prime_9497 : Nat.Prime 9497 := by norm_num
private theorem prime_9629 : Nat.Prime 9629 := by norm_num
private theorem prime_9887 : Nat.Prime 9887 := by norm_num

open private prime_202913604079687311403 from Erdos1052Z11Core46CandidatePrimes
open private prime_222800780807521697791 from Erdos1052Z11Core46CandidatePrimes
open private prime_314422407899058274303 from Erdos1052Z11Core46CandidatePrimes
open private prime_342821937246779184127 from Erdos1052Z11Core46CandidatePrimes
open private prime_383634630657928331263 from Erdos1052Z11Core46CandidatePrimes
open private prime_421232720687428272127 from Erdos1052Z11Core46CandidatePrimes
open private prime_487300670404803166207 from Erdos1052Z11Core46CandidatePrimes
open private prime_498650091216252698623 from Erdos1052Z11Core46CandidatePrimes
open private prime_527497616439822516223 from Erdos1052Z11Core46CandidatePrimes
open private prime_574669824898593973831 from Erdos1052Z11Core46CandidatePrimes
open private prime_648147725985517666303 from Erdos1052Z11Core46CandidatePrimes
open private prime_842465452428012702013 from Erdos1052Z11Core46CandidatePrimes
open private prime_891203123142730227457 from Erdos1052Z11Core46CandidatePrimes
open private prime_921302829984080986111 from Erdos1052Z11Core46CandidatePrimes
open private prime_935394667426513682431 from Erdos1052Z11Core46CandidatePrimes
open private prime_942757631008264484863 from Erdos1052Z11Core46CandidatePrimes
open private prime_1197513616878056488663 from Erdos1052Z11Core46CandidatePrimes
open private prime_1360574061077725959937 from Erdos1052Z11Core46CandidatePrimes
open private prime_1371287748987116736511 from Erdos1052Z11Core46CandidatePrimes
open private prime_1534538522631621049663 from Erdos1052Z11Core46CandidatePrimes
open private prime_1545350439897193424527 from Erdos1052Z11Core46CandidatePrimes
open private prime_1684930904856882839551 from Erdos1052Z11Core46CandidatePrimes
open private prime_1729323243444820508671 from Erdos1052Z11Core46CandidatePrimes
open private prime_1994594657339799240703 from Erdos1052Z11Core46CandidatePrimes
open private prime_2190080839788595206463 from Erdos1052Z11Core46CandidatePrimes
open private prime_2450808588881491496767 from Erdos1052Z11Core46CandidatePrimes
open private prime_2721148123422585257983 from Erdos1052Z11Core46CandidatePrimes
open private prime_3011361496229313396223 from Erdos1052Z11Core46CandidatePrimes
open private prime_4380161736887551497871 from Erdos1052Z11Core46CandidatePrimes
open private prime_4633559988187553595391 from Erdos1052Z11Core46CandidatePrimes
open private prime_5185181805469602894847 from Erdos1052Z11Core46CandidatePrimes
open private prime_6493253910922105192447 from Erdos1052Z11Core46CandidatePrimes
open private prime_6586324892829310687651 from Erdos1052Z11Core46CandidatePrimes
open private prime_7542082625862726303871 from Erdos1052Z11FourthHighCorePrimes
open private prime_8439961874473915773151 from Erdos1052Z11FourthHighCorePrimes
open private prime_9803234355525965987071 from Erdos1052Z11FourthHighCorePrimes
open private prime_9803234355530954362111 from Erdos1052Z11FourthHighCorePrimes
open private prime_10884592478940280645777 from Erdos1052Z11FourthHighCorePrimes
open private prime_10953302443211727306751 from Erdos1052Z11FourthHighCorePrimes
open private prime_10970302006087645134847 from Erdos1052Z11FourthHighCorePrimes
open private prime_11514279657385052751871 from Erdos1052Z11FourthHighCorePrimes
open private prime_13479447061990845223993 from Erdos1052Z11FourthHighCorePrimes
open private prime_17383762203182467708417 from Erdos1052Z11FourthHighCorePrimes
open private prime_17856397159012483403551 from Erdos1052Z11FourthHighCorePrimes
open private prime_18505519322966204489971 from Erdos1052Z11FourthHighCorePrimes
open private prime_19606468684492554823507 from Erdos1052Z11FourthHighCorePrimes
open private prime_27869410607018449829887 from Erdos1052Z11FourthHighCorePrimes
open private prime_28518499930082815921663 from Erdos1052Z11FourthHighCorePrimes
open private prime_30168330516741023596543 from Erdos1052Z11FourthHighCorePrimes
open private prime_39212932150208625594367 from Erdos1052Z11FourthHighCorePrimes
open private prime_43881208024350580539391 from Erdos1052Z11FourthHighCorePrimes
open private prime_45363262387468670484607 from Erdos1052Z11FourthHighCorePrimes
open private prime_45546842034530097485311 from Erdos1052Z11FourthHighCorePrimes
open private prime_45546842632128360292351 from Erdos1052Z11FourthHighCorePrimes
open private prime_52312028114205820387327 from Erdos1052Z11FourthHighCorePrimes
open private prime_60336654983836014215167 from Erdos1052Z11FourthHighCorePrimes
open private prime_71425588636049933614207 from Erdos1052Z11FourthHighCorePrimes
open private prime_87762156118087246450687 from Erdos1052Z11FourthHighCorePrimes
open private prime_96363567882850084585471 from Erdos1052Z11FourthHighCorePrimes
open private prime_101141889185838745468927 from Erdos1052Z11FourthHighCorePrimes
open private prime_103892062574753683079167 from Erdos1052Z11FourthHighCorePrimes
open private prime_107835577906855462346497 from Erdos1052Z11FourthHighCorePrimes
open private prime_114073671855294082177663 from Erdos1052Z11FourthHighCorePrimes
open private prime_148273919618275713844207 from Erdos1052Z11FourthHighCorePrimes
open private prime_156608692452209862791167 from Erdos1052Z11FourthHighCorePrimes
open private prime_165925815675259499577343 from Erdos1052Z11FourthHighCorePrimes
open private prime_228147346695684972445471 from Erdos1052Z11FifthCorePrimes
open private prime_241345950371531281301503 from Erdos1052Z11FifthCorePrimes
open private prime_249497943131077687665343 from Erdos1052Z11FifthCorePrimes
open private prime_264999785091355018394623 from Erdos1052Z11FifthCorePrimes
open private prime_296547835363798594927867 from Erdos1052Z11FifthCorePrimes
open private prime_313703467884924846486031 from Erdos1052Z11FifthCorePrimes
open private prime_331851631195988541304831 from Erdos1052Z11FifthCorePrimes
open private prime_331851635704416170934271 from Erdos1052Z11FifthCorePrimes
open private prime_371358322303947430166527 from Erdos1052Z11FifthCorePrimes
open private prime_407753232717003907530751 from Erdos1052Z11FifthCorePrimes
open private prime_415567061348713106505727 from Erdos1052Z11FifthCorePrimes
open private prime_442706750321874050220031 from Erdos1052Z11FifthCorePrimes
open private prime_456295952696918576534533 from Erdos1052Z11FifthCorePrimes
open private prime_540157559966330609481727 from Erdos1052Z11FifthCorePrimes
open private prime_560660694985880372854783 from Erdos1052Z11FifthCorePrimes
open private prime_593095678509320931910591 from Erdos1052Z11FifthCorePrimes
open private prime_627406998753661823172607 from Erdos1052Z11FifthCorePrimes
open private prime_658515961526949865406407 from Erdos1052Z11FifthCorePrimes
open private prime_742716643947270102843391 from Erdos1052Z11FifthCorePrimes
open private prime_742716644607516903211183 from Erdos1052Z11FifthCorePrimes
open private prime_753362440862735168443087 from Erdos1052Z11FifthCorePrimes
open private prime_785683723539058710806527 from Erdos1052Z11FifthCorePrimes
open private prime_836992449827293126197247 from Erdos1052Z11FifthCorePrimes
open private prime_884853459267654991628287 from Erdos1052Z11FifthCorePrimes
open private prime_1159193297435673647611903 from Erdos1052Z11FifthCorePrimes
open private prime_1176923785993362137022463 from Erdos1052Z11FifthCorePrimes
open private prime_1176923801435214492729343 from Erdos1052Z11FifthCorePrimes
open private prime_1184353236669837087358207 from Erdos1052Z11FifthCorePrimes
open private prime_1254813997384964160260863 from Erdos1052Z11SixthCorePrimes
open private prime_1377791971544535448930687 from Erdos1052Z11SixthCorePrimes
open private prime_1571367447174874444857343 from Erdos1052Z11SixthCorePrimes
open private prime_1631012930868015630123007 from Erdos1052Z11SixthCorePrimes
open private prime_1686099172564303536038911 from Erdos1052Z11SixthCorePrimes
open private prime_1725364309386117604118881 from Erdos1052Z11SixthCorePrimes
open private prime_1725369245707127747109217 from Erdos1052Z11SixthCorePrimes
open private prime_2242643034364510981495027 from Erdos1052Z11SixthCorePrimes
open private prime_2509627993847287801106431 from Erdos1052Z11SixthCorePrimes
open private prime_3450738447869656377342463 from Erdos1052Z11SixthCorePrimes
open private prime_3831376557779000043241471 from Erdos1052Z11SixthCorePrimes
open private prime_3991967090097243002645503 from Erdos1052Z11SixthCorePrimes
open private prime_4351706402159323605860023 from Erdos1052Z11SixthCorePrimes
open private prime_4571237672707195751309311 from Erdos1052Z11SixthCorePrimes
open private prime_4571250749223168055967743 from Erdos1052Z11SixthCorePrimes
open private prime_4603458474050112194084863 from Erdos1052Z11SixthCorePrimes
open private prime_4744764790175243696918527 from Erdos1052Z11SixthCorePrimes
open private prime_5019255989722787800875007 from Erdos1052Z11SixthCorePrimes
open private prime_5488954748883709128637567 from Erdos1052Z11SixthCorePrimes
open private prime_5829995856699950735089663 from Erdos1052Z11SixthCorePrimes
open private prime_5941733159264131500474367 from Erdos1052Z11SixthCorePrimes
open private prime_8016244302962432260748287 from Erdos1052Z11SixthCorePrimes
open private prime_8766399196837563861244543 from Erdos1052Z11SixthCorePrimes
open private prime_9142501494189027094956031 from Erdos1052Z11SixthCorePrimes
open private prime_10038511966094325575989423 from Erdos1052Z11SixthCorePrimes
open private prime_11233557110137749323644927 from Erdos1052Z11SixthCorePrimes
open private prime_12751124992517545491294271 from Erdos1052Z11SixthCorePrimes
open private prime_13048104926408262818290303 from Erdos1052Z11SixthCorePrimes
open private prime_14601470505189229218258943 from Erdos1052Z11SixthCorePrimes
open private prime_14601471969570492046671871 from Erdos1052Z11SixthCorePrimes
open private prime_16032488606509182822907903 from Erdos1052Z11SixthCorePrimes
open private prime_16339717793622061884637183 from Erdos1052Z11SixthCorePrimes
open private prime_18830780822963431883669503 from Erdos1052Z11SixthCorePrimes
open private prime_19479097012963031910017641 from Erdos1052Z11SixthCorePrimes
open private prime_20077023960127395231432703 from Erdos1052Z11SixthCorePrimes
open private prime_23137787189699336612500591 from Erdos1052Z11SixthCorePrimes
open private prime_23766864597505683662305483 from Erdos1052Z11SixthCorePrimes
open private prime_29202859994955285037481983 from Erdos1052Z11SixthCorePrimes
open private prime_32909782966851204869084521 from Erdos1052Z11SixthCorePrimes
open private prime_34813654710003973467766783 from Erdos1052Z11SixthCorePrimes
open private prime_36570005976756108379824127 from Erdos1052Z11SixthCorePrimes
open private prime_44089343087818259057983903 from Erdos1052Z11SixthCorePrimes
open private prime_47533865212625286581977087 from Erdos1052Z11SixthCorePrimes
open private prime_50283614423194285887193087 from Erdos1052Z11SixthCorePrimes
open private prime_55211815162542928411664383 from Erdos1052Z11SixthCorePrimes
open private prime_57949404614371588155763903 from Erdos1052Z11SixthCorePrimes
open private prime_64848423030392617098543103 from Erdos1052Z11SixthCorePrimes
open private prime_67839944983386884709023743 from Erdos1052Z11SixthCorePrimes
open private prime_73139802792869920004636671 from Erdos1052Z11SixthCorePrimes
open private prime_75916245853132440301534207 from Erdos1052Z11SixthCorePrimes
open private prime_84954017586173066574036991 from Erdos1052Z11SixthCorePrimes
open private prime_89868713992021607878971823 from Erdos1052Z11SixthCorePrimes
open private prime_90501903162139235714057791 from Erdos1052Z11SixthCorePrimes
private theorem prime_7915213 : Nat.Prime 7915213 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 3, 3, 83, 883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_83
  · exact prime_883

private theorem prime_20129 : Nat.Prime 20129 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 17, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_37

private theorem prime_161033 : Nat.Prime 161033 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 20129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_20129

private theorem prime_322067 : Nat.Prime 322067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 161033] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_161033

private theorem prime_4508939 : Nat.Prime 4508939 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 7, 322067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_322067

private theorem prime_125329 : Nat.Prime 125329 := by
  apply prime_of_lucas_list (a := 22) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 3, 7, 373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_373

private theorem prime_501317 : Nat.Prime 501317 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 125329] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_125329

private theorem prime_526382851 : Nat.Prime 526382851 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 5, 5, 7, 501317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_501317

private theorem prime_102009008835928015839936511 : Nat.Prime 102009008835928015839936511 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 5, 181, 4508939, 7915213, 526382851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_181
  · exact prime_4508939
  · exact prime_7915213
  · exact prime_526382851

private theorem prime_141829 : Nat.Prime 141829 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 53, 223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_223

private theorem prime_1318821220888979 : Nat.Prime 1318821220888979 := by
  apply prime_of_lucas_list (a := 2) (fuel := 51) (by decide +kernel)
    [2, 131, 1433, 24767, 141829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_131
  · exact prime_1433
  · exact prime_24767
  · exact prime_141829

private theorem prime_116811775605461243066058751 : Nat.Prime 116811775605461243066058751 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 5, 5, 5, 5, 11, 37, 131, 443, 1318821220888979] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_11
  · exact prime_37
  · exact prime_131
  · exact prime_443
  · exact prime_1318821220888979

private theorem prime_346849 : Nat.Prime 346849 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3613

private theorem prime_382847 : Nat.Prime 382847 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 107, 1789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_107
  · exact prime_1789

private theorem prime_85757729 : Nat.Prime 85757729 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 2, 7, 382847] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_382847

private theorem prime_1360975159231 : Nat.Prime 1360975159231 := by
  apply prime_of_lucas_list (a := 3) (fuel := 41) (by decide +kernel)
    [2, 3, 5, 23, 23, 85757729] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_23
  · exact prime_85757729

private theorem prime_1018009419104789 : Nat.Prime 1018009419104789 := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide +kernel)
    [2, 2, 11, 17, 1360975159231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_1360975159231

private theorem prime_116811775713619214015135743 : Nat.Prime 116811775713619214015135743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 18379, 346849, 1018009419104789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_18379
  · exact prime_346849
  · exact prime_1018009419104789

private theorem prime_11447 : Nat.Prime 11447 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 59, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_97

private theorem prime_91577 : Nat.Prime 91577 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 11447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11447

private theorem prime_242009 : Nat.Prime 242009 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 13, 13, 179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_13
  · exact prime_179

private theorem prime_484019 : Nat.Prime 484019 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 242009] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_242009

private theorem prime_3872153 : Nat.Prime 3872153 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 484019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_484019

private theorem prime_71933 : Nat.Prime 71933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 7, 7, 367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_367

private theorem prime_863197 : Nat.Prime 863197 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 71933] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_71933

private theorem prime_54903047852677 : Nat.Prime 54903047852677 := by
  apply prime_of_lucas_list (a := 6) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 29, 193, 947, 863197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_193
  · exact prime_947
  · exact prime_863197

private theorem prime_116811775763756626869223423 : Nat.Prime 116811775763756626869223423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 91577, 3872153, 54903047852677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_91577
  · exact prime_3872153
  · exact prime_54903047852677

private theorem prime_34591 : Nat.Prime 34591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 5, 1153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1153

private theorem prime_7356813881 : Nat.Prime 7356813881 := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 5, 13, 409, 34591] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_409
  · exact prime_34591

private theorem prime_883269800787498499 : Nat.Prime 883269800787498499 := by
  apply prime_of_lucas_list (a := 2) (fuel := 60) (by decide +kernel)
    [2, 3, 3, 11, 587, 1033, 7356813881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_587
  · exact prime_1033
  · exact prime_7356813881

private theorem prime_116811775767954492168863743 : Nat.Prime 116811775767954492168863743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 47, 223, 701, 883269800787498499] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_47
  · exact prime_223
  · exact prime_701
  · exact prime_883269800787498499

private theorem prime_29011681163 : Nat.Prime 29011681163 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 163, 9001, 9887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_163
  · exact prime_9001
  · exact prime_9887

private theorem prime_240101 : Nat.Prime 240101 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 5, 5, 7, 7, 7, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_7

private theorem prime_13864872347 : Nat.Prime 13864872347 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 13, 2221, 240101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_2221
  · exact prime_240101

private theorem prime_123569128211515238265139201 : Nat.Prime 123569128211515238265139201 := by
  apply prime_of_lucas_list (a := 7) (fuel := 87) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 13864872347, 29011681163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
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
  · exact prime_5
  · exact prime_13864872347
  · exact prime_29011681163

private theorem prime_33427 : Nat.Prime 33427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 3, 619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_619

private theorem prime_4738031 : Nat.Prime 4738031 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 5, 11, 19, 2267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_2267

private theorem prime_142140931 : Nat.Prime 142140931 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 3, 5, 4738031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_4738031

private theorem prime_2104808133256759309 : Nat.Prime 2104808133256759309 := by
  apply prime_of_lucas_list (a := 6) (fuel := 61) (by decide +kernel)
    [2, 2, 3, 7, 43, 659, 6221, 142140931] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_659
  · exact prime_6221
  · exact prime_142140931

private theorem prime_21048081332567593091 : Nat.Prime 21048081332567593091 := by
  apply prime_of_lucas_list (a := 2) (fuel := 65) (by decide +kernel)
    [2, 5, 2104808133256759309] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2104808133256759309

private theorem prime_42096162665135186183 : Nat.Prime 42096162665135186183 := by
  apply prime_of_lucas_list (a := 5) (fuel := 66) (by decide +kernel)
    [2, 21048081332567593091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_21048081332567593091

private theorem prime_143529139799562334590992383 : Nat.Prime 143529139799562334590992383 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 17, 33427, 42096162665135186183] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_33427
  · exact prime_42096162665135186183

private theorem prime_1917427 : Nat.Prime 1917427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 7, 71, 643] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_71
  · exact prime_643

private theorem prime_19174271 : Nat.Prime 19174271 := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide +kernel)
    [2, 5, 1917427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1917427

private theorem prime_38348543 : Nat.Prime 38348543 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 19174271] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_19174271

private theorem prime_224066395106357 : Nat.Prime 224066395106357 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 11, 37, 37, 97, 38348543] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_37
  · exact prime_37
  · exact prime_97
  · exact prime_38348543

private theorem prime_3136929531488999 : Nat.Prime 3136929531488999 := by
  apply prime_of_lucas_list (a := 7) (fuel := 52) (by decide +kernel)
    [2, 7, 224066395106357] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_224066395106357

private theorem prime_30152166656672258389 : Nat.Prime 30152166656672258389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 65) (by decide +kernel)
    [2, 2, 3, 3, 3, 89, 3136929531488999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_89
  · exact prime_3136929531488999

private theorem prime_160616189563761246288478207 : Nat.Prime 160616189563761246288478207 := by
  apply prime_of_lucas_list (a := 31) (fuel := 88) (by decide +kernel)
    [2, 3, 13, 31, 2203, 30152166656672258389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_31
  · exact prime_2203
  · exact prime_30152166656672258389

private theorem prime_12119 : Nat.Prime 12119 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 73, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_73
  · exact prime_83

private theorem prime_3570953 : Nat.Prime 3570953 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 7, 11, 11, 17, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_11
  · exact prime_17
  · exact prime_31

private theorem prime_7141907 : Nat.Prime 7141907 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 3570953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3570953

private theorem prime_35257 : Nat.Prime 35257 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 13, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_113

private theorem prime_257221 : Nat.Prime 257221 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 3, 5, 1429] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_1429

private theorem prime_525992766227 : Nat.Prime 525992766227 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 29, 35257, 257221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_35257
  · exact prime_257221

private theorem prime_315553679201541890677 : Nat.Prime 315553679201541890677 := by
  apply prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 2, 3, 7, 7141907, 525992766227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7141907
  · exact prime_525992766227

private theorem prime_160616191606226419270811647 : Nat.Prime 160616191606226419270811647 := by
  apply prime_of_lucas_list (a := 6) (fuel := 88) (by decide +kernel)
    [2, 3, 7, 12119, 315553679201541890677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_12119
  · exact prime_315553679201541890677

private theorem prime_29881 : Nat.Prime 29881 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_83

private theorem prime_36709 : Nat.Prime 36709 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 7, 19, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_23

private theorem prime_146837 : Nat.Prime 146837 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 36709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_36709

private theorem prime_511873783 : Nat.Prime 511873783 := by
  apply prime_of_lucas_list (a := 7) (fuel := 29) (by decide +kernel)
    [2, 3, 7, 83, 146837] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_83
  · exact prime_146837

private theorem prime_11261223227 : Nat.Prime 11261223227 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 11, 511873783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_511873783

private theorem prime_7760957841777444169 : Nat.Prime 7760957841777444169 := by
  apply prime_of_lucas_list (a := 7) (fuel := 63) (by decide +kernel)
    [2, 2, 2, 3, 31, 31, 29881, 11261223227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_31
  · exact prime_29881
  · exact prime_11261223227

private theorem prime_790670863004602457049383 : Nat.Prime 790670863004602457049383 := by
  apply prime_of_lucas_list (a := 5) (fuel := 80) (by decide +kernel)
    [2, 7, 19, 383, 7760957841777444169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_383
  · exact prime_7760957841777444169

private theorem prime_166040881230966515980370431 : Nat.Prime 166040881230966515980370431 := by
  apply prime_of_lucas_list (a := 7) (fuel := 88) (by decide +kernel)
    [2, 3, 5, 7, 790670863004602457049383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_790670863004602457049383

private theorem prime_75662399 : Nat.Prime 75662399 := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide +kernel)
    [2, 7, 797, 6781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_797
  · exact prime_6781

private theorem prime_2392370677 : Nat.Prime 2392370677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 3, 3, 7933, 8377] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7933
  · exact prime_8377

private theorem prime_20675077919253577 : Nat.Prime 20675077919253577 := by
  apply prime_of_lucas_list (a := 10) (fuel := 55) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 13, 1319, 2392370677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_1319
  · exact prime_2392370677

private theorem prime_178333163416622547467239423 : Nat.Prime 178333163416622547467239423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 19, 75662399, 20675077919253577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_75662399
  · exact prime_20675077919253577

private theorem prime_25391 : Nat.Prime 25391 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 5, 2539] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2539

private theorem prime_10181 : Nat.Prime 10181 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 5, 509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_509

private theorem prime_997739 : Nat.Prime 997739 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 7, 7, 10181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_10181

private theorem prime_16327733359014810961 : Nat.Prime 16327733359014810961 := by
  apply prime_of_lucas_list (a := 11) (fuel := 64) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 37, 61, 263, 313, 367, 997739] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_61
  · exact prime_263
  · exact prime_313
  · exact prime_367
  · exact prime_997739

private theorem prime_186559864973435279299837951 : Nat.Prime 186559864973435279299837951 := by
  apply prime_of_lucas_list (a := 12) (fuel := 88) (by decide +kernel)
    [2, 3, 3, 5, 5, 25391, 16327733359014810961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_25391
  · exact prime_16327733359014810961

private theorem prime_26151676580677 : Nat.Prime 26151676580677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 2, 3, 37, 43, 149, 1051, 8747] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_43
  · exact prime_149
  · exact prime_1051
  · exact prime_8747

private theorem prime_828649 : Nat.Prime 828649 := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 3, 17, 677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_677

private theorem prime_92808689 : Nat.Prime 92808689 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 7, 828649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_828649

private theorem prime_4083582317 : Nat.Prime 4083582317 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 11, 92808689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_92808689

private theorem prime_197352584434708387771749433 : Nat.Prime 197352584434708387771749433 := by
  apply prime_of_lucas_list (a := 10) (fuel := 88) (by decide +kernel)
    [2, 2, 2, 3, 7, 11, 4083582317, 26151676580677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_4083582317
  · exact prime_26151676580677

private theorem prime_76631 : Nat.Prime 76631 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 5, 79, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_79
  · exact prime_97

private theorem prime_234781 : Nat.Prime 234781 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 5, 7, 13, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_43

private theorem prime_13617299 : Nat.Prime 13617299 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 29, 234781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_234781

private theorem prime_465080741648076611 : Nat.Prime 465080741648076611 := by
  apply prime_of_lucas_list (a := 6) (fuel := 59) (by decide +kernel)
    [2, 5, 7, 6367, 76631, 13617299] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_6367
  · exact prime_76631
  · exact prime_13617299

private theorem prime_1403613678293895211999 : Nat.Prime 1403613678293895211999 := by
  apply prime_of_lucas_list (a := 3) (fuel := 71) (by decide +kernel)
    [2, 3, 503, 465080741648076611] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_503
  · exact prime_465080741648076611

private theorem prime_201135032872158596089032703 : Nat.Prime 201135032872158596089032703 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 3, 19, 419, 1403613678293895211999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_419
  · exact prime_1403613678293895211999

private theorem prime_55171 : Nat.Prime 55171 := by
  apply prime_of_lucas_list (a := 10) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 5, 613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_613

private theorem prime_16699 : Nat.Prime 16699 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 11, 11, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_11
  · exact prime_23

private theorem prime_225931580897263 : Nat.Prime 225931580897263 := by
  apply prime_of_lucas_list (a := 3) (fuel := 48) (by decide +kernel)
    [2, 3, 19, 179, 263, 2521, 16699] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_179
  · exact prime_263
  · exact prime_2521
  · exact prime_16699

private theorem prime_21689431766137249 : Nat.Prime 21689431766137249 := by
  apply prime_of_lucas_list (a := 17) (fuel := 55) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 225931580897263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_225931580897263

private theorem prime_5396790656262707322251291 : Nat.Prime 5396790656262707322251291 := by
  apply prime_of_lucas_list (a := 2) (fuel := 83) (by decide +kernel)
    [2, 5, 11, 41, 55171, 21689431766137249] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_41
  · exact prime_55171
  · exact prime_21689431766137249

private theorem prime_226665207563033707534554223 : Nat.Prime 226665207563033707534554223 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 7, 5396790656262707322251291] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_5396790656262707322251291

private theorem prime_1541431 : Nat.Prime 1541431 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 11, 173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_173

private theorem prime_11719225518283 : Nat.Prime 11719225518283 := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide +kernel)
    [2, 3, 3, 3, 3, 71, 661, 1541431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_71
  · exact prime_661
  · exact prime_1541431

private theorem prime_29602763659182859 : Nat.Prime 29602763659182859 := by
  apply prime_of_lucas_list (a := 2) (fuel := 55) (by decide +kernel)
    [2, 3, 421, 11719225518283] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_421
  · exact prime_11719225518283

private theorem prime_152513438372110089569 : Nat.Prime 152513438372110089569 := by
  apply prime_of_lucas_list (a := 6) (fuel := 68) (by decide +kernel)
    [2, 2, 2, 2, 2, 7, 23, 29602763659182859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_23
  · exact prime_29602763659182859

private theorem prime_228306211678637175461031103 : Nat.Prime 228306211678637175461031103 := by
  apply prime_of_lucas_list (a := 5) (fuel := 88) (by decide +kernel)
    [2, 3, 347, 719, 152513438372110089569] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_347
  · exact prime_719
  · exact prime_152513438372110089569

private theorem prime_900937 : Nat.Prime 900937 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 43, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_43
  · exact prime_97

private theorem prime_56983 : Nat.Prime 56983 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 9497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9497

private theorem prime_569831 : Nat.Prime 569831 := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide +kernel)
    [2, 5, 56983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_56983

private theorem prime_6837973 : Nat.Prime 6837973 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 569831] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_569831

private theorem prime_12834769195659041 : Nat.Prime 12834769195659041 := by
  apply prime_of_lucas_list (a := 6) (fuel := 54) (by decide +kernel)
    [2, 2, 2, 2, 2, 5, 7, 47, 181, 197, 6837973] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_47
  · exact prime_181
  · exact prime_197
  · exact prime_6837973

private theorem prime_231798281745511544021725183 : Nat.Prime 231798281745511544021725183 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 13, 257, 900937, 12834769195659041] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_257
  · exact prime_900937
  · exact prime_12834769195659041

private theorem prime_296509 : Nat.Prime 296509 := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 24709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_24709

private theorem prime_26685811 : Nat.Prime 26685811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 3, 3, 5, 296509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_296509

private theorem prime_23189 : Nat.Prime 23189 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 11, 17, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_31

private theorem prime_278269 : Nat.Prime 278269 := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 23189] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23189

private theorem prime_53917 : Nat.Prime 53917 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 4493] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4493

private theorem prime_4529029 : Nat.Prime 4529029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 7, 53917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_53917

private theorem prime_83179032472867 : Nat.Prime 83179032472867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 3, 11, 278269, 4529029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_278269
  · exact prime_4529029

private theorem prime_288560992165392880717811 : Nat.Prime 288560992165392880717811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 78) (by decide +kernel)
    [2, 5, 13, 26685811, 83179032472867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_26685811
  · exact prime_83179032472867

private theorem prime_261436258901845949930336767 : Nat.Prime 261436258901845949930336767 := by
  apply prime_of_lucas_list (a := 6) (fuel := 88) (by decide +kernel)
    [2, 3, 151, 288560992165392880717811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_151
  · exact prime_288560992165392880717811

private theorem prime_13171 : Nat.Prime 13171 := by
  apply prime_of_lucas_list (a := 11) (fuel := 14) (by decide +kernel)
    [2, 3, 5, 439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_439

private theorem prime_13397 : Nat.Prime 13397 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 17, 197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_197

private theorem prime_10837 : Nat.Prime 10837 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 3, 7, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_43

private theorem prime_2391379117 : Nat.Prime 2391379117 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 2, 3, 7, 37, 71, 10837] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_71
  · exact prime_10837

private theorem prime_4672384786092743059 : Nat.Prime 4672384786092743059 := by
  apply prime_of_lucas_list (a := 3) (fuel := 63) (by decide +kernel)
    [2, 3, 109, 223, 13397, 2391379117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109
  · exact prime_223
  · exact prime_13397
  · exact prime_2391379117

private theorem prime_276560670199218069622419967 : Nat.Prime 276560670199218069622419967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 7, 107, 13171, 4672384786092743059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_107
  · exact prime_13171
  · exact prime_4672384786092743059

private theorem prime_14057 : Nat.Prime 14057 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 7, 251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_251

private theorem prime_96353 : Nat.Prime 96353 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 2, 3011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3011

private theorem prime_1281744350594173 : Nat.Prime 1281744350594173 := by
  apply prime_of_lucas_list (a := 2) (fuel := 51) (by decide +kernel)
    [2, 2, 3, 3, 97, 271, 14057, 96353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_97
  · exact prime_271
  · exact prime_14057
  · exact prime_96353

private theorem prime_2145640042894645603 : Nat.Prime 2145640042894645603 := by
  apply prime_of_lucas_list (a := 2) (fuel := 61) (by decide +kernel)
    [2, 3, 3, 3, 31, 1281744350594173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_1281744350594173

private theorem prime_303664114478792846756941567 : Nat.Prime 303664114478792846756941567 := by
  apply prime_of_lucas_list (a := 5) (fuel := 88) (by decide +kernel)
    [2, 3, 17, 73, 83, 229, 2145640042894645603] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_73
  · exact prime_83
  · exact prime_229
  · exact prime_2145640042894645603

private theorem prime_5898956711 : Nat.Prime 5898956711 := by
  apply prime_of_lucas_list (a := 7) (fuel := 33) (by decide +kernel)
    [2, 5, 53, 67, 283, 587] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_53
  · exact prime_67
  · exact prime_283
  · exact prime_587

private theorem prime_6151813 : Nat.Prime 6151813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 59, 8689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_8689

private theorem prime_61518131 : Nat.Prime 61518131 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 5, 6151813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_6151813

private theorem prime_40971075247 : Nat.Prime 40971075247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 3, 3, 37, 61518131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_37
  · exact prime_61518131

private theorem prime_2704090966303 : Nat.Prime 2704090966303 := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide +kernel)
    [2, 3, 11, 40971075247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_40971075247

private theorem prime_318228745278909756353188351 : Nat.Prime 318228745278909756353188351 := by
  apply prime_of_lucas_list (a := 15) (fuel := 89) (by decide +kernel)
    [2, 3, 5, 5, 7, 19, 5898956711, 2704090966303] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_5898956711
  · exact prime_2704090966303

private theorem prime_12157 : Nat.Prime 12157 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 1013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1013

private theorem prime_20173 : Nat.Prime 20173 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 41, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_41

private theorem prime_97983962059619 : Nat.Prime 97983962059619 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 107, 1867, 12157, 20173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_107
  · exact prime_1867
  · exact prime_12157
  · exact prime_20173

private theorem prime_1175807544715429 : Nat.Prime 1175807544715429 := by
  apply prime_of_lucas_list (a := 2) (fuel := 51) (by decide +kernel)
    [2, 2, 3, 97983962059619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_97983962059619

private theorem prime_63493607414633167 : Nat.Prime 63493607414633167 := by
  apply prime_of_lucas_list (a := 6) (fuel := 56) (by decide +kernel)
    [2, 3, 3, 3, 1175807544715429] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_1175807544715429

private theorem prime_321232379147302391181737983 : Nat.Prime 321232379147302391181737983 := by
  apply prime_of_lucas_list (a := 7) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 3, 7, 7, 193, 9907, 63493607414633167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_193
  · exact prime_9907
  · exact prime_63493607414633167

private theorem prime_31723 : Nat.Prime 31723 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 17, 311] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_311

private theorem prime_3552977 : Nat.Prime 3552977 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 2, 7, 31723] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_31723

private theorem prime_257791 : Nat.Prime 257791 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 13, 661] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_661

private theorem prime_17623 : Nat.Prime 17623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 11, 89] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_89

private theorem prime_5908921409 : Nat.Prime 5908921409 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 13, 13, 31, 17623] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_13
  · exact prime_31
  · exact prime_17623

private theorem prime_5620854340516345111 : Nat.Prime 5620854340516345111 := by
  apply prime_of_lucas_list (a := 3) (fuel := 63) (by decide +kernel)
    [2, 3, 3, 5, 41, 257791, 5908921409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_257791
  · exact prime_5908921409

private theorem prime_359473791459685361462018047 : Nat.Prime 359473791459685361462018047 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 3552977, 5620854340516345111] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3552977
  · exact prime_5620854340516345111

private theorem prime_22409 : Nat.Prime 22409 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2801

private theorem prime_44819 : Nat.Prime 44819 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 22409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_22409

private theorem prime_36269 : Nat.Prime 36269 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 9067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_9067

private theorem prime_3699439 : Nat.Prime 3699439 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 17, 36269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_36269

private theorem prime_646876504663 : Nat.Prime 646876504663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 40) (by decide +kernel)
    [2, 3, 151, 193, 3699439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_151
  · exact prime_193
  · exact prime_3699439

private theorem prime_359474856157593020610089983 : Nat.Prime 359474856157593020610089983 := by
  apply prime_of_lucas_list (a := 5) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 7, 17, 1699, 3407, 44819, 646876504663] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_1699
  · exact prime_3407
  · exact prime_44819
  · exact prime_646876504663

private theorem prime_43691 : Nat.Prime 43691 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 5, 17, 257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_257

private theorem prime_87383 : Nat.Prime 87383 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 43691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_43691

private theorem prime_174767 : Nat.Prime 174767 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 87383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_87383

private theorem prime_23418779 : Nat.Prime 23418779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 67, 174767] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_174767

private theorem prime_19748563 : Nat.Prime 19748563 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 3, 19, 107, 1619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_107
  · exact prime_1619

private theorem prime_2804295947 : Nat.Prime 2804295947 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 71, 19748563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_19748563

private theorem prime_16825775683 : Nat.Prime 16825775683 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 3, 2804295947] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2804295947

private theorem prime_251276134049923 : Nat.Prime 251276134049923 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 3, 19, 131, 16825775683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_131
  · exact prime_16825775683

private theorem prime_362007607898828796187717807 : Nat.Prime 362007607898828796187717807 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 10253, 23418779, 251276134049923] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_10253
  · exact prime_23418779
  · exact prime_251276134049923

private theorem prime_55983007 : Nat.Prime 55983007 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 3, 3, 17, 19, 9629] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_19
  · exact prime_9629

private theorem prime_106213 : Nat.Prime 106213 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 53, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_167

private theorem prime_64365079 : Nat.Prime 64365079 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 3, 101, 106213] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101
  · exact prime_106213

private theorem prime_2900547920057 : Nat.Prime 2900547920057 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 43, 131, 64365079] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_43
  · exact prime_131
  · exact prime_64365079

private theorem prime_4051415793084042461405051 : Nat.Prime 4051415793084042461405051 := by
  apply prime_of_lucas_list (a := 6) (fuel := 82) (by decide +kernel)
    [2, 5, 5, 499, 55983007, 2900547920057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_499
  · exact prime_55983007
  · exact prime_2900547920057

private theorem prime_364627421377563821526454591 : Nat.Prime 364627421377563821526454591 := by
  apply prime_of_lucas_list (a := 6) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 5, 4051415793084042461405051] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_4051415793084042461405051

private theorem prime_494317 : Nat.Prime 494317 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 3, 3, 23, 199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_23
  · exact prime_199

private theorem prime_2169331 : Nat.Prime 2169331 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 5, 167, 433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_167
  · exact prime_433

private theorem prime_190901129 : Nat.Prime 190901129 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 11, 2169331] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_2169331

private theorem prime_28277 : Nat.Prime 28277 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 7069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7069

private theorem prime_5592285737 : Nat.Prime 5592285737 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 59, 419, 28277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_59
  · exact prime_419
  · exact prime_28277

private theorem prime_33553714423 : Nat.Prime 33553714423 := by
  apply prime_of_lucas_list (a := 5) (fuel := 35) (by decide +kernel)
    [2, 3, 5592285737] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5592285737

private theorem prime_379958262726868532398648681 : Nat.Prime 379958262726868532398648681 := by
  apply prime_of_lucas_list (a := 11) (fuel := 89) (by decide +kernel)
    [2, 2, 2, 3, 5, 494317, 190901129, 33553714423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_494317
  · exact prime_190901129
  · exact prime_33553714423

private theorem prime_224027 : Nat.Prime 224027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 11, 17, 599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_599

private theorem prime_15101939655697 : Nat.Prime 15101939655697 := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 2, 3, 947, 1483, 224027] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_947
  · exact prime_1483
  · exact prime_224027

private theorem prime_35933 : Nat.Prime 35933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 13, 691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_691

private theorem prime_71867 : Nat.Prime 71867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 35933] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_35933

private theorem prime_431203 : Nat.Prime 431203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 71867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71867

private theorem prime_1724813 : Nat.Prime 1724813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 431203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_431203

private theorem prime_683274321073 : Nat.Prime 683274321073 := by
  apply prime_of_lucas_list (a := 13) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 7, 131, 1724813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_131
  · exact prime_1724813

private theorem prime_433388237735534888167321003 : Nat.Prime 433388237735534888167321003 := by
  apply prime_of_lucas_list (a := 2) (fuel := 89) (by decide +kernel)
    [2, 3, 7, 683274321073, 15101939655697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_683274321073
  · exact prime_15101939655697

private theorem prime_13763 : Nat.Prime 13763 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 7, 983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_983

private theorem prime_27527 : Nat.Prime 27527 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 13763] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_13763

private theorem prime_6427483 : Nat.Prime 6427483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 3, 211, 5077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_211
  · exact prime_5077

private theorem prime_64274831 : Nat.Prime 64274831 := by
  apply prime_of_lucas_list (a := 11) (fuel := 26) (by decide +kernel)
    [2, 5, 6427483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_6427483

private theorem prime_1285496621 : Nat.Prime 1285496621 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 5, 64274831] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_64274831

private theorem prime_177398533699 : Nat.Prime 177398533699 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 3, 23, 1285496621] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_1285496621

private theorem prime_385386045578486877161 : Nat.Prime 385386045578486877161 := by
  apply prime_of_lucas_list (a := 3) (fuel := 69) (by decide +kernel)
    [2, 2, 2, 5, 1973, 27527, 177398533699] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_1973
  · exact prime_27527
  · exact prime_177398533699

private theorem prime_522872517338612070588186751 : Nat.Prime 522872517338612070588186751 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 5, 5, 67, 385386045578486877161] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_67
  · exact prime_385386045578486877161

private theorem prime_1270193 : Nat.Prime 1270193 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 7, 11, 1031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_1031

private theorem prime_850427 : Nat.Prime 850427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 59, 7207] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_7207

private theorem prime_5102563 : Nat.Prime 5102563 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 3, 850427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_850427

private theorem prime_20113 : Nat.Prime 20113 := by
  apply prime_of_lucas_list (a := 10) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_419

private theorem prime_10567 : Nat.Prime 10567 := by
  apply prime_of_lucas_list (a := 6) (fuel := 14) (by decide +kernel)
    [2, 3, 3, 587] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_587

private theorem prime_697423 : Nat.Prime 697423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 11, 10567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_10567

private theorem prime_1094126966323 : Nat.Prime 1094126966323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 3, 13, 20113, 697423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_20113
  · exact prime_697423

private theorem prime_553121341147707133736910847 : Nat.Prime 553121341147707133736910847 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 13, 1270193, 5102563, 1094126966323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_1270193
  · exact prime_5102563
  · exact prime_1094126966323

private theorem prime_76129 : Nat.Prime 76129 := by
  apply prime_of_lucas_list (a := 17) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 13, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_61

private theorem prime_192239 : Nat.Prime 192239 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 277, 347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_277
  · exact prime_347

private theorem prime_16630113370111 : Nat.Prime 16630113370111 := by
  apply prime_of_lucas_list (a := 6) (fuel := 44) (by decide +kernel)
    [2, 3, 5, 743, 3881, 192239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_743
  · exact prime_3881
  · exact prime_192239

private theorem prime_553121341405555804589785087 : Nat.Prime 553121341405555804589785087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 3, 59, 241, 569, 76129, 16630113370111] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_59
  · exact prime_241
  · exact prime_569
  · exact prime_76129
  · exact prime_16630113370111

private theorem prime_19387 : Nat.Prime 19387 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 3, 359] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_359

private theorem prime_50109481 : Nat.Prime 50109481 := by
  apply prime_of_lucas_list (a := 13) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 109, 1277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_109
  · exact prime_1277

private theorem prime_390453075953 : Nat.Prime 390453075953 := by
  apply prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 2, 2, 2, 487, 50109481] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_487
  · exact prime_50109481

private theorem prime_51539806025797 : Nat.Prime 51539806025797 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 11, 390453075953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_390453075953

private theorem prime_574116609229254982155666367 : Nat.Prime 574116609229254982155666367 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 7, 103, 19387, 44273, 51539806025797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_103
  · exact prime_19387
  · exact prime_44273
  · exact prime_51539806025797

private theorem prime_86011 : Nat.Prime 86011 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 3, 5, 47, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_47
  · exact prime_61

private theorem prime_11923 : Nat.Prime 11923 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 3, 1987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1987

private theorem prime_858457 : Nat.Prime 858457 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 3, 11923] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11923

private theorem prime_1079938907 : Nat.Prime 1079938907 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 17, 37, 858457] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37
  · exact prime_858457

private theorem prime_2113665811969985527411 : Nat.Prime 2113665811969985527411 := by
  apply prime_of_lucas_list (a := 2) (fuel := 71) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 13, 2161, 86011, 1079938907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_2161
  · exact prime_86011
  · exact prime_1079938907

private theorem prime_602584986334523174009601991 : Nat.Prime 602584986334523174009601991 := by
  apply prime_of_lucas_list (a := 7) (fuel := 89) (by decide +kernel)
    [2, 3, 5, 13, 17, 43, 2113665811969985527411] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_17
  · exact prime_43
  · exact prime_2113665811969985527411

private theorem prime_16451 : Nat.Prime 16451 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 5, 5, 7, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_47

private theorem prime_28328623 : Nat.Prime 28328623 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 3, 7, 41, 16451] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_16451

private theorem prime_219451 : Nat.Prime 219451 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 5, 7, 11, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_19

private theorem prime_10243 : Nat.Prime 10243 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 3, 3, 569] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_569

private theorem prime_2695711769 : Nat.Prime 2695711769 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 67, 491, 10243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_67
  · exact prime_491
  · exact prime_10243

private theorem prime_4732613147350553 : Nat.Prime 4732613147350553 := by
  apply prime_of_lucas_list (a := 3) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 219451, 2695711769] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_219451
  · exact prime_2695711769

private theorem prime_607329913862301809446691071 : Nat.Prime 607329913862301809446691071 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 5, 151, 28328623, 4732613147350553] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_151
  · exact prime_28328623
  · exact prime_4732613147350553

private theorem prime_67831601 : Nat.Prime 67831601 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 5, 5, 23, 73, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_23
  · exact prime_73
  · exact prime_101

private theorem prime_32909 : Nat.Prime 32909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 19, 433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_433

private theorem prime_11251 : Nat.Prime 11251 := by
  apply prime_of_lucas_list (a := 13) (fuel := 14) (by decide +kernel)
    [2, 3, 3, 5, 5, 5, 5] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_5

private theorem prime_10598443 : Nat.Prime 10598443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 157, 11251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_157
  · exact prime_11251

private theorem prime_42393773 : Nat.Prime 42393773 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 10598443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_10598443

private theorem prime_5580546702629 : Nat.Prime 5580546702629 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 2, 32909, 42393773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_32909
  · exact prime_42393773

private theorem prime_33740554153136517994770887 : Nat.Prime 33740554153136517994770887 := by
  apply prime_of_lucas_list (a := 5) (fuel := 85) (by decide +kernel)
    [2, 41, 1087, 67831601, 5580546702629] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_1087
  · exact prime_67831601
  · exact prime_5580546702629

private theorem prime_607329974756457323905875967 : Nat.Prime 607329974756457323905875967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 33740554153136517994770887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_33740554153136517994770887

private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 11, 1913, 8707] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_1913
  · exact prime_8707

private theorem prime_618970019642690137449562111 : Nat.Prime 618970019642690137449562111 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_23
  · exact prime_89
  · exact prime_353
  · exact prime_397
  · exact prime_683
  · exact prime_2113
  · exact prime_2931542417

private theorem prime_83383 : Nat.Prime 83383 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 13, 1069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_1069

private theorem prime_333533 : Nat.Prime 333533 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 83383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_83383

private theorem prime_4669463 : Nat.Prime 4669463 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 7, 333533] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_333533

private theorem prime_20060013049 : Nat.Prime 20060013049 := by
  apply prime_of_lucas_list (a := 11) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 3, 179, 4669463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_179
  · exact prime_4669463

private theorem prime_5949398670072421 : Nat.Prime 5949398670072421 := by
  apply prime_of_lucas_list (a := 6) (fuel := 53) (by decide +kernel)
    [2, 2, 3, 5, 4943, 20060013049] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_4943
  · exact prime_20060013049

private theorem prime_12786340532543585909623 : Nat.Prime 12786340532543585909623 := by
  apply prime_of_lucas_list (a := 7) (fuel := 74) (by decide +kernel)
    [2, 3, 3, 7, 37, 461, 5949398670072421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_461
  · exact prime_5949398670072421

private theorem prime_659391581263272725359258111 : Nat.Prime 659391581263272725359258111 := by
  apply prime_of_lucas_list (a := 6) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 3, 5, 191, 12786340532543585909623] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_191
  · exact prime_12786340532543585909623

private theorem prime_261169 : Nat.Prime 261169 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 3, 5441] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5441

private theorem prime_91967 : Nat.Prime 91967 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 7, 6569] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_6569

private theorem prime_15803 : Nat.Prime 15803 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 7901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7901

private theorem prime_94819 : Nat.Prime 94819 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 15803] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_15803

private theorem prime_15360679 : Nat.Prime 15360679 := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide +kernel)
    [2, 3, 3, 3, 3, 94819] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_94819

private theorem prime_19923141498679343719 : Nat.Prime 19923141498679343719 := by
  apply prime_of_lucas_list (a := 3) (fuel := 65) (by decide +kernel)
    [2, 3, 3, 3, 91967, 261169, 15360679] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_91967
  · exact prime_261169
  · exact prime_15360679

private theorem prime_7551468322244431649812571 : Nat.Prime 7551468322244431649812571 := by
  apply prime_of_lucas_list (a := 2) (fuel := 83) (by decide +kernel)
    [2, 5, 29, 1307, 19923141498679343719] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_1307
  · exact prime_19923141498679343719

private theorem prime_679632149001998848483131391 : Nat.Prime 679632149001998848483131391 := by
  apply prime_of_lucas_list (a := 6) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 7551468322244431649812571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7551468322244431649812571

private theorem prime_209506250783 : Nat.Prime 209506250783 := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide +kernel)
    [2, 19, 79, 263, 443, 599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_79
  · exact prime_263
  · exact prime_443
  · exact prime_599

private theorem prime_4851326743131149 : Nat.Prime 4851326743131149 := by
  apply prime_of_lucas_list (a := 2) (fuel := 53) (by decide +kernel)
    [2, 2, 7, 827, 209506250783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_827
  · exact prime_209506250783

private theorem prime_679632149881141779582943231 : Nat.Prime 679632149881141779582943231 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 5, 41, 43, 757, 3499, 4851326743131149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_43
  · exact prime_757
  · exact prime_3499
  · exact prime_4851326743131149

private theorem prime_1612073 : Nat.Prime 1612073 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 7, 11, 2617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_2617

private theorem prime_35750865841 : Nat.Prime 35750865841 := by
  apply prime_of_lucas_list (a := 7) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 47, 503, 6301] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_47
  · exact prime_503
  · exact prime_6301

private theorem prime_249827050496909 : Nat.Prime 249827050496909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 1747, 35750865841] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_1747
  · exact prime_35750865841

private theorem prime_702586207232184862086268927 : Nat.Prime 702586207232184862086268927 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 479, 607, 1612073, 249827050496909] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_479
  · exact prime_607
  · exact prime_1612073
  · exact prime_249827050496909

private theorem prime_12841 : Nat.Prime 12841 := by
  apply prime_of_lucas_list (a := 21) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 5, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_107

private theorem prime_73693 : Nat.Prime 73693 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 3, 23, 89] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_23
  · exact prime_89

private theorem prime_5554683569 : Nat.Prime 5554683569 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 7, 673, 73693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_673
  · exact prime_73693

private theorem prime_30097 : Nat.Prime 30097 := by
  apply prime_of_lucas_list (a := 10) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 11, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_19

private theorem prime_5899013 : Nat.Prime 5899013 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 7, 7, 30097] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_30097

private theorem prime_52701782143 : Nat.Prime 52701782143 := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide +kernel)
    [2, 3, 1489, 5899013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1489
  · exact prime_5899013

private theorem prime_789410258540119564979535871 : Nat.Prime 789410258540119564979535871 := by
  apply prime_of_lucas_list (a := 6) (fuel := 90) (by decide +kernel)
    [2, 3, 5, 7, 12841, 5554683569, 52701782143] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_12841
  · exact prime_5554683569
  · exact prime_52701782143

private theorem prime_325756267 : Nat.Prime 325756267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 11, 1283, 3847] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1283
  · exact prime_3847

private theorem prime_9074266573553 : Nat.Prime 9074266573553 := by
  apply prime_of_lucas_list (a := 3) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 2, 1741, 325756267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1741
  · exact prime_325756267

private theorem prime_3720449295156731 : Nat.Prime 3720449295156731 := by
  apply prime_of_lucas_list (a := 6) (fuel := 52) (by decide +kernel)
    [2, 5, 41, 9074266573553] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41
  · exact prime_9074266573553

private theorem prime_245549653480344247 : Nat.Prime 245549653480344247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 58) (by decide +kernel)
    [2, 3, 11, 3720449295156731] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_3720449295156731

private theorem prime_982198613921376989 : Nat.Prime 982198613921376989 := by
  apply prime_of_lucas_list (a := 2) (fuel := 60) (by decide +kernel)
    [2, 2, 245549653480344247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_245549653480344247

private theorem prime_803878638496515242099620351 : Nat.Prime 803878638496515242099620351 := by
  apply prime_of_lucas_list (a := 6) (fuel := 90) (by decide +kernel)
    [2, 3, 5, 5, 13, 29, 41, 353, 982198613921376989] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_13
  · exact prime_29
  · exact prime_41
  · exact prime_353
  · exact prime_982198613921376989

private theorem prime_163703669 : Nat.Prime 163703669 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 73, 103, 5443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_73
  · exact prime_103
  · exact prime_5443

private theorem prime_46881354491 : Nat.Prime 46881354491 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 5, 19, 233, 739, 1433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_233
  · exact prime_739
  · exact prime_1433

private theorem prime_281288126947 : Nat.Prime 281288126947 := by
  apply prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 3, 46881354491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_46881354491

private theorem prime_816071999521122911442833407 : Nat.Prime 816071999521122911442833407 := by
  apply prime_of_lucas_list (a := 5) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 113, 8713, 163703669, 281288126947] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_113
  · exact prime_8713
  · exact prime_163703669
  · exact prime_281288126947

private theorem prime_19889 : Nat.Prime 19889 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 11, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_113

private theorem prime_39779 : Nat.Prime 39779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 19889] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_19889

private theorem prime_79559 : Nat.Prime 79559 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 39779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_39779

private theorem prime_159119 : Nat.Prime 159119 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 79559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_79559

private theorem prime_6362357 : Nat.Prime 6362357 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 7, 7, 11, 13, 227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_227

private theorem prime_42945909751 : Nat.Prime 42945909751 := by
  apply prime_of_lucas_list (a := 21) (fuel := 36) (by decide +kernel)
    [2, 3, 3, 3, 5, 5, 5, 6362357] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_6362357

private theorem prime_94179437764791243559 : Nat.Prime 94179437764791243559 := by
  apply prime_of_lucas_list (a := 6) (fuel := 67) (by decide +kernel)
    [2, 3, 2297, 159119, 42945909751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2297
  · exact prime_159119
  · exact prime_42945909751

private theorem prime_835078714922249829600861511 : Nat.Prime 835078714922249829600861511 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 83, 1187, 94179437764791243559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_83
  · exact prime_1187
  · exact prime_94179437764791243559

private theorem prime_101581 : Nat.Prime 101581 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 5, 1693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1693

private theorem prime_1625297 : Nat.Prime 1625297 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 101581] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_101581

private theorem prime_383570093 : Nat.Prime 383570093 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 59, 1625297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_59
  · exact prime_1625297

private theorem prime_247729 : Nat.Prime 247729 := by
  apply prime_of_lucas_list (a := 14) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 3, 13, 397] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_397

private theorem prime_4151442583 : Nat.Prime 4151442583 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 3, 3, 7, 7, 19, 247729] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_19
  · exact prime_247729

private theorem prime_16605770333 : Nat.Prime 16605770333 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 4151442583] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4151442583

private theorem prime_883389053016300650687069311 : Nat.Prime 883389053016300650687069311 := by
  apply prime_of_lucas_list (a := 7) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 179, 8609, 383570093, 16605770333] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_179
  · exact prime_8609
  · exact prime_383570093
  · exact prime_16605770333

private theorem prime_23269 : Nat.Prime 23269 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 7, 277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_277

private theorem prime_2875190425433 : Nat.Prime 2875190425433 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 13, 37, 163, 197, 23269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_37
  · exact prime_163
  · exact prime_197
  · exact prime_23269

private theorem prime_3718713792446533541 : Nat.Prime 3718713792446533541 := by
  apply prime_of_lucas_list (a := 7) (fuel := 62) (by decide +kernel)
    [2, 2, 5, 11, 5879, 2875190425433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_5879
  · exact prime_2875190425433

private theorem prime_933046115322072966024729601 : Nat.Prime 933046115322072966024729601 := by
  apply prime_of_lucas_list (a := 17) (fuel := 90) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 11, 3718713792446533541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_11
  · exact prime_11
  · exact prime_3718713792446533541

private theorem prime_17977 : Nat.Prime 17977 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 7, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_107

private theorem prime_7109101 : Nat.Prime 7109101 := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 3, 3, 5, 5, 2633] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_2633

private theorem prime_62723 : Nat.Prime 62723 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 11, 2851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_2851

private theorem prime_1505353 : Nat.Prime 1505353 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 3, 62723] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_62723

private theorem prime_51182003 : Nat.Prime 51182003 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 17, 1505353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_1505353

private theorem prime_1023640061 : Nat.Prime 1023640061 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 5, 51182003] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_51182003

private theorem prime_174098654294759 : Nat.Prime 174098654294759 := by
  apply prime_of_lucas_list (a := 17) (fuel := 48) (by decide +kernel)
    [2, 277, 307, 1023640061] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_277
  · exact prime_307
  · exact prime_1023640061

private theorem prime_934494193883061501619601407 : Nat.Prime 934494193883061501619601407 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 7, 17977, 7109101, 174098654294759] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17977
  · exact prime_7109101
  · exact prime_174098654294759

private theorem prime_4549627 : Nat.Prime 4549627 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 3, 3, 19, 53, 251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_53
  · exact prime_251

private theorem prime_349381 : Nat.Prime 349381 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 3, 3, 5, 647] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_647

private theorem prime_191225305207 : Nat.Prime 191225305207 := by
  apply prime_of_lucas_list (a := 12) (fuel := 38) (by decide +kernel)
    [2, 3, 3, 13, 2339, 349381] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_2339
  · exact prime_349381

private theorem prime_1873988210300578777507 : Nat.Prime 1873988210300578777507 := by
  apply prime_of_lucas_list (a := 2) (fuel := 71) (by decide +kernel)
    [2, 3, 359, 4549627, 191225305207] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_359
  · exact prime_4549627
  · exact prime_191225305207

private theorem prime_934494204877748416664305663 : Nat.Prime 934494204877748416664305663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 7, 31, 383, 1873988210300578777507] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_383
  · exact prime_1873988210300578777507

private theorem prime_21937 : Nat.Prime 21937 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 457] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_457

private theorem prime_11831 : Nat.Prime 11831 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 5, 7, 13, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_13

private theorem prime_4850711 : Nat.Prime 4850711 := by
  apply prime_of_lucas_list (a := 13) (fuel := 23) (by decide +kernel)
    [2, 5, 41, 11831] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41
  · exact prime_11831

private theorem prime_11205142411 : Nat.Prime 11205142411 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 3, 5, 7, 11, 4850711] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_4850711

private theorem prime_988553025691618863810990871 : Nat.Prime 988553025691618863810990871 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 61, 73, 1093, 9181, 21937, 11205142411] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_73
  · exact prime_1093
  · exact prime_9181
  · exact prime_21937
  · exact prime_11205142411

private theorem prime_9596557 : Nat.Prime 9596557 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 3, 3, 3, 1097] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_1097

private theorem prime_7926756083 : Nat.Prime 7926756083 := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide +kernel)
    [2, 7, 59, 9596557] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_59
  · exact prime_9596557

private theorem prime_12113 : Nat.Prime 12113 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_757

private theorem prime_134330489 : Nat.Prime 134330489 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 23, 439, 1663] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_439
  · exact prime_1663

private theorem prime_20785152954144919 : Nat.Prime 20785152954144919 := by
  apply prime_of_lucas_list (a := 3) (fuel := 55) (by decide +kernel)
    [2, 3, 2129, 12113, 134330489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2129
  · exact prime_12113
  · exact prime_134330489

private theorem prime_988553025692121940480753663 : Nat.Prime 988553025692121940480753663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 7926756083, 20785152954144919] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7926756083
  · exact prime_20785152954144919

private theorem prime_548749 : Nat.Prime 548749 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 3, 3, 5081] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5081

private theorem prime_4329757 : Nat.Prime 4329757 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 3, 43, 2797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_43
  · exact prime_2797

private theorem prime_471960087309797 : Nat.Prime 471960087309797 := by
  apply prime_of_lucas_list (a := 2) (fuel := 49) (by decide +kernel)
    [2, 2, 53, 61, 8429, 4329757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_53
  · exact prime_61
  · exact prime_8429
  · exact prime_4329757

private theorem prime_1044121563403414393511217151 : Nat.Prime 1044121563403414393511217151 := by
  apply prime_of_lucas_list (a := 11) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 5, 17, 17, 31, 548749, 471960087309797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_17
  · exact prime_17
  · exact prime_31
  · exact prime_548749
  · exact prime_471960087309797

private def group1 : Finset ℕ :=
  {202913604079687311403, 222800780807521697791, 314422407899058274303,
    342821937246779184127, 383634630657928331263, 421232720687428272127,
    487300670404803166207, 498650091216252698623, 527497616439822516223,
    574669824898593973831, 648147725985517666303, 842465452428012702013,
    891203123142730227457, 921302829984080986111, 935394667426513682431,
    942757631008264484863, 1197513616878056488663, 1360574061077725959937,
    1371287748987116736511, 1534538522631621049663, 1545350439897193424527,
    1684930904856882839551, 1729323243444820508671, 1994594657339799240703,
    2190080839788595206463, 2450808588881491496767, 2721148123422585257983,
    3011361496229313396223, 4380161736887551497871, 4633559988187553595391}

private theorem prime_of_mem_group1 {p : ℕ} (hp : p ∈ group1) : p.Prime := by
  simp only [group1, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_202913604079687311403
  · exact prime_222800780807521697791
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
    87762156118087246450687, 96363567882850084585471, 101141889185838745468927}

private theorem prime_of_mem_group2 {p : ℕ} (hp : p ∈ group2) : p.Prime := by
  simp only [group2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_96363567882850084585471
  · exact prime_101141889185838745468927

private def group3 : Finset ℕ :=
  {103892062574753683079167, 107835577906855462346497, 114073671855294082177663,
    148273919618275713844207, 156608692452209862791167, 165925815675259499577343,
    228147346695684972445471, 241345950371531281301503, 249497943131077687665343,
    264999785091355018394623, 296547835363798594927867, 313703467884924846486031,
    331851631195988541304831, 331851635704416170934271, 371358322303947430166527,
    407753232717003907530751, 415567061348713106505727, 442706750321874050220031,
    456295952696918576534533, 540157559966330609481727, 560660694985880372854783,
    593095678509320931910591, 627406998753661823172607, 658515961526949865406407,
    742716643947270102843391, 742716644607516903211183, 753362440862735168443087,
    785683723539058710806527, 836992449827293126197247, 884853459267654991628287}

private theorem prime_of_mem_group3 {p : ℕ} (hp : p ∈ group3) : p.Prime := by
  simp only [group3, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_753362440862735168443087
  · exact prime_785683723539058710806527
  · exact prime_836992449827293126197247
  · exact prime_884853459267654991628287

private def group4 : Finset ℕ :=
  {1159193297435673647611903, 1176923785993362137022463, 1176923801435214492729343,
    1184353236669837087358207, 1254813997384964160260863, 1377791971544535448930687,
    1571367447174874444857343, 1631012930868015630123007, 1686099172564303536038911,
    1725364309386117604118881, 1725369245707127747109217, 2242643034364510981495027,
    2509627993847287801106431, 3450738447869656377342463, 3831376557779000043241471,
    3991967090097243002645503, 4351706402159323605860023, 4571237672707195751309311,
    4571250749223168055967743, 4603458474050112194084863, 4744764790175243696918527,
    5019255989722787800875007, 5488954748883709128637567, 5829995856699950735089663,
    5941733159264131500474367, 8016244302962432260748287, 8766399196837563861244543,
    9142501494189027094956031, 10038511966094325575989423, 11233557110137749323644927}

private theorem prime_of_mem_group4 {p : ℕ} (hp : p ∈ group4) : p.Prime := by
  simp only [group4, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_5941733159264131500474367
  · exact prime_8016244302962432260748287
  · exact prime_8766399196837563861244543
  · exact prime_9142501494189027094956031
  · exact prime_10038511966094325575989423
  · exact prime_11233557110137749323644927

private def group5 : Finset ℕ :=
  {12751124992517545491294271, 13048104926408262818290303, 14601470505189229218258943,
    14601471969570492046671871, 16032488606509182822907903, 16339717793622061884637183,
    18830780822963431883669503, 19479097012963031910017641, 20077023960127395231432703,
    23137787189699336612500591, 23766864597505683662305483, 29202859994955285037481983,
    32909782966851204869084521, 34813654710003973467766783, 36570005976756108379824127,
    44089343087818259057983903, 47533865212625286581977087, 50283614423194285887193087,
    55211815162542928411664383, 57949404614371588155763903, 64848423030392617098543103,
    67839944983386884709023743, 73139802792869920004636671, 75916245853132440301534207,
    84954017586173066574036991, 89868713992021607878971823, 90501903162139235714057791,
    102009008835928015839936511, 116811775605461243066058751, 116811775713619214015135743}

private theorem prime_of_mem_group5 {p : ℕ} (hp : p ∈ group5) : p.Prime := by
  simp only [group5, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_73139802792869920004636671
  · exact prime_75916245853132440301534207
  · exact prime_84954017586173066574036991
  · exact prime_89868713992021607878971823
  · exact prime_90501903162139235714057791
  · exact prime_102009008835928015839936511
  · exact prime_116811775605461243066058751
  · exact prime_116811775713619214015135743

private def group6 : Finset ℕ :=
  {116811775763756626869223423, 116811775767954492168863743, 123569128211515238265139201,
    143529139799562334590992383, 160616189563761246288478207, 160616191606226419270811647,
    166040881230966515980370431, 178333163416622547467239423, 186559864973435279299837951,
    197352584434708387771749433, 201135032872158596089032703, 226665207563033707534554223,
    228306211678637175461031103, 231798281745511544021725183, 261436258901845949930336767,
    276560670199218069622419967, 303664114478792846756941567, 318228745278909756353188351,
    321232379147302391181737983, 359473791459685361462018047, 359474856157593020610089983,
    362007607898828796187717807, 364627421377563821526454591, 379958262726868532398648681,
    433388237735534888167321003, 522872517338612070588186751, 553121341147707133736910847,
    553121341405555804589785087, 574116609229254982155666367, 602584986334523174009601991}

private theorem prime_of_mem_group6 {p : ℕ} (hp : p ∈ group6) : p.Prime := by
  simp only [group6, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private def group7 : Finset ℕ :=
  {607329913862301809446691071, 607329974756457323905875967, 618970019642690137449562111,
    659391581263272725359258111, 679632149001998848483131391, 679632149881141779582943231,
    702586207232184862086268927, 789410258540119564979535871, 803878638496515242099620351,
    816071999521122911442833407, 835078714922249829600861511, 883389053016300650687069311,
    933046115322072966024729601, 934494193883061501619601407, 934494204877748416664305663,
    988553025691618863810990871, 988553025692121940480753663, 1044121563403414393511217151}

private theorem prime_of_mem_group7 {p : ℕ} (hp : p ∈ group7) : p.Prime := by
  simp only [group7, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- The seventh-prime candidates supported only by core factors. -/
def seventhCorePrimes : Finset ℕ :=
  group1 ∪ group2 ∪ group3 ∪ group4 ∪ group5 ∪ group6 ∪ group7

theorem prime_of_mem_seventhCorePrimes {p : ℕ} (hp : p ∈ seventhCorePrimes) : p.Prime := by
  simp only [seventhCorePrimes, Finset.mem_union] at hp
  rcases hp with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact prime_of_mem_group1 h1
  · exact prime_of_mem_group2 h2
  · exact prime_of_mem_group3 h3
  · exact prime_of_mem_group4 h4
  · exact prime_of_mem_group5 h5
  · exact prime_of_mem_group6 h6
  · exact prime_of_mem_group7 h7

end OMA.Erdos1052Z11SeventhCorePrimes
