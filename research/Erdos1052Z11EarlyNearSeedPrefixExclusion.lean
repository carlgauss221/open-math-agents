import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11EarlyNearSeedPrefixExclusion

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

private def earlyElevenQuotients : List ℕ :=
  [3987588473121562689572386755255005015937653223738555418361431182586946258433489200556451928320735607479278639273880130298593528276427953398169499024438610157270893809829107340643683095671285915387546848577549966279378206887054542000381013875001338804163641387642893962668993861670517338807657427356509066985767046862192465456846707473752632945540541898485809287922124701540363432802967459756071315573063293675486082662967318371893729001465725899704096287224022610621705029385789209159196125019896230980154617910903206014789048175741809128696936985507515601433185837823628798400174195630068849402034918880579028271424207210892261651749827071803344100519403803868546598598520158857171736322378587807909192540801586090540163086530021751149824942409608309817210153665466982577525021142626217050938597796384581911633764907140196911282584691906392978394328726541407586032423481,
   58382282834972799338029314483688528438343180848756189880229713944255480169724715385347012682543890029104118557608878987701707847495181665702599635216805691312603156269707960574364164203723297087189073410023909056296376327033365549427578424143894601431759873556479610507436739128718044357482912393926649249738615333109359886753692644123212298955659073935730733784467827755252461019668246578288640131305219682702791736268504508282896086310459692897567673741246915042112383335237339811299790466416300717780443760833533839262526454341035827453251854404815535920583273851575749237376950398219838024095193247330557552921921817774673602843269218158272760975704591092439390750080933645827851391495944904095598487989876021951598527749886048458584586981819075264033773859816102091917543834549190443842792010336866663768229952005439622978088322474201499596671366885292748467100712185201,
   1214147476112513426964704984250996175313013050930673286092323298757111967374655450602854044845051789122116504307886742629043044756930930361753237727190586408630120500544395223127144438988869318657637862907358007843525804435218745560140450395743891217834170784493353869141970209096409905802496484204590617484589836514544475173990205620769568647498704984890341963022086457793666062408654967651880567321516720889531636082214575669181479312738378074695512003946914827713777908820135097898618029480981280578179453257633974451694802340928824207591531208977945144532533392045179186035082412189092241274028772627544280028508447692265624290348803009861746186673818041287631582225409919635446027195350564346979879384460615149116991730146594717881630319000853503658264295532265119659699307917641955529700124825062382129771887613919122852786126461294026532138740893322340033300382197765411863125777547805696380936567748213049665312393367038593281,
   55789748541907925197068585856708496212773173381521167096886315413994208341850055208266734094719396975558684968477170905424839111329370644602996498676738629644340461995301523317111878789380880145483636040506200992718782752393828209593643508702018766630817456021163616596165884546695799311548800668322047488820250325489252510193958153542211311561784901864964216421417850786154186569886276644710713927309546429590794071111058721232497402572505911710076515697430384969407551528201795685694994733421231129093022060002208202741760822543115650651234069886510157804162430851343935527868220649292225749771364265784697956956137473078462612522632968208138823734057816051895930290646030755406957154171446395694443431859620340833223603007774947781316014548497606044484173988672196206456590029753318124262245748026825344106329363292931746804500007061189607469550283199767859241447189717768097334220664930520225124162086015800880631892363430971173858378381943220961,
   35865875657010817264813148717786557756335516276117364526566267371542758238958137472031739878168721744256585333308284691528076229556089042675327988201927644003219172746010418234361320355083731735300549352521675033903723603516500187602283344448561697399842261832946284561503635012748290346743068866016668837047867882952300799993892023568169401428716364662802182958457878477307867462001471362275544531012604787944182499541185499458303997436856827217844918820574975991550651575813163916999727606443208770913994424488701699612174401231796607112461004521531473485431370937303585543843258717045296955275106579969906966326707888278104875495442201149677685498401522683674232945289937856967502020461394916727469938570685251748393010973168740084860568130931608617323882015416337618795366162736920861492236061617206642350128401542160496876838302537954447948584351054096032026518626974772713194035752112090485163764520976711220162202848516640955651678629326736503389126916237696370392812896558435382175585143141354870983936870646403835825666810111913987244521]

private def earlyBinaryIndices : List ℕ :=
  [2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251]

private theorem early_eleven_quotient_mem {e : ℕ} (he : e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ)) :
    (1 + 11 ^ e) / 122 ∈ earlyElevenQuotients :=
  (by decide +kernel : ∀ k ∈ ({838, 842, 898, 914, 1006} : Finset ℕ),
    (1 + 11 ^ k) / 122 ∈ earlyElevenQuotients) e he

private theorem early_binary_indices_eq :
    earlyBinaryIndices.toFinset = ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) := by
  decide +kernel

private theorem early_binary_indices_prime_odd : ∀ s ∈ earlyBinaryIndices, s.Prime ∧ Odd s := by
  intro s hs
  simp only [earlyBinaryIndices, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide +kernel

private def earlyBinaryCell (p s : ℕ) : Bool :=
  if (p - 1) % (4 * s) = 0 then decide ((2 ^ (2 * s) + 1) % p ≠ 0) else true

private def earlySeedCell (p : ℕ) : Bool :=
  (decide (5 < p) && earlyElevenQuotients.all (fun y => decide (y % p ≠ 0))) &&
    earlyBinaryIndices.all (earlyBinaryCell p)

private def earlySeedTreeCheck : CoreTree → Bool
  | .leaf values => values.all earlySeedCell
  | .branch _ _ left right => earlySeedTreeCheck left && earlySeedTreeCheck right

private theorem early_cell_of_tree {tree : CoreTree} (hCheck : earlySeedTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : earlySeedCell p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem early_checked_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : earlySeedTreeCheck left = true) (hRight : earlySeedTreeCheck right = true) :
    earlySeedTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem early_near_part_1_checked : earlySeedTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem early_near_part_2_checked : earlySeedTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem early_near_part_3_checked : earlySeedTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem early_near_part_4_checked : earlySeedTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem early_near_part_5_checked : earlySeedTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem early_near_part_6_checked : earlySeedTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem early_near_part_7_checked : earlySeedTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem early_near_part_8_checked : earlySeedTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem early_near_tree_checked : earlySeedTreeCheck nearNinePrimeTree = true :=
  @early_checked_branch 7150 52976280099104918601852716301048997 _ _
    (@early_checked_branch 3575 155584290694644343131942246416383 _ _
      (@early_checked_branch 1787 555744822012244173745307767807 _ _
        early_near_part_1_checked
        early_near_part_2_checked)
      (@early_checked_branch 1788 3919552781254213051187031355534927 _ _
        early_near_part_3_checked
        early_near_part_4_checked))
    (@early_checked_branch 3575 2759365161742270170970266233944408063 _ _
      (@early_checked_branch 1787 439898402831351004766838391299663251 _ _
        early_near_part_5_checked
        early_near_part_6_checked)
      (@early_checked_branch 1788 12820296468332833691689467445196020543 _ _
        early_near_part_7_checked
        early_near_part_8_checked))

private theorem early_close_checked : ∀ p ∈ closePrimes, earlySeedCell p = true := by
  decide +kernel

private theorem early_cell_of_catalog {p : ℕ} (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    earlySeedCell p = true :=
  hCat.elim (early_close_checked p) (early_cell_of_tree early_near_tree_checked)

/-- The five normalized eleven seeds avoid both close primes and the near prefix catalog. -/
theorem early_near_prime_not_dvd_eleven {e p : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (he : e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ)) : ¬ p ∣ (1 + 11 ^ e) / 122 := by
  have hCell := early_cell_of_catalog hCat
  have hQuotients := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).2
  have hNonzero := List.all_eq_true.mp hQuotients ((1 + 11 ^ e) / 122) (early_eleven_quotient_mem he)
  exact fun hDvd => (of_decide_eq_true hNonzero) (Nat.dvd_iff_mod_eq_zero.mp hDvd)

/-- A prime in the near prefix cannot divide the normalized binary seed at any
of the eleven listed half-indices. -/
theorem early_near_prime_not_dvd_binary {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ)) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  have hsList : s ∈ earlyBinaryIndices := List.mem_toFinset.mp (early_binary_indices_eq.symm ▸ hs)
  obtain ⟨hsPrime, hsOdd⟩ := early_binary_indices_prime_odd s hsList
  have hCell := early_cell_of_catalog hCat
  have hpLo : 5 < p := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).1
  have hBinary := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hCell).2 s hsList
  have hm4 : (2 * s) % 4 = 2 := by
    have hOdd := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime hpLo hsPrime hsOdd hRaw)
  rw [earlyBinaryCell, if_pos hOrder] at hBinary
  exact (of_decide_eq_true hBinary) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

#print axioms early_near_prime_not_dvd_eleven
#print axioms early_near_prime_not_dvd_binary

end OMA.Erdos1052Z11EarlyNearSeedPrefixExclusion
