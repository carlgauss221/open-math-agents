import Erdos1052Z11TerminalWindow2458Kernel

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

private def upperBlockBounds2458 : List (ℕ × List ℕ) :=
  [(1, pairCoreTerminalBaseBlock0),
   (4464112057709485886209, pairCoreTerminalBaseBlock1),
   (65156003041830136266544219789, pairCoreTerminalBaseBlock2),
   (20915521146832329021151030838250187, pairCoreTerminalBaseBlock3),
   (25364273089539473407, pairCoreTerminalBaseBlock4),
   (30168330516741023596543, pairCoreTerminalBaseBlock5),
   (885413500643748100440061, pairCoreTerminalBaseBlock6),
   (16032488606509182822907903, pairCoreTerminalBaseBlock7),
   (166040881231051011640868863, pairCoreTerminalBaseBlock8),
   (1255684164232504465035671071, pairCoreTerminalBaseBlock9),
   (5139717611178090846084979711, pairCoreTerminalBaseBlock10),
   (23006388475225300045215563263, pairCoreTerminalBaseBlock11),
   (70799531666942541915315826687, pairCoreTerminalBaseBlock12),
   (267710729115490252728664489981, pairCoreTerminalBaseBlock13),
   (587893733344414477752693751807, pairCoreTerminalBaseBlock14),
   (1809180783094999839094863822847, pairCoreTerminalBaseBlock15),
   (4531157062623877284127251041791, pairCoreTerminalBaseBlock16),
   (10020602629238909160051996003331, pairCoreTerminalBaseBlock17),
   (22235612814239112924214880468863, pairCoreTerminalBaseBlock18),
   (48905549219040390617267592267157, pairCoreTerminalBaseBlock19),
   (109455435941079527367229607376127, pairCoreTerminalBaseBlock20),
   (226304422828573590009852372971743, pairCoreTerminalBaseBlock21),
   (486114839143354419376146322817023, pairCoreTerminalBaseBlock22),
   (926300548791094818370986204450751, pairCoreTerminalBaseBlock23),
   (1564977594207647596836703097465551, pairCoreTerminalBaseBlock24),
   (2547326541318728835849997657800703, pairCoreTerminalBaseBlock25),
   (4146303774473346850969000878233047, pairCoreTerminalBaseBlock26),
   (7410404390328758546804274695765773, pairCoreTerminalBaseBlock27),
   (14010295983424993643700921756649471, pairCoreTerminalBaseBlock28),
   (28020508976772912979998900967276543, pairCoreTerminalBaseBlock29),
   (50079138467081894478021618321680383, pairCoreTerminalBaseBlock30),
   (81514449363086831295063321321930751, pairCoreTerminalBaseBlock31),
   (137717634393309916272901294725215023, pairCoreTerminalBaseBlock32),
   (219949204301523451449894814508253007, pairCoreTerminalBaseBlock33),
   (344919658239953498582131110915866623, pairCoreTerminalBaseBlock34),
   (520746295178274744166885804903497727, pairCoreTerminalBaseBlock35),
   (847622810889179558879212850183667007, pairCoreTerminalBaseBlock36),
   (1590016649308149032729831008184925337, pairCoreTerminalBaseBlock37),
   (2939564276947799208559893169570511863, pairCoreTerminalBaseBlock38),
   (5216924690791446016950209140181172223, pairCoreTerminalBaseBlock39),
   (8813928601493066105627750296144421527, pairCoreTerminalBaseBlock40),
   (14324311706238894243421525791790333951, pairCoreTerminalBaseBlock41),
   (22074921295286192461988547157765351423, pairCoreTerminalBaseBlock42),
   (34980366269782967846973237697552530223, pairCoreTerminalBaseBlock43),
   (53013168874103357311937925147402245203, pairCoreTerminalBaseBlock44),
   (77109835431192881927339224627270105087, pairCoreTerminalBaseBlock45),
   (108495732102323780499552328596833828863, pairCoreTerminalBaseBlock46),
   (157811520319281058847956241756715851263, pairCoreTerminalBaseBlock47),
   (225227982249651714440621256345512087551, pairCoreTerminalBaseBlock48),
   (298363263131580071085477968726309470207, pairCoreTerminalBaseBlock49),
   (424105345428559910390860656116422384831, pairCoreTerminalBaseBlock50),
   (23006388475225300044677623387, pairCoreTerminalBaseBlock51),
   (202089028837783767103210237531, pairCoreTerminalBaseBlock52),
   (808356115271899245907331894437, pairCoreTerminalBaseBlock53),
   (1986489043642406017666917168283, pairCoreTerminalBaseBlock54),
   (9872751412233052747244495357557, pairCoreTerminalBaseBlock55),
   (41146254548887192040769987002587, pairCoreTerminalBaseBlock56),
   (106964189121232622248518052404187, pairCoreTerminalBaseBlock57),
   (301002422588778573590730335301211, pairCoreTerminalBaseBlock58),
   (699244143362126918218714026474271, pairCoreTerminalBaseBlock59),
   (1564977438534011089315209420862597, pairCoreTerminalBaseBlock60),
   (4552661639537594424534520065807451, pairCoreTerminalBaseBlock61),
   (12422002580668466443491608940621403, pairCoreTerminalBaseBlock62),
   (38528309567930655891325046054902747, pairCoreTerminalBaseBlock63),
   (105952852747442429768517932934999643, pairCoreTerminalBaseBlock64),
   (288645927759290110819115254502246491, pairCoreTerminalBaseBlock65),
   (896658851820737516813571603960147547, pairCoreTerminalBaseBlock66),
   (2759364884905038862490268150775205563, pairCoreTerminalBaseBlock67),
   (5879127964063671054110715334808809051, pairCoreTerminalBaseBlock68),
   (14346541628248411304637759689666871547, pairCoreTerminalBaseBlock69),
   (37295404117918801090071381172928097883, pairCoreTerminalBaseBlock70),
   (108327596410310486438838851657006034523, pairCoreTerminalBaseBlock71)]

private theorem upper_blocks_exact2458 :
    upperBlockBounds2458.map Prod.snd = pairCoreTerminalBaseBlocks2446 := rfl

private theorem checked_upper_block_bounds2458 :
    (upperBlockBounds2458.all fun row => row.2.all fun A => decide (row.1 ≤ A)) = true := by
  decide +kernel

def activeUpperBlocks2458 (cap : ℕ) : List (List ℕ) :=
  (upperBlockBounds2458.filter fun row => row.1 ≤ cap).map Prod.snd

/-- Every base below the cap belongs to a block with a sufficiently small minimum. -/
theorem active_upper_block_mem2458 {A cap : ℕ}
    (hA : A ∈ pairCoreTerminalBases2446) (hCap : A ≤ cap) :
    ∃ bases ∈ activeUpperBlocks2458 cap, A ∈ bases := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hInside⟩ := List.mem_flatten.mp hA
  rw [← upper_blocks_exact2458] at hBases
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hBases
  have hAll := List.all_eq_true.mp checked_upper_block_bounds2458 row hRow
  have hFloor := of_decide_eq_true (List.all_eq_true.mp hAll A hInside)
  have hRowMem : row ∈ upperBlockBounds2458.filter (fun row => row.1 ≤ cap) :=
    List.mem_filter.mpr ⟨hRow, decide_eq_true (hFloor.trans hCap)⟩
  exact ⟨row.2, List.mem_map.mpr ⟨row, hRowMem, rfl⟩, hInside⟩

#print axioms active_upper_block_mem2458

end OMA.Erdos1052Z11TerminalWindowAt2458
