import Erdos1052Z11FourCoreSuccessorData2446

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000

def fourCoreTerminalBaseBlock0 : List ℕ := fourCoreBaseTreeBlock0.toList

def fourCoreTerminalBaseBlock1 : List ℕ := fourCoreBaseTreeBlock1.toList

def fourCoreTerminalBaseBlock2 : List ℕ := fourCoreBaseTreeBlock2.toList

def fourCoreTerminalBaseBlock3 : List ℕ := fourCoreBaseTreeBlock3.toList

def fourCoreTerminalBaseBlock4 : List ℕ := fourCoreBaseTreeBlock4.toList

def fourCoreTerminalBaseBlock5 : List ℕ := fourCoreBaseTreeBlock5.toList

def fourCoreTerminalBaseBlock6 : List ℕ := fourCoreBaseTreeBlock6.toList

def fourCoreTerminalBaseBlock7 : List ℕ := fourCoreBaseTreeBlock7.toList

def fourCoreTerminalBaseBlock8 : List ℕ := fourCoreBaseTreeBlock8.toList

def fourCoreTerminalBaseBlock9 : List ℕ := fourCoreBaseTreeBlock9.toList

def fourCoreTerminalBaseBlock10 : List ℕ := fourCoreBaseTreeBlock10.toList

def fourCoreTerminalBaseBlock11 : List ℕ := fourCoreBaseTreeBlock11.toList

def fourCoreTerminalBaseBlock12 : List ℕ := fourCoreBaseTreeBlock12.toList

def fourCoreTerminalBaseBlock13 : List ℕ := fourCoreBaseTreeBlock13.toList

def fourCoreTerminalBaseBlock14 : List ℕ := fourCoreBaseTreeBlock14.toList

def fourCoreTerminalBaseBlock15 : List ℕ := fourCoreBaseTreeBlock15.toList

def fourCoreTerminalBaseBlock16 : List ℕ := fourCoreBaseTreeBlock16.toList

def fourCoreTerminalBaseBlock17 : List ℕ := fourCoreBaseTreeBlock17.toList

def fourCoreTerminalBaseBlock18 : List ℕ := fourCoreBaseTreeBlock18.toList

def fourCoreTerminalBaseBlock19 : List ℕ := fourCoreBaseTreeBlock19.toList

def fourCoreTerminalBaseBlock20 : List ℕ := fourCoreBaseTreeBlock20.toList

def fourCoreTerminalBaseBlock21 : List ℕ := fourCoreBaseTreeBlock21.toList

def fourCoreTerminalBaseBlock22 : List ℕ := fourCoreBaseTreeBlock22.toList

def fourCoreTerminalBaseBlock23 : List ℕ := fourCoreBaseTreeBlock23.toList

def fourCoreTerminalBaseBlock24 : List ℕ := fourCoreBaseTreeBlock24.toList

def fourCoreTerminalBaseBlock25 : List ℕ := fourCoreBaseTreeBlock25.toList

def fourCoreTerminalBaseBlock26 : List ℕ := fourCoreBaseTreeBlock26.toList

def fourCoreTerminalBaseBlock27 : List ℕ := fourCoreBaseTreeBlock27.toList

def fourCoreTerminalBaseBlock28 : List ℕ := fourCoreBaseTreeBlock28.toList

def fourCoreTerminalBaseBlock29 : List ℕ := fourCoreBaseTreeBlock29.toList

def fourCoreTerminalBaseBlock30 : List ℕ := fourCoreBaseTreeBlock30.toList

def fourCoreTerminalBaseBlock31 : List ℕ := fourCoreBaseTreeBlock31.toList

def fourCoreTerminalBaseBlock32 : List ℕ := fourCoreBaseTreeBlock32.toList

def fourCoreTerminalBaseBlock33 : List ℕ := fourCoreBaseTreeBlock33.toList

def fourCoreTerminalBaseBlock34 : List ℕ := fourCoreBaseTreeBlock34.toList

def fourCoreTerminalBaseBlock35 : List ℕ := fourCoreBaseTreeBlock35.toList

def fourCoreTerminalBaseBlock36 : List ℕ := fourCoreBaseTreeBlock36.toList

def fourCoreTerminalBaseBlock37 : List ℕ := fourCoreBaseTreeBlock37.toList

def fourCoreTerminalBaseBlock38 : List ℕ := fourCoreBaseTreeBlock38.toList

def fourCoreTerminalBaseBlock39 : List ℕ := fourCoreBaseTreeBlock39.toList

def fourCoreTerminalBaseBlock40 : List ℕ := fourCoreBaseTreeBlock40.toList

def fourCoreTerminalBaseBlock41 : List ℕ := fourCoreBaseTreeBlock41.toList

def fourCoreTerminalBaseBlock42 : List ℕ := fourCoreBaseTreeBlock42.toList

def fourCoreTerminalBaseBlock43 : List ℕ := fourCoreBaseTreeBlock43.toList

def fourCoreTerminalBaseBlock44 : List ℕ := fourCoreBaseTreeBlock44.toList

def fourCoreTerminalBaseBlock45 : List ℕ := fourCoreBaseTreeBlock45.toList

def fourCoreTerminalBaseBlock46 : List ℕ := fourCoreBaseTreeBlock46.toList

def fourCoreTerminalBaseBlock47 : List ℕ := fourCoreBaseTreeBlock47.toList

def fourCoreTerminalBaseBlocks2446 : List (List ℕ) :=
  [fourCoreTerminalBaseBlock0, fourCoreTerminalBaseBlock1, fourCoreTerminalBaseBlock2,
   fourCoreTerminalBaseBlock3, fourCoreTerminalBaseBlock4, fourCoreTerminalBaseBlock5,
   fourCoreTerminalBaseBlock6, fourCoreTerminalBaseBlock7, fourCoreTerminalBaseBlock8,
   fourCoreTerminalBaseBlock9, fourCoreTerminalBaseBlock10, fourCoreTerminalBaseBlock11,
   fourCoreTerminalBaseBlock12, fourCoreTerminalBaseBlock13, fourCoreTerminalBaseBlock14,
   fourCoreTerminalBaseBlock15, fourCoreTerminalBaseBlock16, fourCoreTerminalBaseBlock17,
   fourCoreTerminalBaseBlock18, fourCoreTerminalBaseBlock19, fourCoreTerminalBaseBlock20,
   fourCoreTerminalBaseBlock21, fourCoreTerminalBaseBlock22, fourCoreTerminalBaseBlock23,
   fourCoreTerminalBaseBlock24, fourCoreTerminalBaseBlock25, fourCoreTerminalBaseBlock26,
   fourCoreTerminalBaseBlock27, fourCoreTerminalBaseBlock28, fourCoreTerminalBaseBlock29,
   fourCoreTerminalBaseBlock30, fourCoreTerminalBaseBlock31, fourCoreTerminalBaseBlock32,
   fourCoreTerminalBaseBlock33, fourCoreTerminalBaseBlock34, fourCoreTerminalBaseBlock35,
   fourCoreTerminalBaseBlock36, fourCoreTerminalBaseBlock37, fourCoreTerminalBaseBlock38,
   fourCoreTerminalBaseBlock39, fourCoreTerminalBaseBlock40, fourCoreTerminalBaseBlock41,
   fourCoreTerminalBaseBlock42, fourCoreTerminalBaseBlock43, fourCoreTerminalBaseBlock44,
   fourCoreTerminalBaseBlock45, fourCoreTerminalBaseBlock46, fourCoreTerminalBaseBlock47]

theorem four_core_terminal_bases_eq_blocks2446 :
    fourCoreTerminalBases2446 = fourCoreTerminalBaseBlocks2446.flatten := by
  simp only [fourCoreTerminalBases2446, fourCoreTerminalBaseTree2446,
    fourCoreTerminalBaseBlocks2446, CoreTree.toList, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    fourCoreTerminalBaseBlock0, fourCoreTerminalBaseBlock1, fourCoreTerminalBaseBlock2,
    fourCoreTerminalBaseBlock3, fourCoreTerminalBaseBlock4, fourCoreTerminalBaseBlock5,
    fourCoreTerminalBaseBlock6, fourCoreTerminalBaseBlock7, fourCoreTerminalBaseBlock8,
    fourCoreTerminalBaseBlock9, fourCoreTerminalBaseBlock10, fourCoreTerminalBaseBlock11,
    fourCoreTerminalBaseBlock12, fourCoreTerminalBaseBlock13, fourCoreTerminalBaseBlock14,
    fourCoreTerminalBaseBlock15, fourCoreTerminalBaseBlock16, fourCoreTerminalBaseBlock17,
    fourCoreTerminalBaseBlock18, fourCoreTerminalBaseBlock19, fourCoreTerminalBaseBlock20,
    fourCoreTerminalBaseBlock21, fourCoreTerminalBaseBlock22, fourCoreTerminalBaseBlock23,
    fourCoreTerminalBaseBlock24, fourCoreTerminalBaseBlock25, fourCoreTerminalBaseBlock26,
    fourCoreTerminalBaseBlock27, fourCoreTerminalBaseBlock28, fourCoreTerminalBaseBlock29,
    fourCoreTerminalBaseBlock30, fourCoreTerminalBaseBlock31, fourCoreTerminalBaseBlock32,
    fourCoreTerminalBaseBlock33, fourCoreTerminalBaseBlock34, fourCoreTerminalBaseBlock35,
    fourCoreTerminalBaseBlock36, fourCoreTerminalBaseBlock37, fourCoreTerminalBaseBlock38,
    fourCoreTerminalBaseBlock39, fourCoreTerminalBaseBlock40, fourCoreTerminalBaseBlock41,
    fourCoreTerminalBaseBlock42, fourCoreTerminalBaseBlock43, fourCoreTerminalBaseBlock44,
    fourCoreTerminalBaseBlock45, fourCoreTerminalBaseBlock46, fourCoreTerminalBaseBlock47]

#print axioms four_core_terminal_bases_eq_blocks2446

end OMA.Erdos1052Z11FourCoreSuccessorData2446
