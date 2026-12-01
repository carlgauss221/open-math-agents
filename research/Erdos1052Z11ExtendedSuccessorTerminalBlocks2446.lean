import Erdos1052Z11ExtendedSuccessorData2446

namespace OMA.Erdos1052Z11ExtendedSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000

def extendedTerminalBaseBlock0 : List ℕ := extendedBaseTreeBlock0.toList

def extendedTerminalBaseBlock1 : List ℕ := extendedBaseTreeBlock1.toList

def extendedTerminalBaseBlock2 : List ℕ := extendedBaseTreeBlock2.toList

def extendedTerminalBaseBlock3 : List ℕ := extendedBaseTreeBlock3.toList

def extendedTerminalBaseBlock4 : List ℕ := extendedBaseTreeBlock4.toList

def extendedTerminalBaseBlock5 : List ℕ := extendedBaseTreeBlock5.toList

def extendedTerminalBaseBlock6 : List ℕ := extendedBaseTreeBlock6.toList

def extendedTerminalBaseBlock7 : List ℕ := extendedBaseTreeBlock7.toList

def extendedTerminalBaseBlock8 : List ℕ := extendedBaseTreeBlock8.toList

def extendedTerminalBaseBlock9 : List ℕ := extendedBaseTreeBlock9.toList

def extendedTerminalBaseBlock10 : List ℕ := extendedBaseTreeBlock10.toList

def extendedTerminalBaseBlock11 : List ℕ := extendedBaseTreeBlock11.toList

def extendedTerminalBaseBlock12 : List ℕ := extendedBaseTreeBlock12.toList

def extendedTerminalBaseBlock13 : List ℕ := extendedBaseTreeBlock13.toList

def extendedTerminalBaseBlock14 : List ℕ := extendedBaseTreeBlock14.toList

def extendedTerminalBaseBlock15 : List ℕ := extendedBaseTreeBlock15.toList

def extendedTerminalBaseBlock16 : List ℕ := extendedBaseTreeBlock16.toList

def extendedTerminalBaseBlock17 : List ℕ := extendedBaseTreeBlock17.toList

def extendedTerminalBaseBlock18 : List ℕ := extendedBaseTreeBlock18.toList

def extendedTerminalBaseBlock19 : List ℕ := extendedBaseTreeBlock19.toList

def extendedTerminalBaseBlock20 : List ℕ := extendedBaseTreeBlock20.toList

def extendedTerminalBaseBlock21 : List ℕ := extendedBaseTreeBlock21.toList

def extendedTerminalBaseBlock22 : List ℕ := extendedBaseTreeBlock22.toList

def extendedTerminalBaseBlock23 : List ℕ := extendedBaseTreeBlock23.toList

def extendedTerminalBaseBlock24 : List ℕ := extendedBaseTreeBlock24.toList

def extendedTerminalBaseBlock25 : List ℕ := extendedBaseTreeBlock25.toList

def extendedTerminalBaseBlock26 : List ℕ := extendedBaseTreeBlock26.toList

def extendedTerminalBaseBlock27 : List ℕ := extendedBaseTreeBlock27.toList

def extendedTerminalBaseBlock28 : List ℕ := extendedBaseTreeBlock28.toList

def extendedTerminalBaseBlock29 : List ℕ := extendedBaseTreeBlock29.toList

def extendedTerminalBaseBlock30 : List ℕ := extendedBaseTreeBlock30.toList

def extendedTerminalBaseBlocks2446 : List (List ℕ) :=
  [extendedTerminalBaseBlock0, extendedTerminalBaseBlock1, extendedTerminalBaseBlock2,
   extendedTerminalBaseBlock3, extendedTerminalBaseBlock4, extendedTerminalBaseBlock5,
   extendedTerminalBaseBlock6, extendedTerminalBaseBlock7, extendedTerminalBaseBlock8,
   extendedTerminalBaseBlock9, extendedTerminalBaseBlock10, extendedTerminalBaseBlock11,
   extendedTerminalBaseBlock12, extendedTerminalBaseBlock13, extendedTerminalBaseBlock14,
   extendedTerminalBaseBlock15, extendedTerminalBaseBlock16, extendedTerminalBaseBlock17,
   extendedTerminalBaseBlock18, extendedTerminalBaseBlock19, extendedTerminalBaseBlock20,
   extendedTerminalBaseBlock21, extendedTerminalBaseBlock22, extendedTerminalBaseBlock23,
   extendedTerminalBaseBlock24, extendedTerminalBaseBlock25, extendedTerminalBaseBlock26,
   extendedTerminalBaseBlock27, extendedTerminalBaseBlock28, extendedTerminalBaseBlock29,
   extendedTerminalBaseBlock30]

theorem extended_terminal_bases_eq_blocks2446 :
    extendedTerminalBases2446 = extendedTerminalBaseBlocks2446.flatten := by
  simp only [extendedTerminalBases2446, extendedTerminalBaseTree2446,
    extendedTerminalBaseBlocks2446, CoreTree.toList, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc,
    extendedTerminalBaseBlock0, extendedTerminalBaseBlock1, extendedTerminalBaseBlock2,
    extendedTerminalBaseBlock3, extendedTerminalBaseBlock4, extendedTerminalBaseBlock5,
    extendedTerminalBaseBlock6, extendedTerminalBaseBlock7, extendedTerminalBaseBlock8,
    extendedTerminalBaseBlock9, extendedTerminalBaseBlock10, extendedTerminalBaseBlock11,
    extendedTerminalBaseBlock12, extendedTerminalBaseBlock13, extendedTerminalBaseBlock14,
    extendedTerminalBaseBlock15, extendedTerminalBaseBlock16, extendedTerminalBaseBlock17,
    extendedTerminalBaseBlock18, extendedTerminalBaseBlock19, extendedTerminalBaseBlock20,
    extendedTerminalBaseBlock21, extendedTerminalBaseBlock22, extendedTerminalBaseBlock23,
    extendedTerminalBaseBlock24, extendedTerminalBaseBlock25, extendedTerminalBaseBlock26,
    extendedTerminalBaseBlock27, extendedTerminalBaseBlock28, extendedTerminalBaseBlock29,
    extendedTerminalBaseBlock30]

#print axioms extended_terminal_bases_eq_blocks2446

end OMA.Erdos1052Z11ExtendedSuccessorData2446
