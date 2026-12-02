import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binarySmallDivisorRowCheck)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexPass near_binary_prime_index_pass_iff)
open OMA.Erdos1052Z11NineTwoBinarySophieCover (sophieWindowCover)

set_option Elab.async false
set_option maxRecDepth 16000

/-- A checked prime index either has a direct obstruction, a Sophie key or is 39937. -/
def SophieKeyCase (keys : List ℕ) (s : ℕ) : Prop :=
  (∃ q, binarySmallDivisorRowCheck (s,q) = true) ∨ s ∈ keys ∨ s = 39937

/-- Retain the explicit Sophie keys of a certified interval. -/
structure SophieKeyBlock (lo hi : ℕ) where
  keys : List ℕ
  covered : ∀ {s : ℕ}, s ≤ 106835 → lo ≤ s → s < hi → s.Prime →
    s % 8 = 1 ∨ s % 8 = 3 → SophieKeyCase keys s

def SophieKeyBlock.ofCover {lo hi count : ℕ}
    {rows : DivisorBlock lo hi count binarySmallDivisorRowCheck} {direct sophie : CoreTree}
    (hDirect : direct.toList = rows.indices)
    (hCover : sophieWindowCover lo (hi - lo) direct sophie = true) :
    SophieKeyBlock lo hi where
  keys := sophie.toList
  covered := by
    intro s hMax hLo hHi hPrime hMod
    have hPass := (near_binary_prime_index_pass_iff hMax).mpr hPrime
    have hCase := List.all_eq_true.mp hCover s (List.mem_range'_1.mpr ⟨hLo,by omega⟩)
    simp only [hMod, decide_true, Bool.not_true, hPass, Bool.false_or, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at hCase
    rcases hCase with (hDirectRow | hSophieRow) | hLast
    · have hMem := CoreTree.mem_of_contains hDirectRow
      rw [hDirect, DivisorBlock.indices] at hMem
      obtain ⟨⟨t,q⟩,hRow,hEq⟩ := List.mem_map.mp hMem
      change t = s at hEq
      subst t
      exact Or.inl ⟨q,(rows.checked (s,q) hRow).2.2⟩
    · exact Or.inr (Or.inl (CoreTree.mem_of_contains hSophieRow))
    · exact Or.inr (Or.inr hLast)

def SophieKeyBlock.append {lo mid hi : ℕ} (left : SophieKeyBlock lo mid)
    (right : SophieKeyBlock mid hi) : SophieKeyBlock lo hi where
  keys := left.keys ++ right.keys
  covered := by
    intro s hMax hLo hHi hPrime hMod
    by_cases hCut : s < mid
    · rcases left.covered hMax hLo hCut hPrime hMod with hDirect | hKey | hLast
      · exact Or.inl hDirect
      · exact Or.inr (Or.inl (List.mem_append_left _ hKey))
      · exact Or.inr (Or.inr hLast)
    · rcases right.covered hMax (Nat.le_of_not_gt hCut) hHi hPrime hMod with hDirect | hKey | hLast
      · exact Or.inl hDirect
      · exact Or.inr (Or.inl (List.mem_append_right _ hKey))
      · exact Or.inr (Or.inr hLast)

#print axioms SophieKeyBlock.ofCover
#print axioms SophieKeyBlock.append

end OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys
