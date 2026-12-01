import Erdos1052Z11NearElevenLink1138Parts
import Erdos1052Z11NearElevenLink1138Products

namespace OMA.Erdos1052Z11NearElevenLink1138

open OMA.Erdos1052Z11NearFourPairLinkChecks (nearLinkEarlierValues nearLinkCheckPowers)

def elevenRCoreSlice (b start len : ℕ) : Bool :=
  (((elevenRCoreParts b).drop start).take len).all
    (nearLinkCheckPowers nearElevenRCap 42 (elevenParts b).contains)

def elevenRSingleSlice (b start len : ℕ) : Bool :=
  ((nearLinkEarlierValues.drop start).take len).all (elevenRSingleCheck b (elevenParts b).contains)

def elevenRDoubleSlice (b start len : ℕ) : Bool :=
  ((elevenRShortEarlier.drop start).take len).all (elevenRDoubleCheck (elevenParts b).contains)

theorem join_checked_slices {α : Type} {xs : List α} {test : α → Bool} {i n m : ℕ}
    (hLeft : (((xs.drop i).take n).all test) = true)
    (hRight : (((xs.drop (i+n)).take m).all test) = true) :
    (((xs.drop i).take (n+m)).all test) = true := by
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

theorem all_checked_of_length_slice {α : Type} {xs : List α} {test : α → Bool} {n : ℕ}
    (hLen : xs.length = n) (hCheck : ((xs.drop 0).take n).all test = true) :
    xs.all test = true := by
  simpa only [List.drop_zero, ← hLen, List.take_length] using hCheck

end OMA.Erdos1052Z11NearElevenLink1138
