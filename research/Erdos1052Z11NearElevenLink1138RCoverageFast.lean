import Erdos1052Z11NearElevenLink1138RCoverageBase

namespace OMA.Erdos1052Z11NearElevenLink1138

open OMA.Erdos1052Z11NearFourPairLinkChecks (nearLinkEarlierValues nearLinkCheckPowers)

/-- Visit the powers in increasing order and stop once the bound is exceeded. -/
def checkElevenPowersUpTo (cap : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, m =>
    if m ≤ cap then test m && checkElevenPowersUpTo cap test fuel (11 * m) else true

private theorem test_of_check_eleven_powers_up_to {cap fuel m j : ℕ} {test : ℕ → Bool}
    (hCheck : checkElevenPowersUpTo cap test fuel m = true) (hj : j < fuel)
    (hFit : 11 ^ j * m ≤ cap) : test (11 ^ j * m) = true := by
  induction fuel generalizing m j with
  | zero => omega
  | succ fuel ih =>
    have hm : m ≤ cap := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (11 : ℕ) ^ j)).trans hFit
    have ⟨hHead, hTail⟩ := Bool.and_eq_true_iff.mp
      (by simpa only [checkElevenPowersUpTo, if_pos hm] using hCheck :
        (test m && checkElevenPowersUpTo cap test fuel (11 * m)) = true)
    cases j with
    | zero => simpa only [pow_zero, Nat.one_mul] using hHead
    | succ j =>
      rw [pow_succ, Nat.mul_assoc] at hFit ⊢
      exact ih hTail (by omega) hFit

private theorem power_checks_of_check_eleven_powers_up_to {cap jMax m : ℕ} {test : ℕ → Bool}
    (hCheck : checkElevenPowersUpTo cap test (jMax + 1) m = true) :
    nearLinkCheckPowers cap jMax test m = true := by
  apply List.all_eq_true.mpr
  intro j hj
  change (if 11 ^ j * m ≤ cap then test (11 ^ j * m) else true) = true
  split
  · exact test_of_check_eleven_powers_up_to hCheck (List.mem_range.mp hj) (by assumption)
  · rfl

private def allElevenProducts (b : ℕ) (ps : List ℕ) : Bool :=
  ps.all (checkElevenPowersUpTo nearElevenRCap (elevenParts b).contains 43)

def elevenRCoreFastSlice (b start len : ℕ) : Bool :=
  allElevenProducts b (((elevenRCoreParts b).drop start).take len)

def elevenRSingleFastSlice (b start len : ℕ) : Bool :=
  ((nearLinkEarlierValues.drop start).take len).all fun d => allElevenProducts b (elevenRSingleProducts b d)

def elevenRDoubleFastSlice (b start len : ℕ) : Bool :=
  ((elevenRShortEarlier.drop start).take len).all fun d => allElevenProducts b (elevenRDoubleProducts d)

private theorem all_of_all_eleven_products {b : ℕ} {ps : List ℕ} (hCheck : allElevenProducts b ps = true) :
    ps.all (nearLinkCheckPowers nearElevenRCap 42 (elevenParts b).contains) = true := by
  exact List.all_eq_true.mpr fun m hm =>
    power_checks_of_check_eleven_powers_up_to (List.all_eq_true.mp hCheck m hm)

theorem eleven_r_core_slice_of_fast {b start len : ℕ} (hc : elevenRCoreFastSlice b start len = true) :
    elevenRCoreSlice b start len = true := all_of_all_eleven_products hc

theorem eleven_r_single_slice_of_fast {b start len : ℕ} (hc : elevenRSingleFastSlice b start len = true) :
    elevenRSingleSlice b start len = true := by
  exact List.all_eq_true.mpr fun d hd => all_of_all_eleven_products (List.all_eq_true.mp hc d hd)

theorem eleven_r_double_slice_of_fast {b start len : ℕ} (hc : elevenRDoubleFastSlice b start len = true) :
    elevenRDoubleSlice b start len = true := by
  exact List.all_eq_true.mpr fun d hd => all_of_all_eleven_products (List.all_eq_true.mp hc d hd)

#print axioms eleven_r_core_slice_of_fast
#print axioms eleven_r_single_slice_of_fast
#print axioms eleven_r_double_slice_of_fast

end OMA.Erdos1052Z11NearElevenLink1138
