import Erdos1052Z11NearResidualSophieFermatPage00
import Erdos1052Z11NearResidualSophieFermatPage01
import Erdos1052Z11NearResidualSophieFermatPage02
import Erdos1052Z11NearResidualSophieFermatPage03
import Erdos1052Z11NearResidualSophieFermatPage04
import Erdos1052Z11NearResidualSophieFermatPage05

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

/-- The pairs without a small-divisor witness in the frozen trial list. -/
def residualFermatIndices : List (ℕ × Bool) := [
  (14401, false),
  (14657, false),
  (14699, false),
  (15497, true),
  (15641, true),
  (15739, false),
  (16033, true),
  (16481, true),
  (17683, false),
  (20563, false),
  (21577, true),
  (21601, false),
  (21713, true),
  (21817, true),
  (21841, true),
  (22291, false),
  (22643, false),
  (23297, true),
  (24049, false),
  (25097, true),
  (25793, true),
  (25873, true),
  (26041, true),
  (26177, false),
  (27961, true),
  (28657, false),
  (29179, false),
  (30859, false),
  (31321, true),
  (31337, true),
  (31393, false),
  (31721, true),
  (32843, false),
  (33161, true),
  (33211, false),
  (34171, false),
  (34819, false),
  (34939, false),
  (35603, false),
  (35993, true),
  (36299, false),
  (36353, false),
  (36697, true),
  (37619, false),
  (37993, true),
  (38281, true),
  (38737, true),
  (40609, false),
  (40961, false),
  (42131, false),
  (42257, true),
  (42379, false),
  (42499, false),
  (43003, false),
  (44257, true),
  (45433, true),
  (48073, true),
  (49193, true),
  (52673, false),
  (53161, true),
  (54193, true),
  (54721, true)
]

theorem not_prime_of_residual_fermat_mem {s : ℕ} {sign : Bool}
    (hMem : (s, sign) ∈ residualFermatIndices) : ¬ (sophieNormalizedBlock s sign).Prime := by
  simp only [residualFermatIndices, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
  rcases hMem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact composite_S14401Minus
  · exact composite_S14657Minus
  · exact composite_S14699Minus
  · exact composite_S15497Plus
  · exact composite_S15641Plus
  · exact composite_S15739Minus
  · exact composite_S16033Plus
  · exact composite_S16481Plus
  · exact composite_S17683Minus
  · exact composite_S20563Minus
  · exact composite_S21577Plus
  · exact composite_S21601Minus
  · exact composite_S21713Plus
  · exact composite_S21817Plus
  · exact composite_S21841Plus
  · exact composite_S22291Minus
  · exact composite_S22643Minus
  · exact composite_S23297Plus
  · exact composite_S24049Minus
  · exact composite_S25097Plus
  · exact composite_S25793Plus
  · exact composite_S25873Plus
  · exact composite_S26041Plus
  · exact composite_S26177Minus
  · exact composite_S27961Plus
  · exact composite_S28657Minus
  · exact composite_S29179Minus
  · exact composite_S30859Minus
  · exact composite_S31321Plus
  · exact composite_S31337Plus
  · exact composite_S31393Minus
  · exact composite_S31721Plus
  · exact composite_S32843Minus
  · exact composite_S33161Plus
  · exact composite_S33211Minus
  · exact composite_S34171Minus
  · exact composite_S34819Minus
  · exact composite_S34939Minus
  · exact composite_S35603Minus
  · exact composite_S35993Plus
  · exact composite_S36299Minus
  · exact composite_S36353Minus
  · exact composite_S36697Plus
  · exact composite_S37619Minus
  · exact composite_S37993Plus
  · exact composite_S38281Plus
  · exact composite_S38737Plus
  · exact composite_S40609Minus
  · exact composite_S40961Minus
  · exact composite_S42131Minus
  · exact composite_S42257Plus
  · exact composite_S42379Minus
  · exact composite_S42499Minus
  · exact composite_S43003Minus
  · exact composite_S44257Plus
  · exact composite_S45433Plus
  · exact composite_S48073Plus
  · exact composite_S49193Plus
  · exact composite_S52673Minus
  · exact composite_S53161Plus
  · exact composite_S54193Plus
  · exact composite_S54721Plus

#print axioms not_prime_of_residual_fermat_mem

end OMA.Erdos1052Z11NearResidualSophieFermat
