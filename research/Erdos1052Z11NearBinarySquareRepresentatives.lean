import Erdos1052Z11NearFourSeedRepresentatives

namespace OMA.Erdos1052Z11NearBinarySquareRepresentatives

open scoped BigOperators
open OMA.Erdos1052Z11NearFourSeedTail (NearFourSeedTail)
open OMA.Erdos1052Z11NearFourSeedRepresentatives (four_seed_representatives)

/-- The exterior representatives of three binary blocks and one eleven block. -/
structure BinarySquareRepresentatives (T U : Finset ℕ) (r a b c d : ℕ) where
  u : ℕ
  v : ℕ
  z : ℕ
  x : ℕ
  du : ℕ
  dv : ℕ
  dz : ℕ
  dx : ℕ
  u_mem : u ∈ T.erase r \ U
  v_mem : v ∈ T.erase r \ U
  z_mem : z ∈ T.erase r \ U
  x_mem : x ∈ T.erase r \ U
  u_eq : a = u * du
  v_eq : b = v * dv
  z_eq : c = z * dz
  x_eq : d = x * dx
  cofactor_dvd : ∀ w ∈ [du, dv, dz, dx], w ∣ ∏ p ∈ U, p
  cofactor_pos : ∀ w ∈ [du, dv, dz, dx], 0 < w
  tail_set : T \ U = {r, u, v, z, x}
  tail_sum : ∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w z + w x

/-- Regrouping the same four blocks gives their distinct representatives and
the exact weighted sum on the tail. -/
theorem binary_square_representatives {T U : Finset ℕ} {m e r a b c d : ℕ}
    (hTail : NearFourSeedTail T U m e r [a, b, c] [d])
    (hPrime : ∀ p ∈ T, p.Prime)
    (hDvd : ([a, b, c] ++ [d]).prod ∣ ∏ p ∈ T, p) :
    Nonempty (BinarySquareRepresentatives T U r a b c d) := by
  have hRegrouped : NearFourSeedTail T U m e r [a, b] [c, d] :=
    { prefix_subset := hTail.prefix_subset
      prefix_card := hTail.prefix_card
      prefix_lt := hTail.prefix_lt
      prefix_prod := hTail.prefix_prod
      nonseed_mem := hTail.nonseed_mem
      tail_card := hTail.tail_card
      nonseed_weight := hTail.nonseed_weight
      nonseed_not_binary := hTail.nonseed_not_binary
      nonseed_not_eleven := hTail.nonseed_not_eleven
      seed_primes_dvd := fun p hp => by
        simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hTail.seed_primes_dvd p hp
      block_support := hTail.block_support }
  obtain ⟨rep⟩ := four_seed_representatives hRegrouped hPrime hDvd
  exact ⟨{
    u := rep.u, v := rep.v, z := rep.x, x := rep.y
    du := rep.du, dv := rep.dv, dz := rep.dx, dx := rep.dy
    u_mem := rep.u_mem, v_mem := rep.v_mem, z_mem := rep.x_mem, x_mem := rep.y_mem
    u_eq := rep.u_eq, v_eq := rep.v_eq, z_eq := rep.x_eq, x_eq := rep.y_eq
    cofactor_dvd := rep.cofactor_dvd
    cofactor_pos := rep.cofactor_pos
    tail_set := rep.tail_set
    tail_sum := rep.tail_sum }⟩

#print axioms BinarySquareRepresentatives
#print axioms binary_square_representatives

end OMA.Erdos1052Z11NearBinarySquareRepresentatives
