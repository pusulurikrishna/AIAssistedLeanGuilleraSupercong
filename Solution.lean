module

public import GuilleraSupercongProof

public section

/-!
# Proved Guillera–Zudilin supercongruence solutions

Comparator connects these declarations to the identical Challenge statements and
checks them against the permitted standard Lean axioms.
-/

namespace GuilleraSupercong

theorem guillera_zudilin_supercongruence_10 (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((Nat.centralBinom n : ZMod (p ^ 3)) ^ 3 * (3 * (n : ZMod (p ^ 3)) + 1) *
        ((2 : ZMod (p ^ 3)) ^ (4 * n))⁻¹) = (p : ZMod (p ^ 3)) := by
  exact GuilleraSupercong.GuilleraSupercongUnconditional.guillera_zudilin_supercongruence_10 p hp hp3

theorem guillera_zudilin_supercongruence_11_mod_p4 (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((-1 : ZMod (p ^ 4)) ^ n * (Nat.centralBinom n : ZMod (p ^ 4)) ^ 5 *
        (10 * (n : ZMod (p ^ 4)) ^ 2 + 6 * (n : ZMod (p ^ 4)) + 1) *
        ((2 : ZMod (p ^ 4)) ^ (8 * n))⁻¹) = (p : ZMod (p ^ 4)) ^ 2 := by
  exact GuilleraSupercong.GuilleraSupercongUnconditional.guillera_zudilin_supercongruence_11_mod_p4
    p hp hp2

end GuilleraSupercong
