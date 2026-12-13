module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.ZMod.Basic

public section

/-!
# Guillera–Zudilin supercongruences benchmark

This module is the small statement surface intended for Palomar Comparator.
It deliberately leaves the theorems unproved; `Solution.lean` supplies the
machine-checked proofs from the same repository snapshot.
-/

namespace GuilleraSupercong

/-- Guillera–Zudilin (2012, Eq. (10)) supercongruence modulo `p^3` for all odd primes `p > 3`. -/
theorem guillera_zudilin_supercongruence_10 (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((Nat.centralBinom n : ZMod (p ^ 3)) ^ 3 * (3 * (n : ZMod (p ^ 3)) + 1) *
        ((2 : ZMod (p ^ 3)) ^ (4 * n))⁻¹) = (p : ZMod (p ^ 3)) := by
  sorry

/-- Guillera–Zudilin (2012, Eq. (11)) supercongruence modulo `p^4` for all odd primes `p`. -/
theorem guillera_zudilin_supercongruence_11_mod_p4 (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((-1 : ZMod (p ^ 4)) ^ n * (Nat.centralBinom n : ZMod (p ^ 4)) ^ 5 *
        (10 * (n : ZMod (p ^ 4)) ^ 2 + 6 * (n : ZMod (p ^ 4)) + 1) *
        ((2 : ZMod (p ^ 4)) ^ (8 * n))⁻¹) = (p : ZMod (p ^ 4)) ^ 2 := by
  sorry

end GuilleraSupercong
