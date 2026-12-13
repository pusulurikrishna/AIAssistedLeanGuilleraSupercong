module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic

public section

/-!
# Finite Dilogarithm Identity Modulo Primes `p > 3`

This module proves unconditionally that for every prime `p > 3`:
```lean
(5 : ZMod p) * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
    (-1 : ZMod p) ^ n * (Nat.centralBinom n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹ = 0
```
and lifts it to divisibility `(p : ZMod (p ^ r)) ∣ 5 * ∑ ...` for any `r ≠ 0`.

The proof follows Mattarei–Tauraso's finite dilogarithm method inside `Polynomial (ZMod p)`
and the golden-ratio quadratic algebra `ZMod p[α] / (α^2 - α - 1)` (`GoldRing p`),
requiring only polynomial derivatives, degree bounds, and elementary `Finset` reindexing.
-/

namespace GuilleraSupercong.FiniteDilog

open Polynomial

section SumHelpers

private theorem zmod_natCast_ne_zero {p n : ℕ} (_hp : Nat.Prime p) (hn1 : 1 ≤ n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle := Nat.le_of_dvd hn1 hdvd
  omega

private theorem coeff_X_pow_mul_self {R : Type*} [Semiring R] (d k : ℕ) (q : R[X]) :
    (X ^ d * q).coeff (d + k) = q.coeff k := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d, k)]
  · simp [Polynomial.coeff_X_pow]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rw [Polynomial.coeff_X_pow]
    split_ifs with ha
    · exfalso
      apply hne
      rw [Prod.mk.injEq]
      exact ⟨ha, by omega⟩
    · exact zero_mul _
  · intro hmem
    simp [Finset.mem_antidiagonal] at hmem

private theorem coeff_sum_eq {R : Type*} [Semiring R] (s : Finset ℕ) (f : ℕ → R[X]) (n : ℕ) :
    (∑ k ∈ s, f k).coeff n = ∑ k ∈ s, (f k).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private theorem eval_sum_eq {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R[X]) (x : R) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem eval₂_sum_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Finset ℕ) (f : ℕ → R[X]) (x : S) :
    (∑ k ∈ s, f k).eval₂ φ x = ∑ k ∈ s, (f k).eval₂ φ x :=
  map_sum (Polynomial.eval₂RingHom φ x) f s

/-- For any odd prime `p`, `∑ k = 1 .. p-1, k⁻¹ = 0` in `ZMod p`. -/
theorem sum_inv_eq_zero_zmod {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    ∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hswap :
      ∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹ =
        ∑ k ∈ Finset.Ico 1 p, -(k : ZMod p)⁻¹ := by
    refine Finset.sum_bij (fun k _ => p - k) ?hi ?inj ?surj ?eq
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      rcases Finset.mem_Ico.mp ha with ⟨_, hap⟩
      rcases Finset.mem_Ico.mp hb with ⟨_, hbp⟩
      omega
    · intro b hb
      rcases Finset.mem_Ico.mp hb with ⟨hb1, hbp⟩
      refine ⟨p - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨_, hkp⟩
      have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (by omega : k ≤ p), ZMod.natCast_self, zero_sub]
      rw [hcast, inv_neg, neg_neg]
  set S : ZMod p := ∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹
  have hneg : S = -S := by simpa [S, Finset.sum_neg_distrib] using hswap
  have h2S : (2 : ZMod p) * S = 0 := by linear_combination hneg
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero hp (by decide) hp2
  exact (mul_eq_zero.mp h2S).resolve_left h2ne

private theorem sum_zmod_univ_eq_sum_range {p : ℕ} [NeZero p] (f : ZMod p → ZMod p) :
    ∑ x : ZMod p, f x = ∑ k ∈ Finset.range p, f (k : ZMod p) := by
  refine Finset.sum_bij (fun (x : ZMod p) _ => x.val) ?hi ?inj ?surj ?eq
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro a _ b _ h
    exact ZMod.val_injective p h
  · intro k hk
    refine ⟨(k : ZMod p), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
  · intro x _
    simp

/-- For any prime `p > 3`, `∑ k = 1 .. p-1, (k^2)⁻¹ = 0` in `ZMod p`. -/
theorem sum_inv_sq_eq_zero_zmod {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p) ^ 2)⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero hp (by decide) (by omega : 2 < p)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero hp (by decide) hp3
  set T : ZMod p := ∑ x : ZMod p, (x ^ 2)⁻¹
  have hscale : T = (4 : ZMod p)⁻¹ * T := by
    have heq := Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2ne) (fun x : ZMod p => (x ^ 2)⁻¹)
    calc
      T = ∑ x : ZMod p, (((2 : ZMod p) * x) ^ 2)⁻¹ := heq.symm
      _ = ∑ x : ZMod p, ((4 : ZMod p)⁻¹ * (x ^ 2)⁻¹) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_pow, show (2 : ZMod p) ^ 2 = 4 by norm_num, mul_inv]
      _ = (4 : ZMod p)⁻¹ * T := by rw [← Finset.mul_sum]
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num]
    exact pow_ne_zero 2 h2ne
  have h4T : (4 : ZMod p) * T = T := by
    calc
      (4 : ZMod p) * T = (4 : ZMod p) * ((4 : ZMod p)⁻¹ * T) := by rw [← hscale]
      _ = ((4 : ZMod p) * (4 : ZMod p)⁻¹) * T := by ring
      _ = 1 * T := by rw [mul_inv_cancel₀ h4ne]
      _ = T := one_mul T
  have h3T : (3 : ZMod p) * T = 0 := by linear_combination h4T
  have hT0 : T = 0 := (mul_eq_zero.mp h3T).resolve_left h3ne
  have hsplit : T = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p) ^ 2)⁻¹ := by
    dsimp [T]
    rw [sum_zmod_univ_eq_sum_range (p := p) (fun x : ZMod p => (x ^ 2)⁻¹)]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp
  rw [← hsplit, hT0]

end SumHelpers

section PolyIdentities

/-- Two polynomials over `ZMod p` of degree `< p` with equal constant term and derivative are equal. -/
theorem poly_eq_of_derivative_eq_of_natDegree_lt_prime {p : ℕ} (hp : Nat.Prime p)
    {f g : (ZMod p)[X]} (hf : f.natDegree < p) (hg : g.natDegree < p)
    (heval : f.eval 0 = g.eval 0) (hderiv : f.derivative = g.derivative) :
    f = g := by
  have : Fact p.Prime := ⟨hp⟩
  set h := f - g
  have hdeg : h.natDegree < p := by
    have hle := Polynomial.natDegree_sub_le f g
    change h.natDegree ≤ max f.natDegree g.natDegree at hle
    omega
  have hc0 : h.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [h, heval]
  have hd0 : h.derivative = 0 := by
    simp [h, hderiv]
  have hall : ∀ n : ℕ, h.coeff n = 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; exact hc0
    · by_cases hnp : n < p
      · have hder := congrArg (fun q : (ZMod p)[X] => q.coeff (n - 1)) hd0
        simp only [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hder
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hder
        have hnne := zmod_natCast_ne_zero hp (by omega) hnp
        have hnne' : ((n - 1 : ℕ) : ZMod p) + 1 ≠ 0 := by
          simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hnne
        exact (mul_eq_zero.mp hder).resolve_right hnne'
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← sub_eq_zero]
  ext n
  simpa [h] using hall n

/-- Finite logarithm polynomial `L1(X) = ∑ k=1..p-1, k⁻¹ X^k`. -/
noncomputable def L1Poly (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Ico 1 p, C ((k : ZMod p)⁻¹) * X ^ k

/-- Finite dilogarithm polynomial `L2(X) = ∑ k=1..p-1, (k^2)⁻¹ X^k`. -/
noncomputable def L2Poly (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Ico 1 p, C (((k : ZMod p) ^ 2)⁻¹) * X ^ k

/-- Companion rational/polynomial sum `R1(X) = ∑ k=1..p-1, k⁻¹ X^(p-k) (X - 1)^k`. -/
noncomputable def R1Poly (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Ico 1 p, C ((k : ZMod p)⁻¹) * X ^ (p - k) * (X - 1) ^ k

/-- Companion sum `R2(X) = ∑ k=1..p-1, (k^2)⁻¹ X^(p-k) (X - 1)^k`. -/
noncomputable def R2Poly (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.Ico 1 p, C (((k : ZMod p) ^ 2)⁻¹) * X ^ (p - k) * (X - 1) ^ k

/-- Binomial log-like polynomial `P1(X) = ∑ n=1..(p-1)/2, 4^n C((p-1)/2, n) n⁻¹ (X^2 - X)^n`. -/
noncomputable def P1Poly (p : ℕ) : (ZMod p)[X] :=
  ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
    C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * (n : ZMod p)⁻¹) *
      (X ^ 2 - X) ^ n

/-- Binomial dilog-like polynomial `P2(X) = ∑ n=1..(p-1)/2, 4^n C((p-1)/2, n) (n^2)⁻¹ (X^2 - X)^n`. -/
noncomputable def P2Poly (p : ℕ) : (ZMod p)[X] :=
  ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
    C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹) *
      (X ^ 2 - X) ^ n

private theorem natDegree_L1Poly_lt {p : ℕ} (hp : Nat.Prime p) :
    (L1Poly p).natDegree < p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold L1Poly
  have hle : (∑ k ∈ Finset.Ico 1 p, C ((k : ZMod p)⁻¹) * X ^ k).natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    calc
      (C ((k : ZMod p)⁻¹) * X ^ k).natDegree
          ≤ (C ((k : ZMod p)⁻¹)).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ p - 1 := by omega
  have := hp.pos
  omega

private theorem natDegree_L2Poly_lt {p : ℕ} (hp : Nat.Prime p) :
    (L2Poly p).natDegree < p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold L2Poly
  have hle : (∑ k ∈ Finset.Ico 1 p, C (((k : ZMod p) ^ 2)⁻¹) * X ^ k).natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    calc
      (C (((k : ZMod p) ^ 2)⁻¹) * X ^ k).natDegree
          ≤ (C (((k : ZMod p) ^ 2)⁻¹)).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ p - 1 := by omega
  have := hp.pos
  omega

private theorem natDegree_comp_one_sub_lt {p : ℕ} (hp : Nat.Prime p) {f : (ZMod p)[X]}
    (hf : f.natDegree < p) :
    (f.comp (1 - X)).natDegree < p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1mx : (1 - X : (ZMod p)[X]).natDegree ≤ 1 := by
    have : (1 - X : (ZMod p)[X]) = -(X - C 1) := by rw [Polynomial.C_1]; ring
    rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  calc
    (f.comp (1 - X)).natDegree
        ≤ f.natDegree * (1 - X : (ZMod p)[X]).natDegree := Polynomial.natDegree_comp_le
    _ ≤ f.natDegree * 1 := Nat.mul_le_mul_left _ h1mx
    _ < p := by simpa using hf

private theorem natDegree_P1Poly_lt {p : ℕ} (hp : Nat.Prime p) :
    (P1Poly p).natDegree < p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold P1Poly
  have hx2 : (X ^ 2 - X : (ZMod p)[X]).natDegree ≤ 2 := by
    have h1 := Polynomial.natDegree_sub_le (X ^ 2 : (ZMod p)[X]) X
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h1
    omega
  have hle :
      (∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
        C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * (n : ZMod p)⁻¹) *
          (X ^ 2 - X) ^ n).natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    have hnp : n < (p + 1) / 2 := (Finset.mem_Ico.mp hn).2
    have hpow := Polynomial.natDegree_pow_le (p := (X ^ 2 - X : (ZMod p)[X])) (n := n)
    calc
      (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * (n : ZMod p)⁻¹) *
          (X ^ 2 - X) ^ n).natDegree
          ≤ (C _).natDegree + ((X ^ 2 - X : (ZMod p)[X]) ^ n).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + n * (X ^ 2 - X : (ZMod p)[X]).natDegree := by
            rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left hpow 0
      _ ≤ n * 2 := by simpa using Nat.mul_le_mul_left n hx2
      _ ≤ p - 1 := by omega
  have := hp.pos
  omega

private theorem natDegree_P2Poly_lt {p : ℕ} (hp : Nat.Prime p) :
    (P2Poly p).natDegree < p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold P2Poly
  have hx2 : (X ^ 2 - X : (ZMod p)[X]).natDegree ≤ 2 := by
    have h1 := Polynomial.natDegree_sub_le (X ^ 2 : (ZMod p)[X]) X
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h1
    omega
  have hle :
      (∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
        C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹) *
          (X ^ 2 - X) ^ n).natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    have hnp : n < (p + 1) / 2 := (Finset.mem_Ico.mp hn).2
    have hpow := Polynomial.natDegree_pow_le (p := (X ^ 2 - X : (ZMod p)[X])) (n := n)
    calc
      (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹) *
          (X ^ 2 - X) ^ n).natDegree
          ≤ (C _).natDegree + ((X ^ 2 - X : (ZMod p)[X]) ^ n).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + n * (X ^ 2 - X : (ZMod p)[X]).natDegree := by
            rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left hpow 0
      _ ≤ n * 2 := by simpa using Nat.mul_le_mul_left n hx2
      _ ≤ p - 1 := by omega
  have := hp.pos
  omega

private theorem x_mul_x_sub_one_ne_zero {p : ℕ} (hp : Nat.Prime p) :
    (X * (X - 1) : (ZMod p)[X]) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)

private theorem derivative_L1Poly {p : ℕ} (hp : Nat.Prime p) :
    (L1Poly p).derivative = ∑ k ∈ Finset.Ico 1 p, (X : (ZMod p)[X]) ^ (k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold L1Poly
  rw [Polynomial.derivative_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
  have hkne := zmod_natCast_ne_zero hp hk1 hkp
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow]
  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hkne, Polynomial.C_1, one_mul]

private theorem x_mul_derivative_L2Poly {p : ℕ} (hp : Nat.Prime p) :
    X * (L2Poly p).derivative = L1Poly p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold L2Poly L1Poly
  rw [Polynomial.derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
  have hkne := zmod_natCast_ne_zero hp hk1 hkp
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow]
  have hinv : ((k : ZMod p) ^ 2)⁻¹ * (k : ZMod p) = (k : ZMod p)⁻¹ := by
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hkne, mul_one]
  calc
    X * (C (((k : ZMod p) ^ 2)⁻¹) * (C (k : ZMod p) * X ^ (k - 1)))
        = (C (((k : ZMod p) ^ 2)⁻¹) * C (k : ZMod p)) * (X ^ (k - 1) * X) := by ring
    _ = C ((((k : ZMod p) ^ 2)⁻¹) * (k : ZMod p)) * X ^ (k - 1 + 1) := by
          rw [← Polynomial.C_mul, ← pow_succ]
    _ = C ((k : ZMod p)⁻¹) * X ^ k := by rw [hinv, Nat.sub_add_cancel hk1]

private theorem x_sub_one_mul_derivative_L1Poly {p : ℕ} (hp : Nat.Prime p) :
    X * (X - 1) * (L1Poly p).derivative = (X : (ZMod p)[X]) ^ p - X := by
  rw [derivative_L1Poly hp]
  have hgeom : (X - 1 : (ZMod p)[X]) * ∑ k ∈ Finset.Ico 1 p, X ^ (k - 1) = X ^ (p - 1) - 1 := by
    have hidx : ∑ k ∈ Finset.Ico 1 p, (X : (ZMod p)[X]) ^ (k - 1) = ∑ j ∈ Finset.range (p - 1), X ^ j := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
      · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
      · intro b hb; exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hidx, mul_comm, geom_sum_mul]
  calc
    X * (X - 1) * ∑ k ∈ Finset.Ico 1 p, (X : (ZMod p)[X]) ^ (k - 1)
        = X * ((X - 1) * ∑ k ∈ Finset.Ico 1 p, (X : (ZMod p)[X]) ^ (k - 1)) := by
          rw [mul_assoc]
    _ = X * (X ^ (p - 1) - 1) := by rw [hgeom]
    _ = X ^ (p - 1 + 1) - X := by
          rw [mul_sub, mul_one, mul_comm X (X ^ (p - 1)), ← pow_succ]
    _ = X ^ p - X := by rw [Nat.sub_add_cancel hp.pos]

private theorem one_sub_X_pow_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (1 - X : (ZMod p)[X]) ^ p = 1 - X ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr
  rw [sub_eq_add_neg, add_pow_char, one_pow, hp_odd.neg_pow]
  ring

private theorem X_sub_one_pow_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (X - 1 : (ZMod p)[X]) ^ p = X ^ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr
  rw [sub_eq_add_neg, add_pow_char, hp_odd.neg_pow, one_pow]
  ring

/-- `(L1Poly p).comp (1 - X) = L1Poly p` in `(ZMod p)[X]` for `p > 2`. -/
theorem L1Poly_comp_one_sub {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (L1Poly p).comp (1 - X) = L1Poly p := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg1 : ((L1Poly p).comp (1 - X)).natDegree < p :=
    natDegree_comp_one_sub_lt hp (natDegree_L1Poly_lt hp)
  have hdeg2 : (L1Poly p).natDegree < p := natDegree_L1Poly_lt hp
  have heval : ((L1Poly p).comp (1 - X)).eval 0 = (L1Poly p).eval 0 := by
    rw [Polynomial.eval_comp]
    simp only [eval_sub, eval_one, eval_X, sub_zero]
    have h1 : (L1Poly p).eval 1 = 0 := by
      unfold L1Poly
      rw [eval_sum_eq]
      calc
        ∑ k ∈ Finset.Ico 1 p, (C ((k : ZMod p)⁻¹) * X ^ k).eval 1
            = ∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹ := by
              refine Finset.sum_congr rfl fun k _ => by simp
        _ = 0 := sum_inv_eq_zero_zmod hp hp2
    have h0 : (L1Poly p).eval 0 = 0 := by
      unfold L1Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hk0]
    rw [h1, h0]
  have hderiv : ((L1Poly p).comp (1 - X)).derivative = (L1Poly p).derivative := by
    have hcomp_d : ((L1Poly p).comp (1 - X)).derivative = -((L1Poly p).derivative.comp (1 - X)) := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_sub]
      ring
    have hmul :
        X * (X - 1) * ((L1Poly p).comp (1 - X)).derivative =
          X * (X - 1) * (L1Poly p).derivative := by
      have hcomp_mul :
          ((1 - X : (ZMod p)[X]) * ((1 - X) - 1)) * ((L1Poly p).derivative.comp (1 - X)) =
            (1 - X) ^ p - (1 - X) := by
        have hc := congrArg (fun q : (ZMod p)[X] => q.comp (1 - X))
          (x_sub_one_mul_derivative_L1Poly hp)
        simpa [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp, Polynomial.pow_comp] using hc
      calc
        X * (X - 1) * ((L1Poly p).comp (1 - X)).derivative
            = -(((1 - X) * ((1 - X) - 1)) * ((L1Poly p).derivative.comp (1 - X))) := by
              rw [hcomp_d]; ring
        _ = -((1 - X) ^ p - (1 - X)) := by rw [hcomp_mul]
        _ = -((1 - X ^ p) - (1 - X)) := by rw [one_sub_X_pow_prime hp (by omega)]
        _ = X ^ p - X := by ring
        _ = X * (X - 1) * (L1Poly p).derivative := (x_sub_one_mul_derivative_L1Poly hp).symm
    exact mul_left_cancel₀ (x_mul_x_sub_one_ne_zero hp) hmul
  exact poly_eq_of_derivative_eq_of_natDegree_lt_prime hp hdeg1 hdeg2 heval hderiv

/-- `P1Poly p = C 2 * L1Poly p` in `(ZMod p)[X]` for all odd primes `p`. -/
theorem P1Poly_eq_two_mul_L1Poly {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    P1Poly p = C 2 * L1Poly p := by
  have : Fact p.Prime := ⟨hp⟩
  set m := (p - 1) / 2
  have hm_eq : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  have hdeg1 : (P1Poly p).natDegree < p := natDegree_P1Poly_lt hp
  have hdeg2 : (C (2 : ZMod p) * L1Poly p).natDegree < p := by
    calc
      (C (2 : ZMod p) * L1Poly p).natDegree
          ≤ (C (2 : ZMod p)).natDegree + (L1Poly p).natDegree := Polynomial.natDegree_mul_le
      _ < p := by rw [Polynomial.natDegree_C, zero_add]; exact natDegree_L1Poly_lt hp
  have heval : (P1Poly p).eval 0 = (C (2 : ZMod p) * L1Poly p).eval 0 := by
    have hP0 : (P1Poly p).eval 0 = 0 := by
      unfold P1Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
      simp [hn0]
    have hL0 : (L1Poly p).eval 0 = 0 := by
      unfold L1Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hk0]
    simp [hP0, hL0]
  have hderiv : (P1Poly p).derivative = (C (2 : ZMod p) * L1Poly p).derivative := by
    have hquad_d : (X ^ 2 - X : (ZMod p)[X]).derivative = 2 * X - 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      simp [map_ofNat]
    have hLHS : X * (X - 1) * (P1Poly p).derivative = C 2 * (X ^ p - X) := by
      have hterm : (X ^ 2 - X : (ZMod p)[X]) * (P1Poly p).derivative =
          (2 * X - 1) *
            ∑ n ∈ Finset.Ico 1 (m + 1),
              C ((4 : ZMod p) ^ n * (Nat.choose m n : ZMod p)) * (X ^ 2 - X) ^ n := by
        unfold P1Poly
        have hm_succ : (p + 1) / 2 = m + 1 := by omega
        rw [hm_succ]
        dsimp only [m]
        rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rcases Finset.mem_Ico.mp hn with ⟨hn1, hnm⟩
        have hnp : n < p := by omega
        have hnne := zmod_natCast_ne_zero hp hn1 hnp
        rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_pow, hquad_d]
        have hcancel : (n : ZMod p)⁻¹ * (n : ZMod p) = 1 := inv_mul_cancel₀ hnne
        calc
          (X ^ 2 - X) *
              (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * (n : ZMod p)⁻¹) *
                (C (n : ZMod p) * (X ^ 2 - X) ^ (n - 1) * (2 * X - 1)))
              = (2 * X - 1) *
                  (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p)) *
                    C ((n : ZMod p)⁻¹ * (n : ZMod p))) *
                  ((X ^ 2 - X) ^ (n - 1) * (X ^ 2 - X)) := by
                rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]
                ring
          _ = (2 * X - 1) *
                  (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p)) * (X ^ 2 - X) ^ n) := by
                rw [hcancel, Polynomial.C_1, mul_one, ← pow_succ, Nat.sub_add_cancel hn1, mul_assoc]
      have hbin :
          ∑ n ∈ Finset.Ico 1 (m + 1),
              C ((4 : ZMod p) ^ n * (Nat.choose m n : ZMod p)) * (X ^ 2 - X : (ZMod p)[X]) ^ n =
            (2 * X - 1) ^ (2 * m) - 1 := by
        have hadd := add_pow (4 * (X ^ 2 - X : (ZMod p)[X])) 1 m
        rw [show 4 * (X ^ 2 - X : (ZMod p)[X]) + 1 = (2 * X - 1) ^ 2 by ring, ← pow_mul,
          mul_comm 2 m] at hadd
        have hsplit := Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)
          (f := fun n => (4 * (X ^ 2 - X : (ZMod p)[X])) ^ n * 1 ^ (m - n) * ↑(m.choose n))
        rw [← Finset.range_eq_Ico] at hsplit
        rw [hsplit] at hadd
        have h0 : (4 * (X ^ 2 - X : (ZMod p)[X])) ^ 0 * 1 ^ (m - 0) * ↑(m.choose 0) = 1 := by
          simp
        rw [h0] at hadd
        have hsum_eq :
            ∑ n ∈ Finset.Ico 1 (m + 1),
                C ((4 : ZMod p) ^ n * (Nat.choose m n : ZMod p)) * (X ^ 2 - X : (ZMod p)[X]) ^ n =
              ∑ n ∈ Finset.Ico 1 (m + 1),
                (4 * (X ^ 2 - X : (ZMod p)[X])) ^ n * 1 ^ (m - n) * ↑(m.choose n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hc4 : (4 : (ZMod p)[X]) = C 4 := (map_ofNat (Polynomial.C : ZMod p →+* (ZMod p)[X]) 4).symm
          rw [one_pow, mul_one, mul_pow, hc4, Polynomial.C_mul, ← Polynomial.C_pow,
            ← map_natCast (Polynomial.C : ZMod p →+* (ZMod p)[X])]
          ring
        rw [hsum_eq]
        linear_combination -hadd
      have h2X1 : (2 * X - 1 : (ZMod p)[X]) ^ p = C 2 * X ^ p - 1 := by
        have hp_odd : Odd p := hp.eq_two_or_odd.resolve_left (by omega) |> Nat.odd_iff.mpr
        rw [sub_eq_add_neg, add_pow_char, hp_odd.neg_one_pow, mul_pow,
          ← map_ofNat (Polynomial.C : ZMod p →+* (ZMod p)[X]) 2, ← Polynomial.C_pow,
          ZMod.pow_card]
        ring
      calc
        X * (X - 1) * (P1Poly p).derivative
            = (X ^ 2 - X) * (P1Poly p).derivative := by ring
        _ = (2 * X - 1) * ((2 * X - 1) ^ (2 * m) - 1) := by rw [hterm, hbin]
        _ = (2 * X - 1) ^ p - (2 * X - 1) := by
              rw [mul_sub, mul_one, ← pow_succ', hm_eq]
        _ = (C 2 * X ^ p - 1) - (2 * X - 1) := by rw [h2X1]
        _ = C 2 * (X ^ p - X) := by
              rw [← map_ofNat (Polynomial.C : ZMod p →+* (ZMod p)[X]) 2]; ring
    have hRHS : X * (X - 1) * (C (2 : ZMod p) * L1Poly p).derivative = C 2 * (X ^ p - X) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      calc
        X * (X - 1) * (C 2 * (L1Poly p).derivative)
            = C 2 * (X * (X - 1) * (L1Poly p).derivative) := by ring
        _ = C 2 * (X ^ p - X) := by rw [x_sub_one_mul_derivative_L1Poly hp]
    exact mul_left_cancel₀ (x_mul_x_sub_one_ne_zero hp) (hLHS.trans hRHS.symm)
  exact poly_eq_of_derivative_eq_of_natDegree_lt_prime hp hdeg1 hdeg2 heval hderiv

/-- `P2Poly p = C 2 * (L2Poly p + (L2Poly p).comp (1 - X))` for every prime `p > 3`. -/
theorem P2Poly_eq_two_mul_L2_add_comp {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    P2Poly p = C 2 * (L2Poly p + (L2Poly p).comp (1 - X)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  set m := (p - 1) / 2
  have hdeg1 : (P2Poly p).natDegree < p := natDegree_P2Poly_lt hp
  have hdeg2 : (C (2 : ZMod p) * (L2Poly p + (L2Poly p).comp (1 - X))).natDegree < p := by
    have hsum : (L2Poly p + (L2Poly p).comp (1 - X)).natDegree < p := by
      have h1 := Polynomial.natDegree_add_le (L2Poly p) ((L2Poly p).comp (1 - X))
      have ha := natDegree_L2Poly_lt hp
      have hb := natDegree_comp_one_sub_lt hp ha
      omega
    calc
      (C (2 : ZMod p) * (L2Poly p + (L2Poly p).comp (1 - X))).natDegree
          ≤ (C (2 : ZMod p)).natDegree + (L2Poly p + (L2Poly p).comp (1 - X)).natDegree :=
            Polynomial.natDegree_mul_le
      _ < p := by rw [Polynomial.natDegree_C, zero_add]; exact hsum
  have heval : (P2Poly p).eval 0 = (C (2 : ZMod p) * (L2Poly p + (L2Poly p).comp (1 - X))).eval 0 := by
    have hP0 : (P2Poly p).eval 0 = 0 := by
      unfold P2Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
      simp [hn0]
    have hL0 : (L2Poly p).eval 0 = 0 := by
      unfold L2Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hk0]
    have hL1 : ((L2Poly p).comp (1 - X)).eval 0 = 0 := by
      rw [Polynomial.eval_comp]
      simp only [eval_sub, eval_one, eval_X, sub_zero]
      unfold L2Poly
      rw [eval_sum_eq]
      calc
        ∑ k ∈ Finset.Ico 1 p, (C (((k : ZMod p) ^ 2)⁻¹) * X ^ k).eval 1
            = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p) ^ 2)⁻¹ := by
              refine Finset.sum_congr rfl fun k _ => by simp
        _ = 0 := sum_inv_sq_eq_zero_zmod hp hp3
    simp [hP0, hL0, hL1]
  have hderiv : (P2Poly p).derivative = (C (2 : ZMod p) * (L2Poly p + (L2Poly p).comp (1 - X))).derivative := by
    have hquad_d : (X ^ 2 - X : (ZMod p)[X]).derivative = 2 * X - 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      simp [map_ofNat]
    have hLHS : X * (X - 1) * (P2Poly p).derivative = (2 * X - 1) * (C 2 * L1Poly p) := by
      have hmul : X * (X - 1) * (P2Poly p).derivative = (2 * X - 1) * P1Poly p := by
        unfold P2Poly P1Poly
        rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rcases Finset.mem_Ico.mp hn with ⟨hn1, hnm⟩
        have hnp : n < p := by omega
        have hnne := zmod_natCast_ne_zero hp hn1 hnp
        rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_pow, hquad_d]
        have hinv : ((n : ZMod p) ^ 2)⁻¹ * (n : ZMod p) = (n : ZMod p)⁻¹ := by
          rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hnne, mul_one]
        calc
          X * (X - 1) *
              (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹) *
                (C (n : ZMod p) * (X ^ 2 - X) ^ (n - 1) * (2 * X - 1)))
              = (2 * X - 1) *
                  (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p)) *
                    C (((n : ZMod p) ^ 2)⁻¹ * (n : ZMod p))) *
                  ((X ^ 2 - X) ^ (n - 1) * (X ^ 2 - X)) := by
                rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]
                ring
          _ = (2 * X - 1) *
                  (C ((4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) * (n : ZMod p)⁻¹) *
                    (X ^ 2 - X) ^ n) := by
                rw [hinv, ← Polynomial.C_mul, ← pow_succ, Nat.sub_add_cancel hn1]
                ring
      rw [hmul, P1Poly_eq_two_mul_L1Poly hp hp2]
    have hcomp_mul : (X - 1) * ((L2Poly p).comp (1 - X)).derivative = L1Poly p := by
      have hcd : ((L2Poly p).comp (1 - X)).derivative = -((L2Poly p).derivative.comp (1 - X)) := by
        rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, zero_sub]
        ring
      have hc := congrArg (fun q : (ZMod p)[X] => q.comp (1 - X)) (x_mul_derivative_L2Poly hp)
      rw [Polynomial.mul_comp, Polynomial.X_comp, L1Poly_comp_one_sub hp hp2] at hc
      calc
        (X - 1) * ((L2Poly p).comp (1 - X)).derivative
            = (1 - X) * ((L2Poly p).derivative.comp (1 - X)) := by rw [hcd]; ring
        _ = L1Poly p := hc
    have hRHS :
        X * (X - 1) * (C (2 : ZMod p) * (L2Poly p + (L2Poly p).comp (1 - X))).derivative =
          (2 * X - 1) * (C 2 * L1Poly p) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_add]
      calc
        X * (X - 1) * (C 2 * ((L2Poly p).derivative + ((L2Poly p).comp (1 - X)).derivative))
            = C 2 * ((X - 1) * (X * (L2Poly p).derivative) +
                X * ((X - 1) * ((L2Poly p).comp (1 - X)).derivative)) := by ring
        _ = C 2 * ((X - 1) * L1Poly p + X * L1Poly p) := by
              rw [x_mul_derivative_L2Poly hp, hcomp_mul]
        _ = (2 * X - 1) * (C 2 * L1Poly p) := by ring
    exact mul_left_cancel₀ (x_mul_x_sub_one_ne_zero hp) (hLHS.trans hRHS.symm)
  exact poly_eq_of_derivative_eq_of_natDegree_lt_prime hp hdeg1 hdeg2 heval hderiv

private theorem R2Poly_coeff_prime_eq_zero {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    (R2Poly p).natDegree < p := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg_xm1 : (X - 1 : (ZMod p)[X]).natDegree = 1 := by
    simpa [Polynomial.C_1] using Polynomial.natDegree_X_sub_C (1 : ZMod p)
  have hle : (R2Poly p).natDegree ≤ p := by
    unfold R2Poly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    have h1 := Polynomial.natDegree_mul_le
      (p := C (((k : ZMod p) ^ 2)⁻¹) * X ^ (p - k)) (q := (X - 1 : (ZMod p)[X]) ^ k)
    have h2 := Polynomial.natDegree_mul_le (p := C (((k : ZMod p) ^ 2)⁻¹)) (q := X ^ (p - k))
    have h3 := Polynomial.natDegree_pow_le (p := (X - 1 : (ZMod p)[X])) (n := k)
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add] at h2
    rw [hdeg_xm1, mul_one] at h3
    omega
  have hcoeff : (R2Poly p).coeff p = 0 := by
    unfold R2Poly
    rw [coeff_sum_eq]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        (C (((k : ZMod p) ^ 2)⁻¹) * X ^ (p - k) * (X - 1) ^ k).coeff p = ((k : ZMod p) ^ 2)⁻¹ := by
      intro k hk
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hmonic : (X ^ (p - k) * (X - 1 : (ZMod p)[X]) ^ k).coeff p = 1 := by
        have hmul_lead :
            (X ^ (p - k) * (X - 1 : (ZMod p)[X]) ^ k).coeff ((p - k) + k) =
              ((X - 1 : (ZMod p)[X]) ^ k).coeff k :=
          coeff_X_pow_mul_self (p - k) k ((X - 1 : (ZMod p)[X]) ^ k)
        rw [show p - k + k = p by omega] at hmul_lead
        have hc2 : ((X - 1 : (ZMod p)[X]) ^ k).coeff k = 1 := by
          have := ((Polynomial.monic_X_sub_C (1 : ZMod p)).pow k).leadingCoeff
          have hd : ((X - 1 : (ZMod p)[X]) ^ k).natDegree = k := by
            rw [← Polynomial.C_1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          simpa [Polynomial.leadingCoeff, Polynomial.C_1, hd] using this
        rw [hmul_lead, hc2]
      rw [mul_assoc, Polynomial.coeff_C_mul, hmonic, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact sum_inv_sq_eq_zero_zmod hp hp3
  by_contra hge
  have hpeq : (R2Poly p).natDegree = p := by omega
  have hlead : (R2Poly p).leadingCoeff = 0 := by
    unfold Polynomial.leadingCoeff
    rw [hpeq, hcoeff]
  have h0 : R2Poly p = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead
  rw [h0, Polynomial.natDegree_zero] at hpeq
  exact hp.ne_zero hpeq.symm

private theorem R1Poly_coeff_prime_eq_zero {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (R1Poly p).natDegree < p := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg_xm1 : (X - 1 : (ZMod p)[X]).natDegree = 1 := by
    simpa [Polynomial.C_1] using Polynomial.natDegree_X_sub_C (1 : ZMod p)
  have hle : (R1Poly p).natDegree ≤ p := by
    unfold R1Poly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    have h1 := Polynomial.natDegree_mul_le
      (p := C ((k : ZMod p)⁻¹) * X ^ (p - k)) (q := (X - 1 : (ZMod p)[X]) ^ k)
    have h2 := Polynomial.natDegree_mul_le (p := C ((k : ZMod p)⁻¹)) (q := X ^ (p - k))
    have h3 := Polynomial.natDegree_pow_le (p := (X - 1 : (ZMod p)[X])) (n := k)
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add] at h2
    rw [hdeg_xm1, mul_one] at h3
    omega
  have hcoeff : (R1Poly p).coeff p = 0 := by
    unfold R1Poly
    rw [coeff_sum_eq]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        (C ((k : ZMod p)⁻¹) * X ^ (p - k) * (X - 1) ^ k).coeff p = (k : ZMod p)⁻¹ := by
      intro k hk
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hmul_lead :
          (X ^ (p - k) * (X - 1 : (ZMod p)[X]) ^ k).coeff ((p - k) + k) =
            ((X - 1 : (ZMod p)[X]) ^ k).coeff k :=
        coeff_X_pow_mul_self (p - k) k ((X - 1 : (ZMod p)[X]) ^ k)
      rw [show p - k + k = p by omega] at hmul_lead
      have hc2 : ((X - 1 : (ZMod p)[X]) ^ k).coeff k = 1 := by
        have := ((Polynomial.monic_X_sub_C (1 : ZMod p)).pow k).leadingCoeff
        have hd : ((X - 1 : (ZMod p)[X]) ^ k).natDegree = k := by
          rw [← Polynomial.C_1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        simpa [Polynomial.leadingCoeff, Polynomial.C_1, hd] using this
      rw [mul_assoc, Polynomial.coeff_C_mul, hmul_lead, hc2, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact sum_inv_eq_zero_zmod hp hp2
  by_contra hge
  have hpeq : (R1Poly p).natDegree = p := by omega
  have hlead : (R1Poly p).leadingCoeff = 0 := by
    unfold Polynomial.leadingCoeff; rw [hpeq, hcoeff]
  have h0 : R1Poly p = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead
  rw [h0, Polynomial.natDegree_zero] at hpeq
  exact hp.ne_zero hpeq.symm

private theorem x_mul_x_sub_one_derivative_Rterm {p : ℕ} (hp : Nat.Prime p) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p) :
    X * (X - 1) * (X ^ (p - k) * (X - 1 : (ZMod p)[X]) ^ k).derivative =
      C (k : ZMod p) * (X ^ (p - k) * (X - 1) ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero,
    mul_one]
  have hpk_cast : C ((p - k : ℕ) : ZMod p) = -C (k : ZMod p) := by
    rw [Nat.cast_sub (by omega : k ≤ p), ZMod.natCast_self, zero_sub, map_neg]
  calc
    X * (X - 1) *
        (C ((p - k : ℕ) : ZMod p) * X ^ (p - k - 1) * (X - 1) ^ k +
          X ^ (p - k) * (C (k : ZMod p) * (X - 1) ^ (k - 1)))
        = C ((p - k : ℕ) : ZMod p) * (X - 1) * (X ^ (p - k - 1) * X) * (X - 1) ^ k +
            C (k : ZMod p) * X * X ^ (p - k) * ((X - 1) ^ (k - 1) * (X - 1)) := by ring
    _ = (C ((p - k : ℕ) : ZMod p) * (X - 1) + C (k : ZMod p) * X) *
          (X ^ (p - k) * (X - 1) ^ k) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p - k),
            ← pow_succ, Nat.sub_add_cancel hk1]
          ring
    _ = (-C (k : ZMod p) * (X - 1) + C (k : ZMod p) * X) * (X ^ (p - k) * (X - 1) ^ k) := by
          rw [hpk_cast]
    _ = C (k : ZMod p) * (X ^ (p - k) * (X - 1) ^ k) := by ring

/-- `R1Poly p = -L1Poly p` in `(ZMod p)[X]` for `p > 2`. -/
theorem R1Poly_eq_neg_L1Poly {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    R1Poly p = -L1Poly p := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg1 : (R1Poly p).natDegree < p := R1Poly_coeff_prime_eq_zero hp hp2
  have hdeg2 : (-L1Poly p).natDegree < p := by
    rw [Polynomial.natDegree_neg]; exact natDegree_L1Poly_lt hp
  have heval : (R1Poly p).eval 0 = (-L1Poly p).eval 0 := by
    have hR0 : (R1Poly p).eval 0 = 0 := by
      unfold R1Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hpk : p - k ≠ 0 := by have := (Finset.mem_Ico.mp hk).2; omega
      simp [hpk]
    have hL0 : (L1Poly p).eval 0 = 0 := by
      unfold L1Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hk0]
    simp [hR0, hL0]
  have hderiv : (R1Poly p).derivative = (-L1Poly p).derivative := by
    have hsum_term :
        X * (X - 1) * (R1Poly p).derivative = ∑ k ∈ Finset.Ico 1 p, X ^ (p - k) * (X - 1) ^ k := by
      unfold R1Poly
      rw [Polynomial.derivative_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
      have hkne := zmod_natCast_ne_zero hp hk1 hkp
      have hterm_d := x_mul_x_sub_one_derivative_Rterm hp hk1 hkp
      rw [mul_assoc (C _), Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        mul_left_comm (X * (X - 1)), hterm_d, ← mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ hkne, Polynomial.C_1, one_mul]
    have hgeom_p : ∑ k ∈ Finset.Ico 1 p, X ^ (p - k) * (X - 1 : (ZMod p)[X]) ^ k = -(X ^ p - X) := by
      have hfull :
          (X - (X - 1) : (ZMod p)[X]) *
              ∑ j ∈ Finset.range p, X ^ (p - 1 - j) * (X - 1) ^ j =
            X ^ p - (X - 1) ^ p := by
        rw [Finset.mul_sum]
        have htel :
            ∀ j ∈ Finset.range p,
              (X - (X - 1) : (ZMod p)[X]) * (X ^ (p - 1 - j) * (X - 1) ^ j) =
                X ^ (p - j) * (X - 1) ^ j - X ^ (p - (j + 1)) * (X - 1) ^ (j + 1) := by
          intro j hj
          have hjp : j < p := Finset.mem_range.mp hj
          calc
            (X - (X - 1) : (ZMod p)[X]) * (X ^ (p - 1 - j) * (X - 1) ^ j)
                = (X * X ^ (p - 1 - j)) * (X - 1) ^ j - X ^ (p - 1 - j) * ((X - 1) * (X - 1) ^ j) := by
                  ring
            _ = X ^ (p - j) * (X - 1) ^ j - X ^ (p - (j + 1)) * (X - 1) ^ (j + 1) := by
                  rw [← pow_succ' X, show p - 1 - j + 1 = p - j by omega,
                    show p - 1 - j = p - (j + 1) by omega, ← pow_succ' (X - 1)]
        rw [Finset.sum_congr rfl htel, Finset.sum_range_sub' (fun j => X ^ (p - j) * (X - 1) ^ j) p]
        simp
      have hsub_one : (X - (X - 1) : (ZMod p)[X]) = 1 := by ring
      rw [hsub_one, one_mul, X_sub_one_pow_prime hp (by omega)] at hfull
      have hmul_xm1 :
          X - 1 = (∑ j ∈ Finset.range p, X ^ (p - (j + 1)) * (X - 1 : (ZMod p)[X]) ^ (j + 1)) := by
        have h1 : (X - 1 : (ZMod p)[X]) = (X - 1) * (X ^ p - (X ^ p - 1)) := by ring
        conv_lhs => rw [h1, ← hfull, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j < p := Finset.mem_range.mp hj
        rw [show p - (j + 1) = p - 1 - j by omega, pow_succ' (X - 1) j]
        ring
      have hsplit_top :
          ∑ j ∈ Finset.range p, X ^ (p - (j + 1)) * (X - 1 : (ZMod p)[X]) ^ (j + 1) =
            (∑ k ∈ Finset.Ico 1 p, X ^ (p - k) * (X - 1) ^ k) + (X ^ p - 1) := by
        have hr : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
        rw [hr, Finset.sum_range_succ, show p - (p - 1 + 1) = 0 by omega,
          pow_zero, one_mul, show (p - 1) + 1 = p by omega, X_sub_one_pow_prime hp (by omega)]
        congr 1
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hjp : j < p - 1 := Finset.mem_range.mp hj
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hsplit_top] at hmul_xm1
      linear_combination -hmul_xm1
    have hRHS : X * (X - 1) * (-L1Poly p).derivative = -(X ^ p - X) := by
      rw [Polynomial.derivative_neg]
      calc
        X * (X - 1) * -(L1Poly p).derivative = -(X * (X - 1) * (L1Poly p).derivative) := by ring
        _ = -(X ^ p - X) := by rw [x_sub_one_mul_derivative_L1Poly hp]
    exact mul_left_cancel₀ (x_mul_x_sub_one_ne_zero hp) (hsum_term.trans (hgeom_p.trans hRHS.symm))
  exact poly_eq_of_derivative_eq_of_natDegree_lt_prime hp hdeg1 hdeg2 heval hderiv

/-- `L2Poly p - (L2Poly p).comp (1 - X) = R2Poly p` in `(ZMod p)[X]` for `p > 3`. -/
theorem L2Poly_sub_comp_eq_R2Poly {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    L2Poly p - (L2Poly p).comp (1 - X) = R2Poly p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hdeg1 : (L2Poly p - (L2Poly p).comp (1 - X)).natDegree < p := by
    have h1 := Polynomial.natDegree_sub_le (L2Poly p) ((L2Poly p).comp (1 - X))
    have ha := natDegree_L2Poly_lt hp
    have hb := natDegree_comp_one_sub_lt hp ha
    omega
  have hdeg2 : (R2Poly p).natDegree < p := R2Poly_coeff_prime_eq_zero hp hp3
  have heval : (L2Poly p - (L2Poly p).comp (1 - X)).eval 0 = (R2Poly p).eval 0 := by
    have hL0 : (L2Poly p).eval 0 = 0 := by
      unfold L2Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hk0]
    have hL1 : ((L2Poly p).comp (1 - X)).eval 0 = 0 := by
      rw [Polynomial.eval_comp]
      simp only [eval_sub, eval_one, eval_X, sub_zero]
      unfold L2Poly
      rw [eval_sum_eq]
      calc
        ∑ k ∈ Finset.Ico 1 p, (C (((k : ZMod p) ^ 2)⁻¹) * X ^ k).eval 1
            = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p) ^ 2)⁻¹ := by
              refine Finset.sum_congr rfl fun k _ => by simp
        _ = 0 := sum_inv_sq_eq_zero_zmod hp hp3
    have hR0 : (R2Poly p).eval 0 = 0 := by
      unfold R2Poly
      rw [eval_sum_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hpk : p - k ≠ 0 := by have := (Finset.mem_Ico.mp hk).2; omega
      simp [hpk]
    simp [hL0, hL1, hR0]
  have hderiv : (L2Poly p - (L2Poly p).comp (1 - X)).derivative = (R2Poly p).derivative := by
    have hcomp_mul : (X - 1) * ((L2Poly p).comp (1 - X)).derivative = L1Poly p := by
      have hcd : ((L2Poly p).comp (1 - X)).derivative = -((L2Poly p).derivative.comp (1 - X)) := by
        rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, zero_sub]
        ring
      have hc := congrArg (fun q : (ZMod p)[X] => q.comp (1 - X)) (x_mul_derivative_L2Poly hp)
      rw [Polynomial.mul_comp, Polynomial.X_comp, L1Poly_comp_one_sub hp hp2] at hc
      calc
        (X - 1) * ((L2Poly p).comp (1 - X)).derivative
            = (1 - X) * ((L2Poly p).derivative.comp (1 - X)) := by rw [hcd]; ring
        _ = L1Poly p := hc
    have hLHS :
        X * (X - 1) * (L2Poly p - (L2Poly p).comp (1 - X)).derivative = -L1Poly p := by
      rw [Polynomial.derivative_sub]
      calc
        X * (X - 1) * ((L2Poly p).derivative - ((L2Poly p).comp (1 - X)).derivative)
            = (X - 1) * (X * (L2Poly p).derivative) -
                X * ((X - 1) * ((L2Poly p).comp (1 - X)).derivative) := by ring
        _ = (X - 1) * L1Poly p - X * L1Poly p := by rw [x_mul_derivative_L2Poly hp, hcomp_mul]
        _ = -L1Poly p := by ring
    have hRHS : X * (X - 1) * (R2Poly p).derivative = -L1Poly p := by
      have hsum : X * (X - 1) * (R2Poly p).derivative = R1Poly p := by
        unfold R2Poly R1Poly
        rw [Polynomial.derivative_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
        have hkne := zmod_natCast_ne_zero hp hk1 hkp
        have hterm_d := x_mul_x_sub_one_derivative_Rterm hp hk1 hkp
        have hinv : ((k : ZMod p) ^ 2)⁻¹ * (k : ZMod p) = (k : ZMod p)⁻¹ := by
          rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hkne, mul_one]
        rw [mul_assoc (C _), Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          mul_left_comm (X * (X - 1)), hterm_d, ← mul_assoc, ← Polynomial.C_mul, hinv, ← mul_assoc]
      rw [hsum, R1Poly_eq_neg_L1Poly hp hp2]
    exact mul_left_cancel₀ (x_mul_x_sub_one_ne_zero hp) (hLHS.trans hRHS.symm)
  exact poly_eq_of_derivative_eq_of_natDegree_lt_prime hp hdeg1 hdeg2 heval hderiv

end PolyIdentities

section GoldenRingProof

/-- Golden-ratio quadratic ring `(ZMod p)[α] / (α^2 - α - 1)` represented as `c0 + c1 * α`. -/
@[ext]
structure GoldRing (p : ℕ) where
  c0 : ZMod p
  c1 : ZMod p

namespace GoldRing

variable {p : ℕ}

instance : Zero (GoldRing p) := ⟨⟨0, 0⟩⟩
instance : One (GoldRing p) := ⟨⟨1, 0⟩⟩
instance : Add (GoldRing p) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Sub (GoldRing p) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Neg (GoldRing p) := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
instance : Mul (GoldRing p) :=
  ⟨fun a b => ⟨a.c0 * b.c0 + a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1⟩⟩

@[simp] theorem zero_c0 : (0 : GoldRing p).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : GoldRing p).c1 = 0 := rfl
@[simp] theorem one_c0 : (1 : GoldRing p).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : GoldRing p).c1 = 0 := rfl
@[simp] theorem add_c0 (a b : GoldRing p) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : GoldRing p) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem sub_c0 (a b : GoldRing p) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : GoldRing p) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem neg_c0 (a : GoldRing p) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : GoldRing p) : (-a).c1 = -a.c1 := rfl
@[simp] theorem mul_c0 (a b : GoldRing p) : (a * b).c0 = a.c0 * b.c0 + a.c1 * b.c1 := rfl
@[simp] theorem mul_c1 (a b : GoldRing p) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1 := rfl

instance : CommRing (GoldRing p) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := (· * ·)
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := GoldRing.ext (Nat.cast_zero) rfl
  natCast_succ n := GoldRing.ext (Nat.cast_succ n) (add_zero (0 : ZMod p)).symm
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := GoldRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := GoldRing.ext (Int.cast_negSucc n) (neg_zero : -(0 : ZMod p) = 0).symm

/-- Canonical embedding `ZMod p →+* GoldRing p`. -/
def ofZMod (p : ℕ) : ZMod p →+* GoldRing p where
  toFun c := ⟨c, 0⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

instance instAlgebra (p : ℕ) : Algebra (ZMod p) (GoldRing p) :=
  RingHom.toAlgebra (ofZMod p)

theorem ofZMod_injective (p : ℕ) : Function.Injective (ofZMod p) := fun _ _ h =>
  congrArg GoldRing.c0 h

instance instCharP {p : ℕ} [hp : Fact p.Prime] : CharP (GoldRing p) p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have hc := congrArg GoldRing.c0 h
    change (n : ZMod p) = 0 at hc
    exact (ZMod.natCast_eq_zero_iff n p).mp hc
  · intro hd
    have hc : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hd
    ext
    · change (n : ZMod p) = 0; exact hc
    · rfl

/-- Generator `α` satisfying `α^2 = α + 1`. -/
def alpha (p : ℕ) : GoldRing p := ⟨0, 1⟩

/-- Conjugate `β = 1 - α` satisfying `α + β = 1` and `α * β = -1`. -/
def beta (p : ℕ) : GoldRing p := ⟨1, -1⟩

theorem alpha_sq (p : ℕ) : alpha p ^ 2 = alpha p + 1 := by
  rw [sq]; ext <;> simp [alpha]

theorem alpha_sub_alpha_sq (p : ℕ) : alpha p ^ 2 - alpha p = 1 := by
  rw [alpha_sq]; ring

theorem alpha_add_beta (p : ℕ) : alpha p + beta p = 1 := by
  ext <;> simp [alpha, beta]

theorem alpha_mul_beta (p : ℕ) : alpha p * beta p = -1 := by
  ext <;> simp [alpha, beta]

theorem neg_beta_mul_alpha (p : ℕ) : (-beta p) * alpha p = 1 := by
  calc
    (-beta p) * alpha p = -(alpha p * beta p) := by ring
    _ = -(-1) := by rw [alpha_mul_beta]
    _ = 1 := neg_neg 1

theorem two_alpha_sub_one_sq (p : ℕ) : (2 * alpha p - 1) ^ 2 = ofZMod p 5 := by
  rw [(map_ofNat (ofZMod p) 2).symm, sq]
  ext <;> simp [alpha, ofZMod] <;> ring

end GoldRing

/-- Finite dilogarithm sum evaluated at `x : GoldRing p`. -/
noncomputable def L2Eval {p : ℕ} (x : GoldRing p) : GoldRing p :=
  ∑ k ∈ Finset.Ico 1 p, GoldRing.ofZMod p (((k : ZMod p) ^ 2)⁻¹) * x ^ k

private theorem aeval_L2Poly {p : ℕ} (x : GoldRing p) :
    Polynomial.aeval (R := ZMod p) x (L2Poly p) = L2Eval x := by
  let φ := GoldRing.ofZMod p
  change Polynomial.eval₂ φ x (L2Poly p) = L2Eval x
  unfold L2Poly L2Eval
  rw [eval₂_sum_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, φ]

private theorem L2Eval_inv {p : ℕ} (hp : Nat.Prime p) {x y : GoldRing p} (hxy : x * y = 1) :
    L2Eval y = y ^ p * L2Eval x := by
  unfold L2Eval
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => p - k) ?hi ?inj ?surj ?eq
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a ha b hb h
    rcases Finset.mem_Ico.mp ha with ⟨_, hap⟩
    rcases Finset.mem_Ico.mp hb with ⟨_, hbp⟩
    omega
  · intro b hb
    rcases Finset.mem_Ico.mp hb with ⟨hb1, hbp⟩
    exact ⟨p - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
    have : Fact p.Prime := ⟨hp⟩
    have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      rw [Nat.cast_sub (by omega : k ≤ p), ZMod.natCast_self, zero_sub]
    have hpow : y ^ k = y ^ p * x ^ (p - k) := by
      calc
        y ^ k = y ^ k * (x * y) ^ (p - k) := by rw [hxy, one_pow, mul_one]
        _ = y ^ (k + (p - k)) * x ^ (p - k) := by rw [mul_pow]; ring
        _ = y ^ p * x ^ (p - k) := by rw [Nat.add_sub_cancel' (by omega : k ≤ p)]
    rw [hcast, neg_sq, hpow]
    ring

private theorem L2Eval_half_sq {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (z : GoldRing p) :
    ∑ j ∈ Finset.Ico 1 ((p - 1) / 2 + 1),
        GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (z ^ 2) ^ j =
      2 * (L2Eval z + L2Eval (-z)) := by
  have : Fact p.Prime := ⟨hp⟩
  set m := (p - 1) / 2
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hm_eq : 2 * m + 1 = p := by omega
  have hsum_even :
      L2Eval z + L2Eval (-z) =
        ∑ k ∈ (Finset.Ico 1 p).filter Even,
          2 * (GoldRing.ofZMod p (((k : ZMod p) ^ 2)⁻¹) * z ^ k) := by
    unfold L2Eval
    rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 p) Even]
    have hodd0 :
        ∑ k ∈ (Finset.Ico 1 p).filter (fun k => ¬ Even k),
          (GoldRing.ofZMod p (((k : ZMod p) ^ 2)⁻¹) * z ^ k +
            GoldRing.ofZMod p (((k : ZMod p) ^ 2)⁻¹) * (-z) ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hodd : Odd k := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
      rw [hodd.neg_pow]
      ring
    rw [hodd0, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hev : Even k := (Finset.mem_filter.mp hk).2
    rw [hev.neg_pow]
    ring
  have hbij :
      ∑ k ∈ (Finset.Ico 1 p).filter Even,
          2 * (GoldRing.ofZMod p (((k : ZMod p) ^ 2)⁻¹) * z ^ k) =
        ∑ j ∈ Finset.Ico 1 (m + 1),
          GoldRing.ofZMod p ((2 : ZMod p)⁻¹) *
            (GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (z ^ 2) ^ j) := by
    refine Finset.sum_bij (fun k _ => k / 2) ?hi ?inj ?surj ?eq
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIco, hev⟩
      rcases Finset.mem_Ico.mp hkIco with ⟨hk1, hkp⟩
      rcases hev with ⟨j, rfl⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      rcases Finset.mem_filter.mp ha with ⟨_, hae⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hbe⟩
      rcases hae with ⟨ja, rfl⟩
      rcases hbe with ⟨jb, rfl⟩
      omega
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hjm⟩
      refine ⟨2 * j, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨j, by ring⟩⟩, by omega⟩
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hev⟩
      rcases hev with ⟨j, rfl⟩
      have hdiv : (j + j) / 2 = j := by omega
      rw [hdiv]
      have h4 : ((((j + j : ℕ) : ZMod p) ^ 2)⁻¹) =
          ((4 : ZMod p)⁻¹) * (((j : ZMod p) ^ 2)⁻¹) := by
        have hc : ((j + j : ℕ) : ZMod p) = 2 * (j : ZMod p) := by push_cast; ring
        rw [hc, mul_pow, show (2 : ZMod p) ^ 2 = 4 by norm_num, mul_inv]
      have h24 : (2 : GoldRing p) * GoldRing.ofZMod p ((4 : ZMod p)⁻¹) =
          GoldRing.ofZMod p ((2 : ZMod p)⁻¹) := by
        have h2ne : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero hp (by decide) hp2
        have hc2 : (2 : GoldRing p) = GoldRing.ofZMod p 2 :=
          (map_ofNat (GoldRing.ofZMod p) 2).symm
        rw [hc2, ← map_mul]
        congr 1
        rw [show (4 : ZMod p) = 2 * 2 by norm_num, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ h2ne, one_mul]
      have hpow_j : z ^ (j + j) = (z ^ 2) ^ j := by
        rw [show j + j = 2 * j by omega, pow_mul]
      rw [h4, map_mul, hpow_j]
      calc
        2 * ((GoldRing.ofZMod p ((4 : ZMod p)⁻¹) * GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹)) * (z ^ 2) ^ j)
            = (2 * GoldRing.ofZMod p ((4 : ZMod p)⁻¹)) *
                (GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (z ^ 2) ^ j) := by ring
        _ = GoldRing.ofZMod p ((2 : ZMod p)⁻¹) *
                (GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (z ^ 2) ^ j) := by rw [h24]
  have h1 := hsum_even.trans hbij
  rw [← Finset.mul_sum] at h1
  have h2eq : (2 : GoldRing p) * GoldRing.ofZMod p ((2 : ZMod p)⁻¹) = 1 := by
    have hc2 : (2 : GoldRing p) = GoldRing.ofZMod p 2 :=
      (map_ofNat (GoldRing.ofZMod p) 2).symm
    have h2ne : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero hp (by decide) hp2
    rw [hc2, ← map_mul, mul_inv_cancel₀ h2ne, map_one]
  calc
    ∑ j ∈ Finset.Ico 1 (m + 1), GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (z ^ 2) ^ j
        = (2 * GoldRing.ofZMod p ((2 : ZMod p)⁻¹)) *
            ∑ j ∈ Finset.Ico 1 (m + 1), GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (z ^ 2) ^ j := by
          rw [h2eq, one_mul]
    _ = 2 * (L2Eval z + L2Eval (-z)) := by rw [mul_assoc, ← h1]

private theorem L2Eval_sq {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) {x y : GoldRing p}
    (hxy : x * y = 1) :
    L2Eval (x ^ 2) =
      2 * (1 + x ^ p) * L2Eval x + 2 * (1 - x ^ p) * L2Eval (-x) := by
  have : Fact p.Prime := ⟨hp⟩
  set m := (p - 1) / 2
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hm_eq : 2 * m + 1 = p := by omega
  have hp_odd_prop : Odd p := Nat.odd_iff.mpr hp_odd
  have hsplit :
      L2Eval (x ^ 2) =
        (∑ j ∈ Finset.Ico 1 (m + 1), GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (x ^ 2) ^ j) +
          ∑ j ∈ Finset.Ico (m + 1) p, GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (x ^ 2) ^ j := by
    unfold L2Eval
    rw [Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ p)]
  have htop :
      ∑ j ∈ Finset.Ico (m + 1) p, GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (x ^ 2) ^ j =
        2 * x ^ p * (L2Eval x - L2Eval (-x)) := by
    have hbij :
        ∑ j ∈ Finset.Ico (m + 1) p, GoldRing.ofZMod p (((j : ZMod p) ^ 2)⁻¹) * (x ^ 2) ^ j =
          (x ^ 2) ^ p *
            ∑ i ∈ Finset.Ico 1 (m + 1), GoldRing.ofZMod p (((i : ZMod p) ^ 2)⁻¹) * (y ^ 2) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => p - j) ?hi ?inj ?surj ?eq
      · intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨hjm, hjp⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h
        rcases Finset.mem_Ico.mp ha with ⟨_, hap⟩
        rcases Finset.mem_Ico.mp hb with ⟨_, hbp⟩
        omega
      · intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨hi1, him⟩
        exact ⟨p - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨hjm, hjp⟩
        have hcast : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
          rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
        have hsq_xy : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, hxy, one_pow]
        have hpow : (x ^ 2) ^ j = (x ^ 2) ^ p * (y ^ 2) ^ (p - j) := by
          calc
            (x ^ 2) ^ j = (x ^ 2) ^ j * (x ^ 2 * y ^ 2) ^ (p - j) := by
              rw [hsq_xy, one_pow, mul_one]
            _ = (x ^ 2) ^ (j + (p - j)) * (y ^ 2) ^ (p - j) := by
              rw [mul_pow, ← mul_assoc, ← pow_add]
            _ = (x ^ 2) ^ p * (y ^ 2) ^ (p - j) := by
              rw [Nat.add_sub_cancel' (by omega : j ≤ p)]
        rw [hcast, neg_sq, hpow]
        ring
    rw [hbij, L2Eval_half_sq hp hp2 y, L2Eval_inv hp hxy]
    have hneg_xy : (-x) * (-y) = 1 := by rw [neg_mul_neg]; exact hxy
    rw [L2Eval_inv hp hneg_xy, hp_odd_prop.neg_pow]
    have hxy_p : x ^ p * y ^ p = 1 := by rw [← mul_pow, hxy, one_pow]
    calc
      (x ^ 2) ^ p * (2 * (y ^ p * L2Eval x + -y ^ p * L2Eval (-x)))
          = 2 * (x ^ p * (x ^ p * y ^ p)) * (L2Eval x - L2Eval (-x)) := by
            rw [← pow_mul, mul_comm 2 p, pow_mul]; ring
      _ = 2 * x ^ p * (L2Eval x - L2Eval (-x)) := by rw [hxy_p, mul_one]
  rw [hsplit, L2Eval_half_sq hp hp2 x, htop]
  ring

private theorem alt_centralBinom_eq_four_pow_choose {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    {n : ℕ} (hn : n ≤ (p - 1) / 2) :
    (-1 : ZMod p) ^ n * (Nat.centralBinom n : ZMod p) =
      (4 : ZMod p) ^ n * (Nat.choose ((p - 1) / 2) n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set m := (p - 1) / 2
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hm_eq : 2 * m + 1 = p := by omega
  induction n with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ m := by omega
    have hkp : k + 1 < p := by omega
    have hk1_ne : (k + 1 : ZMod p) ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using zmod_natCast_ne_zero hp (Nat.succ_pos k) hkp
    have hmul1 : ((k + 1 : ℕ) : ZMod p) * (Nat.choose m (k + 1) : ZMod p) =
        ((m - k : ℕ) : ZMod p) * (Nat.choose m k : ZMod p) := by
      have h := Nat.choose_succ_right_eq m k
      have hc := congrArg (Nat.cast : ℕ → ZMod p) h
      push_cast at hc ⊢
      linear_combination hc
    have hmul2 : ((k + 1 : ℕ) : ZMod p) * (Nat.centralBinom (k + 1) : ZMod p) =
        2 * (2 * (k : ZMod p) + 1) * (Nat.centralBinom k : ZMod p) := by
      have hf := Nat.succ_mul_centralBinom_succ k
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hf
      push_cast at hc ⊢
      linear_combination hc
    have hm_lin : 4 * (((m - k : ℕ) : ZMod p)) = -2 * (2 * (k : ZMod p) + 1) := by
      rw [Nat.cast_sub hk_le]
      have hm2 : 2 * (m : ZMod p) + 1 = 0 := by
        have h := congrArg (Nat.cast : ℕ → ZMod p) hm_eq
        push_cast at h
        rw [ZMod.natCast_self] at h
        exact h
      linear_combination 2 * hm2
    have hfull :
        ((k + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (k + 1) * (Nat.centralBinom (k + 1) : ZMod p)) =
          ((k + 1 : ℕ) : ZMod p) * ((4 : ZMod p) ^ (k + 1) * (Nat.choose m (k + 1) : ZMod p)) := by
      calc
        ((k + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (k + 1) * (Nat.centralBinom (k + 1) : ZMod p))
            = (-1 : ZMod p) ^ (k + 1) * (((k + 1 : ℕ) : ZMod p) * (Nat.centralBinom (k + 1) : ZMod p)) := by
              ring
        _ = (-1 : ZMod p) ^ (k + 1) * (2 * (2 * (k : ZMod p) + 1) * (Nat.centralBinom k : ZMod p)) := by
              rw [hmul2]
        _ = (-2 * (2 * (k : ZMod p) + 1)) * ((-1 : ZMod p) ^ k * (Nat.centralBinom k : ZMod p)) := by
              rw [pow_succ]; ring
        _ = (4 * ((m - k : ℕ) : ZMod p)) * ((4 : ZMod p) ^ k * (Nat.choose m k : ZMod p)) := by
              rw [ih hk_le, ← hm_lin]
        _ = (4 : ZMod p) ^ (k + 1) * (((m - k : ℕ) : ZMod p) * (Nat.choose m k : ZMod p)) := by
              rw [pow_succ]; ring
        _ = (4 : ZMod p) ^ (k + 1) * (((k + 1 : ℕ) : ZMod p) * (Nat.choose m (k + 1) : ZMod p)) := by
              rw [← hmul1]
        _ = ((k + 1 : ℕ) : ZMod p) * ((4 : ZMod p) ^ (k + 1) * (Nat.choose m (k + 1) : ZMod p)) := by
              ring
    have hcast_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by push_cast; exact hk1_ne
    exact mul_left_cancel₀ hcast_ne hfull

/--
For every prime `p > 3`,
`5 * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2), (-1)^n * C(2n, n) / n^2 ≡ 0 [MOD p]`.
-/
theorem five_mul_sum_alt_centralBinom_div_sq_eq_zero {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    (5 : ZMod p) * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
      (-1 : ZMod p) ^ n * (Nat.centralBinom n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  let φ := GoldRing.ofZMod p
  set α := GoldRing.alpha p
  set β := GoldRing.beta p
  have ha_sq : α ^ 2 = α + 1 := GoldRing.alpha_sq p
  have ha_sub : α ^ 2 - α = 1 := GoldRing.alpha_sub_alpha_sq p
  have hab_add : α + β = 1 := GoldRing.alpha_add_beta p
  have hab_mul : α * β = -1 := GoldRing.alpha_mul_beta p
  have hnb_a : (-β) * α = 1 := GoldRing.neg_beta_mul_alpha p
  have h5_sq : (2 * α - 1) ^ 2 = φ 5 := GoldRing.two_alpha_sub_one_sq p
  have hb_eq : 1 - α = β := by linear_combination -hab_add
  have ha1_eq : α - 1 = -β := by linear_combination hab_add
  have ha_p_add : α ^ p + β ^ p = 1 := by
    have hc := add_pow_char α β p
    rw [hab_add, one_pow] at hc
    exact hc.symm
  have hab_p_mul : α ^ p * β ^ p = -1 := by
    rw [← mul_pow, hab_mul, hp_odd.neg_one_pow]
  have h2ap1_sq : (2 * α ^ p - 1) ^ 2 = φ 5 := by
    have hdiff : 2 * α ^ p - 1 = (2 * α - 1) ^ p := by
      have hs : α ^ p - β ^ p = (α - β) ^ p := (sub_pow_char α β).symm
      have h1 : 2 * α ^ p - 1 = α ^ p - β ^ p := by linear_combination ha_p_add
      have h2 : 2 * α - 1 = α - β := by linear_combination hab_add
      rw [h1, hs, h2]
    rw [hdiff, ← pow_mul, mul_comm p 2, pow_mul, h5_sq]
    change (φ 5) ^ p = φ 5
    rw [← RingHom.map_pow, ZMod.pow_card]
  have hL2_sub : L2Eval α - L2Eval β = α ^ p * L2Eval (β ^ 2) := by
    have hpoly := congrArg (Polynomial.aeval (R := ZMod p) α) (L2Poly_sub_comp_eq_R2Poly hp hp3)
    rw [map_sub, Polynomial.aeval_comp, map_sub, map_one, Polynomial.aeval_X,
      hb_eq, aeval_L2Poly, aeval_L2Poly] at hpoly
    have hR2 : Polynomial.aeval (R := ZMod p) α (R2Poly p) = α ^ p * L2Eval (β ^ 2) := by
      change Polynomial.eval₂ φ α (R2Poly p) = α ^ p * L2Eval (β ^ 2)
      unfold R2Poly L2Eval
      rw [eval₂_sum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one]
      have hterm : α ^ (p - k) * (α - 1) ^ k = α ^ p * (β ^ 2) ^ k := by
        rw [ha1_eq]
        calc
          α ^ (p - k) * (-β) ^ k = α ^ (p - k) * (-β) ^ k * ((-β) * α) ^ k := by
            rw [hnb_a, one_pow, mul_one]
          _ = α ^ ((p - k) + k) * ((-β) ^ 2) ^ k := by
            rw [mul_pow, pow_add, ← pow_mul, mul_comm 2 k, pow_mul]; ring
          _ = α ^ p * (β ^ 2) ^ k := by
            rw [Nat.sub_add_cancel (by omega : k ≤ p), neg_sq]
      rw [mul_assoc, hterm]
      change φ (((k : ZMod p) ^ 2)⁻¹) * (α ^ p * (β ^ 2) ^ k) =
        α ^ p * (φ (((k : ZMod p) ^ 2)⁻¹) * (β ^ 2) ^ k)
      ring
    exact hpoly.trans hR2
  have hb_inv : β * (-α) = 1 := by
    calc
      β * (-α) = -(α * β) := by ring
      _ = 1 := by rw [hab_mul, neg_neg]
  have hL2_inv_b : L2Eval (-β) = (-β) ^ p * L2Eval α :=
    L2Eval_inv hp (x := α) (y := -β) (by rw [mul_comm]; exact hnb_a)
  have hL2_sq_b :
      L2Eval (β ^ 2) = 2 * (1 + β ^ p) * L2Eval β + 2 * (1 - β ^ p) * L2Eval (-β) :=
    L2Eval_sq hp hp2 hb_inv
  have hlin : (2 * α ^ p - 1) * (L2Eval α + L2Eval β) = 0 := by
    rw [hL2_sq_b, hL2_inv_b, hp_odd.neg_pow] at hL2_sub
    have he1 : 1 - β ^ p = α ^ p := by linear_combination -ha_p_add
    rw [he1] at hL2_sub
    have hc1 : α ^ p * (2 * (1 + β ^ p)) = 2 * α ^ p - 2 := by
      calc
        α ^ p * (2 * (1 + β ^ p)) = 2 * α ^ p + 2 * (α ^ p * β ^ p) := by ring
        _ = 2 * α ^ p - 2 := by rw [hab_p_mul]; ring
    have hc2 : α ^ p * (2 * α ^ p * -β ^ p) = 2 * α ^ p := by
      calc
        α ^ p * (2 * α ^ p * -β ^ p) = -2 * α ^ p * (α ^ p * β ^ p) := by ring
        _ = 2 * α ^ p := by rw [hab_p_mul]; ring
    have hL2_sub' : L2Eval α - L2Eval β = (2 * α ^ p - 2) * L2Eval β + 2 * α ^ p * L2Eval α := by
      calc
        L2Eval α - L2Eval β
            = α ^ p * (2 * (1 + β ^ p) * L2Eval β + 2 * α ^ p * (-β ^ p * L2Eval α)) := hL2_sub
        _ = (α ^ p * (2 * (1 + β ^ p))) * L2Eval β + (α ^ p * (2 * α ^ p * -β ^ p)) * L2Eval α := by
              ring
        _ = (2 * α ^ p - 2) * L2Eval β + 2 * α ^ p * L2Eval α := by rw [hc1, hc2]
    linear_combination -hL2_sub'
  have h5_sum_gold : φ 5 * (L2Eval α + L2Eval β) = 0 := by
    calc
      φ 5 * (L2Eval α + L2Eval β) = (2 * α ^ p - 1) ^ 2 * (L2Eval α + L2Eval β) := by rw [h2ap1_sq]
      _ = (2 * α ^ p - 1) * ((2 * α ^ p - 1) * (L2Eval α + L2Eval β)) := by ring
      _ = 0 := by rw [hlin, mul_zero]
  have hP2 := congrArg (Polynomial.aeval (R := ZMod p) α) (P2Poly_eq_two_mul_L2_add_comp hp hp3)
  rw [map_mul, Polynomial.aeval_C, map_add, Polynomial.aeval_comp, map_sub, map_one,
    Polynomial.aeval_X, hb_eq, aeval_L2Poly, aeval_L2Poly] at hP2
  have hP2_eval :
      Polynomial.aeval (R := ZMod p) α (P2Poly p) =
        φ (∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
          (-1 : ZMod p) ^ n * (Nat.centralBinom n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹) := by
    change Polynomial.eval₂ φ α (P2Poly p) = _
    unfold P2Poly
    rw [eval₂_sum_eq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_Ico.mp hn with ⟨_, hnp⟩
    have hn_le : n ≤ (p - 1) / 2 := by omega
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, ha_sub, one_pow, mul_one]
    congr 1
    rw [← alt_centralBinom_eq_four_pow_choose hp hp2 hn_le]
  have h5_mul_eval :
      φ ((5 : ZMod p) * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
          (-1 : ZMod p) ^ n * (Nat.centralBinom n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹) = 0 := by
    rw [RingHom.map_mul, ← hP2_eval, hP2]
    change φ 5 * ((φ 2) * (L2Eval α + L2Eval β)) = 0
    calc
      φ 5 * (φ 2 * (L2Eval α + L2Eval β)) = φ 2 * (φ 5 * (L2Eval α + L2Eval β)) := by ring
      _ = 0 := by rw [h5_sum_gold, mul_zero]
  rw [← RingHom.map_zero φ] at h5_mul_eval
  exact GoldRing.ofZMod_injective p h5_mul_eval

/--
Divisibility lift to `ZMod (p ^ r)`:
for every prime `p > 3` and `r ≠ 0`,
`(p : ZMod (p ^ r)) ∣ 5 * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2), (-1)^n * C(2n, n) * (n^2)⁻¹`.
-/
theorem p_dvd_five_mul_sum_alt_centralBinom_div_sq {p r : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p)
    (hr : r ≠ 0) :
    (p : ZMod (p ^ r)) ∣
      (5 : ZMod (p ^ r)) * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
        (-1 : ZMod (p ^ r)) ^ n * (Nat.centralBinom n : ZMod (p ^ r)) * ((n : ZMod (p ^ r)) ^ 2)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod (p ^ r) →+* ZMod p := ZMod.castHom (dvd_pow_self p hr) (ZMod p)
  set S : ZMod (p ^ r) :=
    (5 : ZMod (p ^ r)) * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
      (-1 : ZMod (p ^ r)) ^ n * (Nat.centralBinom n : ZMod (p ^ r)) * ((n : ZMod (p ^ r)) ^ 2)⁻¹
  have hf_sum : f S = 0 := by
    dsimp [S]
    rw [map_mul, map_ofNat, map_sum]
    have heach :
        (5 : ZMod p) * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
            f ((-1 : ZMod (p ^ r)) ^ n * (Nat.centralBinom n : ZMod (p ^ r)) *
              ((n : ZMod (p ^ r)) ^ 2)⁻¹) =
          (5 : ZMod p) * ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
            (-1 : ZMod p) ^ n * (Nat.centralBinom n : ZMod p) * ((n : ZMod p) ^ 2)⁻¹ := by
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_Ico.mp hn with ⟨hn1, hnp⟩
      have hnp' : n < p := by omega
      have hn_cop : Nat.Coprime (n ^ 2) (p ^ r) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn1 hnp')).symm.pow_left 2).pow_right r
      have hn_inv : ((n : ZMod (p ^ r)) ^ 2) * ((n : ZMod (p ^ r)) ^ 2)⁻¹ = 1 := by
        rw [mul_comm]
        have hu : IsUnit ((n : ZMod (p ^ r)) ^ 2) := by
          simpa [Nat.cast_pow] using (ZMod.isUnit_iff_coprime (n ^ 2) (p ^ r)).mpr hn_cop
        exact ZMod.inv_mul_of_unit ((n : ZMod (p ^ r)) ^ 2) hu
      have hfn_inv : f (((n : ZMod (p ^ r)) ^ 2)⁻¹) = ((n : ZMod p) ^ 2)⁻¹ := by
        have h1 : f ((n : ZMod (p ^ r)) ^ 2) * f (((n : ZMod (p ^ r)) ^ 2)⁻¹) = 1 := by
          rw [← map_mul, hn_inv, map_one]
        have hf2 : f ((n : ZMod (p ^ r)) ^ 2) = (n : ZMod p) ^ 2 := by
          rw [map_pow, map_natCast]
        rw [hf2] at h1
        exact eq_inv_of_mul_eq_one_right h1
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hfn_inv]
    rw [heach]
    exact five_mul_sum_alt_centralBinom_div_sq_eq_zero hp hp3
  have hval : (S.val : ZMod p) = 0 := by
    calc
      (S.val : ZMod p) = f (S.val : ZMod (p ^ r)) := by rw [map_natCast]
      _ = f S := by rw [ZMod.natCast_zmod_val S]
      _ = 0 := hf_sum
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff S.val p).mp hval
  refine ⟨(q : ZMod (p ^ r)), ?_⟩
  calc
    S = (S.val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val S).symm
    _ = ((p * q : ℕ) : ZMod (p ^ r)) := by rw [hq]
    _ = (p : ZMod (p ^ r)) * (q : ZMod (p ^ r)) := by push_cast; rfl

end GoldenRingProof

end GuilleraSupercong.FiniteDilog
