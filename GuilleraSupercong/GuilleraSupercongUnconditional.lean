module

public import GuilleraSupercong.FiniteDilog
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

public section

/-!
# Unconditional Formal Proofs of Guillera–Zudilin Supercongruences

This file contains **zero-hypothesis**, self-contained formal proofs in Lean 4 of two
Wilf–Zeilberger supercongruences proved by Jesús Guillera and Wadim Zudilin (*Proc. Amer.
Math. Soc.* 140 (2012), Eqs. (10) and (11), `arXiv:1004.4337`):

1. `guillera_zudilin_supercongruence_10` (for all odd primes `p ≠ 2`):
   $$\sum_{n=0}^{(p-1)/2} \binom{2n}{n}^3 \frac{3n+1}{2^{4n}} \equiv p \pmod{p^3}.$$

2. `guillera_zudilin_supercongruence_11` (for all primes `p > 3`):
   $$\sum_{n=0}^{(p-1)/2} (-1)^n \binom{2n}{n}^5 \frac{10n^2+6n+1}{2^{8n}} \equiv p^2 \pmod{p^5}.$$

Only the final theorem statements need to be audited if treating the internal proof bodies
as a kernel-checked black box.

## Proof Architecture
1. **Modular Pochhammer & unit infrastructure** in `ZMod (p ^ r)`: for any odd prime `p`,
   `2` and `n!` (`n < p`) are units, giving the finite identity
   `zPoch (2⁻¹) n * (n!)⁻¹ = C(2n, n) * (2^(2n))⁻¹`.
2. **Finite WZ telescoping** (`F10, G10` in `ZMod (p ^ 3)` and `F11, G11` in `ZMod (p ^ 5)`):
   summing the exact rational-polynomial WZ relations over `0 ≤ n ≤ (p - 1) / 2` and
   `1 ≤ k ≤ (p - 1) / 2` makes the boundary terms `G((p + 1) / 2, k)` vanish identically
   because they carry factors `p^3` (in Eq. (10)) and `p^5` (in Eq. (11)).
3. **Finite dilogarithm identity & congruence mod `p^5` for Eq. (11)**: at `k = (p - 1) / 2`,
   the `n = 0` term gives `p^2`, while the `n ≥ 1` terms carry `p^4` multiplied by
   `5 * ∑_{n=1}^{(p-1)/2} (-1)^n C(2n, n) / n^2` modulo `p`. The companion module
   `GuilleraSupercong.FiniteDilog` proves that this sum vanishes modulo `p` for every `p > 3`
   via Mattarei–Tauraso's polynomial dilogarithm equations in `(ZMod p)[X]` and the quadratic
   ring `(ZMod p)[α] / (α^2 - α - 1)`, lifting the full identity to `ZMod (p ^ 5)`.
4. **Staver's identity & congruence mod `p^3` for Eq. (10)**: at `k = (p - 1) / 2`, the
   remaining `p^2`-coefficient reduces to `∑_{n=1}^{(p-1)/2} C(2n, n) / n` modulo `p` for `p > 3`
   (and `p = 3` is checked directly). An elementary linear-certificate telescoping proof establishes
   Staver's rational identity
   `∑_{n=1}^N C(2n, n) / n = ((N + 1) / 3) * C(2N + 1, N) * ∑_{n=1}^N 1 / (n^2 * C(N, n)^2)`,
   which vanishes mod `p` at `N = (p - 1) / 2` since `p ∣ C(p, (p - 1) / 2)`.
-/

namespace GuilleraSupercong.GuilleraSupercongUnconditional

/-! ## Section 1: Modular Units & Pochhammer Calculus in `ZMod (p ^ r)` -/

/-- Rising Pochhammer symbol over any commutative ring `R`. -/
@[expose] public def zPoch {R : Type*} [CommRing R] (a : R) : ℕ → R
  | 0 => 1
  | n + 1 => zPoch a n * (a + (n : R))

@[simp] theorem zPoch_zero {R : Type*} [CommRing R] (a : R) : zPoch a 0 = 1 := rfl
theorem zPoch_succ {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    zPoch a (n + 1) = zPoch a n * (a + (n : R)) := rfl

theorem zPoch_add_one {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    a * zPoch (a + 1) n = zPoch a n * (a + (n : R)) := by
  induction n with
  | zero => simp [zPoch]
  | succ n ih =>
    calc
      a * zPoch (a + 1) (n + 1) = (a * zPoch (a + 1) n) * (a + 1 + (n : R)) := by
        rw [zPoch_succ]; ring
      _ = (zPoch a n * (a + (n : R))) * (a + 1 + (n : R)) := by rw [ih]
      _ = zPoch a (n + 1) * (a + ((n + 1 : ℕ) : R)) := by
        rw [zPoch_succ]
        push_cast
        ring

theorem zPoch_sub_one_succ {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    zPoch (a - 1) (m + 1) = (a - 1) * zPoch a m := by
  have h := zPoch_add_one (a - 1) m
  have heq : (a - 1) + 1 = a := by ring
  rw [heq] at h
  rw [zPoch_succ, ← h]

private theorem p_dvd_zPoch_add_one_sub_fac {R : Type*} [CommRing R] (c : R) (m : ℕ) :
    c ∣ zPoch (c + 1) m - (m.factorial : R) := by
  induction m with
  | zero => simp [zPoch]
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    have hstep : zPoch (c + 1) (m + 1) - ((m + 1).factorial : R) =
        (zPoch (c + 1) m - (m.factorial : R)) * ((m : R) + 1) + zPoch (c + 1) m * c := by
      rw [zPoch_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hstep, hq]
    refine ⟨q * ((m : R) + 1) + zPoch (c + 1) m, ?_⟩
    ring

private theorem two_mul_inv_zmod_pow {p r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 (p ^ r) := by
    refine Nat.Coprime.pow_right r ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm
  rw [mul_comm]
  exact ZMod.inv_mul_of_unit (2 : ZMod (p ^ r)) ((ZMod.isUnit_iff_coprime 2 (p ^ r)).mpr hcop)

private theorem nat_mul_inv_zmod_pow {p r m : ℕ} (hp : Nat.Prime p) (hm : m < p) (hm0 : 0 < m) :
    (m : ZMod (p ^ r)) * (m : ZMod (p ^ r))⁻¹ = 1 := by
  have hcop : Nat.Coprime m (p ^ r) := by
    refine Nat.Coprime.pow_right r ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h =>
      Nat.not_lt_of_ge (Nat.le_of_dvd hm0 h) hm).symm
  rw [mul_comm]
  exact ZMod.inv_mul_of_unit (m : ZMod (p ^ r)) ((ZMod.isUnit_iff_coprime m (p ^ r)).mpr hcop)

private theorem fac_mul_inv_zmod_pow {p r n : ℕ} (hp : Nat.Prime p) (hn : n < p) :
    (n.factorial : ZMod (p ^ r)) * (n.factorial : ZMod (p ^ r))⁻¹ = 1 := by
  have hcop : Nat.Coprime (n.factorial) (p ^ r) := by
    refine Nat.Coprime.pow_right r ?_
    exact (hp.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_le_of_gt hn (hp.dvd_factorial.mp hd)).symm
  rw [mul_comm]
  exact ZMod.inv_mul_of_unit (n.factorial : ZMod (p ^ r))
    ((ZMod.isUnit_iff_coprime (n.factorial) (p ^ r)).mpr hcop)

private theorem two_pow_mul_inv_zmod_pow {p r k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ r)) ^ k * ((2 : ZMod (p ^ r)) ^ k)⁻¹ = 1 := by
  have hcop : Nat.Coprime (2 ^ k) (p ^ r) := by
    refine Nat.Coprime.pow_right r (Nat.Coprime.pow_left k ?_)
    exact (hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm
  have h := ZMod.inv_mul_of_unit ((2 ^ k : ℕ) : ZMod (p ^ r))
    ((ZMod.isUnit_iff_coprime (2 ^ k) (p ^ r)).mpr hcop)
  push_cast at h
  rw [mul_comm]
  exact h

private theorem centralBinom_mul_fac_sq (n : ℕ) :
    Nat.centralBinom n * n.factorial * n.factorial = (2 * n).factorial := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + n by omega)
  rw [show n + n - n = n by omega, ← two_mul] at hmul
  exact hmul

private theorem four_pow_mul_fac_mul_zPoch_half {R : Type*} [CommRing R] {inv2 : R}
    (h2 : (2 : R) * inv2 = 1) (n : ℕ) :
    (4 : R) ^ n * (n.factorial : R) * zPoch inv2 n = ((2 * n).factorial : R) := by
  induction n with
  | zero => simp [zPoch]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ, zPoch_succ]
    push_cast
    have hid : (2 : R) * (inv2 + (n : R)) = 2 * (n : R) + 1 := by
      calc
        (2 : R) * (inv2 + (n : R)) = (2 : R) * inv2 + 2 * (n : R) := by ring
        _ = 1 + 2 * (n : R) := by rw [h2]
        _ = 2 * (n : R) + 1 := by ring
    calc
      (4 : R) ^ n * 4 * (((n : R) + 1) * (n.factorial : R)) * (zPoch inv2 n * (inv2 + (n : R)))
          = 2 * ((n : R) + 1) * ((4 : R) ^ n * (n.factorial : R) * zPoch inv2 n) *
              (2 * (inv2 + (n : R))) := by ring
      _ = 2 * ((n : R) + 1) * ((2 * n).factorial : R) * (2 * (n : R) + 1) := by rw [ih, hid]
      _ = (2 * (n : R) + 1 + 1) * ((2 * (n : R) + 1) * ((2 * n).factorial : R)) := by ring

private theorem zPoch_inv2_mul_invFac {p r n : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hn : n < p) :
    zPoch ((2 : ZMod (p ^ r))⁻¹) n * ((n.factorial : ZMod (p ^ r))⁻¹) =
      (Nat.centralBinom n : ZMod (p ^ r)) * ((2 : ZMod (p ^ r)) ^ (2 * n))⁻¹ := by
  set R := ZMod (p ^ r)
  have h2 : (2 : R) * (2 : R)⁻¹ = 1 := two_mul_inv_zmod_pow hp hp2
  have hf := fac_mul_inv_zmod_pow (r := r) hp hn
  have h2n := two_pow_mul_inv_zmod_pow (r := r) (k := 2 * n) hp hp2
  have h4 := four_pow_mul_fac_mul_zPoch_half h2 n
  have hcb : ((2 * n).factorial : R) =
      (Nat.centralBinom n : R) * (n.factorial : R) * (n.factorial : R) := by
    have h := congrArg (Nat.cast : ℕ → R) (centralBinom_mul_fac_sq n).symm
    push_cast at h
    exact h
  have h4eq : (4 : R) ^ n = (2 : R) ^ (2 * n) := by
    rw [show (4 : R) = (2 : R) ^ 2 by norm_num, ← pow_mul]
  rw [hcb, h4eq] at h4
  calc
    zPoch ((2 : R)⁻¹) n * (n.factorial : R)⁻¹
        = (zPoch ((2 : R)⁻¹) n * (n.factorial : R)⁻¹) *
            ((2 : R) ^ (2 * n) * ((2 : R) ^ (2 * n))⁻¹) *
            ((n.factorial : R) * (n.factorial : R)⁻¹) := by
          rw [h2n, hf, mul_one, mul_one]
    _ = ((2 : R) ^ (2 * n) * (n.factorial : R) * zPoch ((2 : R)⁻¹) n) *
          (((n.factorial : R)⁻¹) ^ 2 * ((2 : R) ^ (2 * n))⁻¹) := by ring
    _ = ((Nat.centralBinom n : R) * (n.factorial : R) * (n.factorial : R)) *
          (((n.factorial : R)⁻¹) ^ 2 * ((2 : R) ^ (2 * n))⁻¹) := by rw [h4]
    _ = (Nat.centralBinom n : R) * ((2 : R) ^ (2 * n))⁻¹ *
          ((n.factorial : R) * (n.factorial : R)⁻¹) ^ 2 := by ring
    _ = (Nat.centralBinom n : R) * ((2 : R) ^ (2 * n))⁻¹ := by rw [hf, one_pow, mul_one]

private theorem dvd_zPoch_of_mem {R : Type*} [CommRing R] (a : R) (n j : ℕ) (hj : j < n) :
    (a + (j : R)) ∣ zPoch a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [zPoch_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact dvd_mul_of_dvd_left (ih hj') _
    · exact dvd_mul_left _ _

private theorem p_dvd_zPoch_half_add_k {p r k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (p - 1) / 2) :
    (p : ZMod (p ^ r)) ∣ zPoch ((2 : ZMod (p ^ r))⁻¹ + (k : ZMod (p ^ r))) ((p - 1) / 2) := by
  set R := ZMod (p ^ r)
  have h2 := two_mul_inv_zmod_pow (r := r) hp hp2
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hhalf_p : (2 * ((p - 1) / 2) + 1) = p := by omega
  set j : ℕ := (p - 1) / 2 - k
  have hj : j < (p - 1) / 2 := by omega
  have hk_add_j : k + j = (p - 1) / 2 := by omega
  have hfac_eq : ((2 : R)⁻¹ + (k : R)) + (j : R) = (2 : R)⁻¹ * (p : R) := by
    have hkj : (k : R) + (j : R) = (((p - 1) / 2 : ℕ) : R) := by
      have h := congrArg (Nat.cast : ℕ → R) hk_add_j
      push_cast at h
      exact h
    have hmul : (2 : R) * (((2 : R)⁻¹ + (k : R)) + (j : R)) = (p : R) := by
      calc
        (2 : R) * (((2 : R)⁻¹ + (k : R)) + (j : R))
            = (2 : R) * (2 : R)⁻¹ + 2 * ((k : R) + (j : R)) := by ring
        _ = 1 + 2 * (((p - 1) / 2 : ℕ) : R) := by rw [h2, hkj]
        _ = ((2 * ((p - 1) / 2) + 1 : ℕ) : R) := by push_cast; ring
        _ = (p : R) := by rw [hhalf_p]
    calc
      ((2 : R)⁻¹ + (k : R)) + (j : R)
          = ((2 : R)⁻¹ * (2 : R)) * (((2 : R)⁻¹ + (k : R)) + (j : R)) := by
            rw [mul_comm ((2 : R)⁻¹) 2, h2, one_mul]
      _ = (2 : R)⁻¹ * ((2 : R) * (((2 : R)⁻¹ + (k : R)) + (j : R))) := by ring
      _ = (2 : R)⁻¹ * (p : R) := by rw [hmul]
  have hdvd := dvd_zPoch_of_mem ((2 : R)⁻¹ + (k : R)) ((p - 1) / 2) j hj
  rw [hfac_eq] at hdvd
  exact dvd_trans (dvd_mul_left (p : R) ((2 : R)⁻¹)) hdvd

private theorem p_dvd_zPoch_half_succ {p r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (p : ZMod (p ^ r)) ∣ zPoch ((2 : ZMod (p ^ r))⁻¹) ((p + 1) / 2) := by
  set R := ZMod (p ^ r)
  have h2 := two_mul_inv_zmod_pow (r := r) hp hp2
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hj : (p - 1) / 2 < (p + 1) / 2 := by omega
  have hhalf_p : (2 * ((p - 1) / 2) + 1) = p := by omega
  have hfac_eq : (2 : R)⁻¹ + (((p - 1) / 2 : ℕ) : R) = (2 : R)⁻¹ * (p : R) := by
    have hmul : (2 : R) * ((2 : R)⁻¹ + (((p - 1) / 2 : ℕ) : R)) = (p : R) := by
      calc
        (2 : R) * ((2 : R)⁻¹ + (((p - 1) / 2 : ℕ) : R))
            = (2 : R) * (2 : R)⁻¹ + 2 * (((p - 1) / 2 : ℕ) : R) := by ring
        _ = 1 + 2 * (((p - 1) / 2 : ℕ) : R) := by rw [h2]
        _ = ((2 * ((p - 1) / 2) + 1 : ℕ) : R) := by push_cast; ring
        _ = (p : R) := by rw [hhalf_p]
    calc
      (2 : R)⁻¹ + (((p - 1) / 2 : ℕ) : R)
          = ((2 : R)⁻¹ * (2 : R)) * ((2 : R)⁻¹ + (((p - 1) / 2 : ℕ) : R)) := by
            rw [mul_comm ((2 : R)⁻¹) 2, h2, one_mul]
      _ = (2 : R)⁻¹ * ((2 : R) * ((2 : R)⁻¹ + (((p - 1) / 2 : ℕ) : R))) := by ring
      _ = (2 : R)⁻¹ * (p : R) := by rw [hmul]
  have hdvd := dvd_zPoch_of_mem ((2 : R)⁻¹) ((p + 1) / 2) ((p - 1) / 2) hj
  rw [hfac_eq] at hdvd
  exact dvd_trans (dvd_mul_left (p : R) ((2 : R)⁻¹)) hdvd

/-! ## Section 2: Full Proof of Supercongruence (11) Modulo `p^5` -/

private def F11 {R : Type*} [CommRing R] (inv2 : R) (invFac : ℕ → R) (n k : ℕ) : R :=
  (10 * (n : R) ^ 2 + 12 * (n : R) * (k : R) + 4 * (k : R) ^ 2 + 6 * (n : R) + 4 * (k : R) + 1) *
    zPoch inv2 n * (zPoch (inv2 + (k : R)) n) ^ 4 * (invFac n) ^ 5 * (-4 : R) ^ n

private def G11 {R : Type*} [CommRing R] (inv2 : R) (invFac : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | m + 1, k =>
    ((m : R) + 2 * (k : R)) * zPoch inv2 (m + 1) * (zPoch (inv2 + (k : R)) m) ^ 4 *
      (invFac m) ^ 5 * ((-1 : R) ^ (m + 1) * (2 : R) ^ (2 * m + 3))

@[simp] private theorem G11_succ {R : Type*} [CommRing R] (inv2 : R) (invFac : ℕ → R)
    (m k : ℕ) :
    G11 inv2 invFac (m + 1) k =
      ((m : R) + 2 * (k : R)) * zPoch inv2 (m + 1) * (zPoch (inv2 + (k : R)) m) ^ 4 *
        (invFac m) ^ 5 * ((-1 : R) ^ (m + 1) * (2 : R) ^ (2 * m + 3)) := rfl

private theorem poly11_wz_zero {R : Type*} [CommRing R] {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    (k : R) :
    (4 * (k - 1) ^ 2 + 4 * (k - 1) + 1) - (4 * k ^ 2 + 4 * k + 1) =
      (2 * k) * inv2 * (-8) := by
  calc
    (4 * (k - 1) ^ 2 + 4 * (k - 1) + 1) - (4 * k ^ 2 + 4 * k + 1)
        = -8 * k := by ring
    _ = -8 * k * (2 * inv2) := by rw [h2, mul_one]
    _ = (2 * k) * inv2 * (-8) := by ring

private theorem poly11_wz_succ {R : Type*} [CommRing R] {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    (m k : R) :
    (10 * (m + 1) ^ 2 + 12 * (m + 1) * (k - 1) + 4 * (k - 1) ^ 2 + 6 * (m + 1) + 4 * (k - 1) + 1) *
        (inv2 + k - 1) ^ 4 -
      (10 * (m + 1) ^ 2 + 12 * (m + 1) * k + 4 * k ^ 2 + 6 * (m + 1) + 4 * k + 1) *
        (inv2 + k + m) ^ 4 =
      -8 * (m + 1 + 2 * k) * (inv2 + m + 1) * (inv2 + k + m) ^ 4 -
        2 * (m + 2 * k) * (m + 1) ^ 5 := by
  have ha : inv2 + k - 1 = inv2 * (2 * k - 1) := by linear_combination -k * h2 + h2
  have hb : inv2 + k + m = inv2 * (2 * k + 2 * m + 1) := by linear_combination -(k + m) * h2
  have hc : inv2 + m + 1 = inv2 * (2 * m + 3) := by linear_combination -(m + 1) * h2
  have h16 : (16 : R) * inv2 ^ 4 = 1 := by
    calc
      (16 : R) * inv2 ^ 4 = ((2 : R) * inv2) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [h2]
      _ = 1 := one_pow 4
  rw [ha, hb, hc, mul_pow, mul_pow]
  have hstep1 :
      (10 * (m + 1) ^ 2 + 12 * (m + 1) * (k - 1) + 4 * (k - 1) ^ 2 + 6 * (m + 1) + 4 * (k - 1) + 1) *
          (inv2 ^ 4 * (2 * k - 1) ^ 4) -
        (10 * (m + 1) ^ 2 + 12 * (m + 1) * k + 4 * k ^ 2 + 6 * (m + 1) + 4 * k + 1) *
          (inv2 ^ 4 * (2 * k + 2 * m + 1) ^ 4) =
      inv2 ^ 4 * (-4 * (m + 1 + 2 * k) * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 4 -
        32 * (m + 2 * k) * (m + 1) ^ 5) := by
    calc
      (10 * (m + 1) ^ 2 + 12 * (m + 1) * (k - 1) + 4 * (k - 1) ^ 2 + 6 * (m + 1) + 4 * (k - 1) + 1) *
            (inv2 ^ 4 * (2 * k - 1) ^ 4) -
          (10 * (m + 1) ^ 2 + 12 * (m + 1) * k + 4 * k ^ 2 + 6 * (m + 1) + 4 * k + 1) *
            (inv2 ^ 4 * (2 * k + 2 * m + 1) ^ 4)
          = inv2 ^ 4 *
              ((10 * (m + 1) ^ 2 + 12 * (m + 1) * (k - 1) + 4 * (k - 1) ^ 2 + 6 * (m + 1) +
                  4 * (k - 1) + 1) * (2 * k - 1) ^ 4 -
                (10 * (m + 1) ^ 2 + 12 * (m + 1) * k + 4 * k ^ 2 + 6 * (m + 1) + 4 * k + 1) *
                  (2 * k + 2 * m + 1) ^ 4) := by ring
      _ = inv2 ^ 4 * (-4 * (m + 1 + 2 * k) * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 4 -
            32 * (m + 2 * k) * (m + 1) ^ 5) := by
          congr 1; ring
  have hstep2 :
      -8 * (m + 1 + 2 * k) * (inv2 * (2 * m + 3)) * (inv2 ^ 4 * (2 * k + 2 * m + 1) ^ 4) -
        2 * (m + 2 * k) * (m + 1) ^ 5 =
      inv2 ^ 4 * (-4 * (m + 1 + 2 * k) * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 4 -
        32 * (m + 2 * k) * (m + 1) ^ 5) := by
    calc
      -8 * (m + 1 + 2 * k) * (inv2 * (2 * m + 3)) * (inv2 ^ 4 * (2 * k + 2 * m + 1) ^ 4) -
          2 * (m + 2 * k) * (m + 1) ^ 5
          = -4 * (2 * inv2) * (m + 1 + 2 * k) * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 4 * inv2 ^ 4 -
              (16 * inv2 ^ 4) * 2 * (m + 2 * k) * (m + 1) ^ 5 := by
            rw [h16]; ring
      _ = -4 * 1 * (m + 1 + 2 * k) * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 4 * inv2 ^ 4 -
              32 * inv2 ^ 4 * (m + 2 * k) * (m + 1) ^ 5 := by rw [h2]; ring
      _ = inv2 ^ 4 * (-4 * (m + 1 + 2 * k) * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 4 -
            32 * (m + 2 * k) * (m + 1) ^ 5) := by ring
  exact hstep1.trans hstep2.symm

private theorem invFac_succ_mul {p r : ℕ} (hp : Nat.Prime p) {m : ℕ} (hm : m + 1 < p) :
    ((m + 1).factorial : ZMod (p ^ r))⁻¹ * ((m : ZMod (p ^ r)) + 1) =
      (m.factorial : ZMod (p ^ r))⁻¹ := by
  set R := ZMod (p ^ r)
  have hf_m := fac_mul_inv_zmod_pow (r := r) hp (show m < p by omega)
  have hf_m1 := fac_mul_inv_zmod_pow (r := r) hp hm
  have hfac_cast : ((m + 1).factorial : R) = ((m : R) + 1) * (m.factorial : R) := by
    rw [Nat.factorial_succ]; push_cast; ring
  calc
    ((m + 1).factorial : R)⁻¹ * ((m : R) + 1)
        = (((m + 1).factorial : R)⁻¹ * ((m : R) + 1)) * ((m.factorial : R) * (m.factorial : R)⁻¹) := by
          rw [hf_m, mul_one]
    _ = ((m + 1).factorial : R) * ((m + 1).factorial : R)⁻¹ * (m.factorial : R)⁻¹ := by
          rw [hfac_cast]; ring
    _ = 1 * (m.factorial : R)⁻¹ := by rw [hf_m1]
    _ = (m.factorial : R)⁻¹ := one_mul _

private theorem wz11_eq {p r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (n k : ℕ) (hn : n < p) (hk : 1 ≤ k) :
    let R := ZMod (p ^ r)
    let inv2 : R := (2 : R)⁻¹
    let invFac : ℕ → R := fun m => (m.factorial : R)⁻¹
    F11 inv2 invFac n (k - 1) - F11 inv2 invFac n k =
      G11 inv2 invFac (n + 1) k - G11 inv2 invFac n k := by
  intro R inv2 invFac
  have h2 : (2 : R) * inv2 = 1 := two_mul_inv_zmod_pow hp hp2
  cases n with
  | zero =>
    unfold F11 G11
    dsimp only [invFac]
    have h1inv : ((1 : R)⁻¹) = 1 := by dsimp only [R]; simp
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, zPoch_succ, zPoch_zero,
      pow_zero, one_mul, mul_one, Nat.factorial_zero, Nat.cast_one, h1inv, one_pow]
    have hkm : ((k - 1 : ℕ) : R) = (k : R) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    have hm8 : (-1 : R) ^ 1 * (2 : R) ^ 3 = -8 := by norm_num
    rw [hkm, hm8]
    have hpoly := poly11_wz_zero h2 (k : R)
    linear_combination hpoly
  | succ m =>
    have hm_succ : m + 1 < p := hn
    have hinvFac_succ : invFac (m + 1) * ((m : R) + 1) = invFac m :=
      invFac_succ_mul hp hm_succ
    have hm1_mul : ((m : R) + 1) * ((m : R) + 1)⁻¹ = 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using nat_mul_inv_zmod_pow (r := r) hp hm_succ (Nat.succ_pos m)
    have hinvFac_split : invFac (m + 1) = invFac m * ((m : R) + 1)⁻¹ := by
      calc
        invFac (m + 1) = invFac (m + 1) * (((m : R) + 1) * ((m : R) + 1)⁻¹) := by
          rw [hm1_mul, mul_one]
        _ = (invFac (m + 1) * ((m : R) + 1)) * ((m : R) + 1)⁻¹ := by ring
        _ = invFac m * ((m : R) + 1)⁻¹ := by rw [hinvFac_succ]
    have hkm : ((k - 1 : ℕ) : R) = (k : R) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    have hPoch_km : zPoch (inv2 + ((k - 1 : ℕ) : R)) (m + 1) =
        (inv2 + (k : R) - 1) * zPoch (inv2 + (k : R)) m := by
      rw [hkm, show inv2 + ((k : R) - 1) = (inv2 + (k : R)) - 1 by ring, zPoch_sub_one_succ]
    have hPoch_k : zPoch (inv2 + (k : R)) (m + 1) =
        zPoch (inv2 + (k : R)) m * (inv2 + (k : R) + (m : R)) := zPoch_succ _ _
    have hA_succ : zPoch inv2 (m + 2) = zPoch inv2 (m + 1) * (inv2 + (m : R) + 1) := by
      rw [zPoch_succ]
      push_cast
      ring
    set A := zPoch inv2 (m + 1)
    set B := zPoch (inv2 + (k : R)) m
    set C := invFac m
    set base : R := A * B ^ 4 * C ^ 5 * (-4 : R) ^ (m + 1) * (((m : R) + 1)⁻¹) ^ 5
    have hpow2 : (-1 : R) ^ (m + 1) * (2 : R) ^ (2 * m + 3) = 2 * (-4 : R) ^ (m + 1) := by
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_succ (2 : R), pow_mul (2 : R),
        show (2 : R) ^ 2 = 4 by norm_num]
      rw [show (-4 : R) = (-1 : R) * 4 by ring, mul_pow]
      ring
    have hpow2' : (-1 : R) ^ (m + 2) * (2 : R) ^ (2 * (m + 1) + 3) = -8 * (-4 : R) ^ (m + 1) := by
      rw [show (-1 : R) ^ (m + 2) * (2 : R) ^ (2 * (m + 1) + 3) =
          ((-1 : R) * (2 : R) ^ 2) * ((-1 : R) ^ (m + 1) * (2 : R) ^ (2 * m + 3)) by
            rw [pow_succ (-1 : R), show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by omega, pow_add]; ring]
      rw [hpow2]
      ring
    have hF1 : F11 inv2 invFac (m + 1) (k - 1) =
        base * ((10 * ((m : R) + 1) ^ 2 + 12 * ((m : R) + 1) * ((k : R) - 1) +
          4 * ((k : R) - 1) ^ 2 + 6 * ((m : R) + 1) + 4 * ((k : R) - 1) + 1) *
          (inv2 + (k : R) - 1) ^ 4) := by
      unfold F11
      rw [hPoch_km, hkm, hinvFac_split]
      push_cast
      dsimp [base, A, B, C]
      ring
    have hF2 : F11 inv2 invFac (m + 1) k =
        base * ((10 * ((m : R) + 1) ^ 2 + 12 * ((m : R) + 1) * (k : R) +
          4 * (k : R) ^ 2 + 6 * ((m : R) + 1) + 4 * (k : R) + 1) *
          (inv2 + (k : R) + (m : R)) ^ 4) := by
      unfold F11
      rw [hPoch_k, hinvFac_split]
      push_cast
      dsimp [base, A, B, C]
      ring
    have hG2 : G11 inv2 invFac (m + 2) k =
        base * (-8 * ((m : R) + 1 + 2 * (k : R)) * (inv2 + (m : R) + 1) *
          (inv2 + (k : R) + (m : R)) ^ 4) := by
      rw [G11_succ, hA_succ, hPoch_k, hinvFac_split, hpow2']
      push_cast
      dsimp [base, A, B, C]
      ring
    have hG1 : G11 inv2 invFac (m + 1) k =
        base * (2 * ((m : R) + 2 * (k : R)) * ((m : R) + 1) ^ 5) := by
      rw [G11_succ, hpow2]
      have hid1 : (((m : R) + 1)⁻¹) ^ 5 * ((m : R) + 1) ^ 5 = 1 := by
        rw [← mul_pow, mul_comm, hm1_mul, one_pow]
      calc
        ((m : R) + 2 * (k : R)) * A * B ^ 4 * C ^ 5 * (2 * (-4 : R) ^ (m + 1))
            = ((m : R) + 2 * (k : R)) * A * B ^ 4 * C ^ 5 * (2 * (-4 : R) ^ (m + 1)) *
                ((((m : R) + 1)⁻¹) ^ 5 * ((m : R) + 1) ^ 5) := by rw [hid1, mul_one]
        _ = base * (2 * ((m : R) + 2 * (k : R)) * ((m : R) + 1) ^ 5) := by
              dsimp [base]; ring
    rw [hF1, hF2, hG2, hG1]
    have hpoly := poly11_wz_succ h2 (m : R) (k : R)
    linear_combination base * hpoly

private theorem F11_half_sum_eq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    let R := ZMod (p ^ 5)
    let inv2 : R := (2 : R)⁻¹
    let invFac : ℕ → R := fun m => (m.factorial : R)⁻¹
    ∑ n ∈ Finset.range ((p + 1) / 2), F11 inv2 invFac n ((p - 1) / 2) = (p : R) ^ 2 := by
  intro R inv2 invFac
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : R) * inv2 = 1 := two_mul_inv_zmod_pow hp hp2
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp5 : (p : R) ^ 5 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hpos : 0 < (p + 1) / 2 := by omega
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos]
  have h0 : F11 inv2 invFac 0 ((p - 1) / 2) = (p : R) ^ 2 := by
    unfold F11
    dsimp only [invFac]
    have h1inv : ((1 : R)⁻¹) = 1 := by dsimp only [R]; simp
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      add_zero, zPoch_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, h1inv,
      one_pow]
    have h4 : 4 * (((p - 1) / 2 : ℕ) : R) ^ 2 + 4 * (((p - 1) / 2 : ℕ) : R) + 1 =
        (2 * (((p - 1) / 2 : ℕ) : R) + 1) ^ 2 := by ring
    have hp_eq : 2 * (((p - 1) / 2 : ℕ) : R) + 1 = (p : R) := by
      have h := congrArg (Nat.cast : ℕ → R) (show 2 * ((p - 1) / 2) + 1 = p by omega)
      push_cast at h
      exact h
    rw [h4, hp_eq]
  have hrest_eq : ∀ n ∈ Finset.Ico 1 ((p + 1) / 2),
      F11 inv2 invFac n ((p - 1) / 2) =
        inv2 ^ 3 * (p : R) ^ 4 *
          ((5 : R) * ((-1 : R) ^ n * (Nat.centralBinom n : R) * ((n : R) ^ 2)⁻¹)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnp : n < p := by have := (Finset.mem_Ico.mp hn).2; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hbase : inv2 + (((p - 1) / 2 : ℕ) : R) = inv2 * (p : R) := by
      have hmul : (2 : R) * (inv2 + (((p - 1) / 2 : ℕ) : R)) = (p : R) := by
        calc
          (2 : R) * (inv2 + (((p - 1) / 2 : ℕ) : R)) = (2 : R) * inv2 + 2 * (((p - 1) / 2 : ℕ) : R) := by ring
          _ = 1 + 2 * (((p - 1) / 2 : ℕ) : R) := by rw [h2]
          _ = ((2 * ((p - 1) / 2) + 1 : ℕ) : R) := by push_cast; ring
          _ = (p : R) := by rw [show 2 * ((p - 1) / 2) + 1 = p by omega]
      calc
        inv2 + (((p - 1) / 2 : ℕ) : R) = (inv2 * 2) * (inv2 + (((p - 1) / 2 : ℕ) : R)) := by
          rw [mul_comm inv2 2, h2, one_mul]
        _ = inv2 * (2 * (inv2 + (((p - 1) / 2 : ℕ) : R))) := by ring
        _ = inv2 * (p : R) := by rw [hmul]
    have hPoch_shift : zPoch (inv2 + (((p - 1) / 2 : ℕ) : R)) (m + 1) =
        (inv2 * (p : R)) * zPoch (inv2 * (p : R) + 1) m := by
      rw [hbase]
      have h := zPoch_add_one (inv2 * (p : R)) m
      rw [zPoch_succ, ← h]
    have hmod_p : ∃ q : R, zPoch (inv2 * (p : R) + 1) m = (m.factorial : R) + (p : R) * q := by
      rcases p_dvd_zPoch_add_one_sub_fac (inv2 * (p : R)) m with ⟨t, ht⟩
      refine ⟨inv2 * t, ?_⟩
      linear_combination ht
    rcases hmod_p with ⟨q, hq⟩
    have hpow4 : (zPoch (inv2 + (((p - 1) / 2 : ℕ) : R)) (m + 1)) ^ 4 =
        inv2 ^ 4 * (p : R) ^ 4 * (m.factorial : R) ^ 4 := by
      rw [hPoch_shift, hq, mul_pow, mul_pow]
      calc
        inv2 ^ 4 * (p : R) ^ 4 * ((m.factorial : R) + (p : R) * q) ^ 4
            = inv2 ^ 4 * (p : R) ^ 4 * (m.factorial : R) ^ 4 +
                (p : R) ^ 5 * (inv2 ^ 4 * (4 * (m.factorial : R) ^ 3 * q +
                  6 * (m.factorial : R) ^ 2 * q ^ 2 * (p : R) +
                  4 * (m.factorial : R) * q ^ 3 * (p : R) ^ 2 +
                  q ^ 4 * (p : R) ^ 3)) := by ring
        _ = inv2 ^ 4 * (p : R) ^ 4 * (m.factorial : R) ^ 4 := by rw [hp5]; ring
    have hkill_p : (10 * ((m + 1 : ℕ) : R) ^ 2 + 12 * ((m + 1 : ℕ) : R) * (((p - 1) / 2 : ℕ) : R) +
          4 * (((p - 1) / 2 : ℕ) : R) ^ 2 + 6 * ((m + 1 : ℕ) : R) +
          4 * (((p - 1) / 2 : ℕ) : R) + 1) * (p : R) ^ 4 =
        10 * ((m + 1 : ℕ) : R) ^ 2 * (p : R) ^ 4 := by
      have hp_lin : 2 * (((p - 1) / 2 : ℕ) : R) + 1 = (p : R) := by
        have h := congrArg (Nat.cast : ℕ → R) (show 2 * ((p - 1) / 2) + 1 = p by omega)
        push_cast at h
        exact h
      calc
        (10 * ((m + 1 : ℕ) : R) ^ 2 + 12 * ((m + 1 : ℕ) : R) * (((p - 1) / 2 : ℕ) : R) +
              4 * (((p - 1) / 2 : ℕ) : R) ^ 2 + 6 * ((m + 1 : ℕ) : R) +
              4 * (((p - 1) / 2 : ℕ) : R) + 1) * (p : R) ^ 4
            = 10 * ((m + 1 : ℕ) : R) ^ 2 * (p : R) ^ 4 +
                (6 * ((m + 1 : ℕ) : R) * (2 * (((p - 1) / 2 : ℕ) : R) + 1) +
                  (2 * (((p - 1) / 2 : ℕ) : R) + 1) ^ 2) * (p : R) ^ 4 := by ring
        _ = 10 * ((m + 1 : ℕ) : R) ^ 2 * (p : R) ^ 4 +
              (6 * ((m + 1 : ℕ) : R) + (p : R)) * (p : R) ^ 5 := by rw [hp_lin]; ring
        _ = 10 * ((m + 1 : ℕ) : R) ^ 2 * (p : R) ^ 4 := by rw [hp5]; ring
    have hm1_mul : ((m + 1 : ℕ) : R) * ((m + 1 : ℕ) : R)⁻¹ = 1 :=
      nat_mul_inv_zmod_pow hp hnp hn1
    have hfac_m1 := fac_mul_inv_zmod_pow (r := 5) hp hnp
    have hcb := zPoch_inv2_mul_invFac (r := 5) hp hp2 hnp
    have h2n := two_pow_mul_inv_zmod_pow (r := 5) (k := 2 * (m + 1)) hp hp2
    have h4eq : (-4 : R) ^ (m + 1) = (-1 : R) ^ (m + 1) * (2 : R) ^ (2 * (m + 1)) := by
      rw [show (-4 : R) = (-1 : R) * 4 by ring, mul_pow, show (4 : R) = (2 : R) ^ 2 by norm_num, ← pow_mul]
    have hfac_cancel : (m.factorial : R) ^ 4 * (invFac (m + 1)) ^ 4 = (((m + 1 : ℕ) : R)⁻¹) ^ 4 := by
      dsimp [invFac]
      have hfac_rel : ((m + 1 : ℕ) : R) * (m.factorial : R) * ((m + 1).factorial : R)⁻¹ = 1 := by
        have hcast : ((m + 1 : ℕ) : R) * (m.factorial : R) = ((m + 1).factorial : R) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hcast]
        exact hfac_m1
      calc
        (m.factorial : R) ^ 4 * (((m + 1).factorial : R)⁻¹) ^ 4
            = ((m.factorial : R) * ((m + 1).factorial : R)⁻¹) ^ 4 *
                (((m + 1 : ℕ) : R) * ((m + 1 : ℕ) : R)⁻¹) ^ 4 := by
              rw [hm1_mul, one_pow, mul_one]; ring
        _ = (((m + 1 : ℕ) : R) * (m.factorial : R) * ((m + 1).factorial : R)⁻¹) ^ 4 *
              (((m + 1 : ℕ) : R)⁻¹) ^ 4 := by ring
        _ = (((m + 1 : ℕ) : R)⁻¹) ^ 4 := by rw [hfac_rel, one_pow, one_mul]
    have hinv_sq : (((m + 1 : ℕ) : R)⁻¹) ^ 2 = (((m + 1 : ℕ) : R) ^ 2)⁻¹ := by
      have hcop : Nat.Coprime ((m + 1) ^ 2) (p ^ 5) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn1 hnp)).symm.pow_left 2).pow_right 5
      have hu : IsUnit (((m + 1 : ℕ) : R) ^ 2) := by
        simpa [Nat.cast_pow] using (ZMod.isUnit_iff_coprime ((m + 1) ^ 2) (p ^ 5)).mpr hcop
      have hsq_inv := ZMod.inv_mul_of_unit (((m + 1 : ℕ) : R) ^ 2) hu
      have hsq_inv' : (((m + 1 : ℕ) : R) ^ 2) * (((m + 1 : ℕ) : R)⁻¹) ^ 2 = 1 := by
        calc
          (((m + 1 : ℕ) : R) ^ 2) * (((m + 1 : ℕ) : R)⁻¹) ^ 2
              = (((m + 1 : ℕ) : R) * ((m + 1 : ℕ) : R)⁻¹) ^ 2 := by ring
          _ = 1 := by rw [hm1_mul, one_pow]
      calc
        (((m + 1 : ℕ) : R)⁻¹) ^ 2
            = ((((m + 1 : ℕ) : R) ^ 2)⁻¹ * (((m + 1 : ℕ) : R) ^ 2)) * (((m + 1 : ℕ) : R)⁻¹) ^ 2 := by
              rw [hsq_inv, one_mul]
        _ = (((m + 1 : ℕ) : R) ^ 2)⁻¹ * ((((m + 1 : ℕ) : R) ^ 2) * (((m + 1 : ℕ) : R)⁻¹) ^ 2) := by ring
        _ = (((m + 1 : ℕ) : R) ^ 2)⁻¹ := by rw [hsq_inv', mul_one]
    have hten : (10 : R) * inv2 ^ 4 = 5 * inv2 ^ 3 := by
      calc
        (10 : R) * inv2 ^ 4 = 5 * inv2 ^ 3 * (2 * inv2) := by ring
        _ = 5 * inv2 ^ 3 := by rw [h2, mul_one]
    unfold F11
    rw [hpow4]
    calc
      (10 * ((m + 1 : ℕ) : R) ^ 2 + 12 * ((m + 1 : ℕ) : R) * (((p - 1) / 2 : ℕ) : R) +
            4 * (((p - 1) / 2 : ℕ) : R) ^ 2 + 6 * ((m + 1 : ℕ) : R) +
            4 * (((p - 1) / 2 : ℕ) : R) + 1) * zPoch inv2 (m + 1) *
          (inv2 ^ 4 * (p : R) ^ 4 * (m.factorial : R) ^ 4) * (invFac (m + 1)) ^ 5 * (-4 : R) ^ (m + 1)
          = ((10 * ((m + 1 : ℕ) : R) ^ 2 + 12 * ((m + 1 : ℕ) : R) * (((p - 1) / 2 : ℕ) : R) +
                4 * (((p - 1) / 2 : ℕ) : R) ^ 2 + 6 * ((m + 1 : ℕ) : R) +
                4 * (((p - 1) / 2 : ℕ) : R) + 1) * (p : R) ^ 4) *
              inv2 ^ 4 * ((m.factorial : R) ^ 4 * (invFac (m + 1)) ^ 4) *
              (zPoch inv2 (m + 1) * invFac (m + 1)) * (-4 : R) ^ (m + 1) := by ring
      _ = (10 * ((m + 1 : ℕ) : R) ^ 2 * (p : R) ^ 4) * inv2 ^ 4 * (((m + 1 : ℕ) : R)⁻¹) ^ 4 *
            ((Nat.centralBinom (m + 1) : R) * ((2 : R) ^ (2 * (m + 1)))⁻¹) *
            ((-1 : R) ^ (m + 1) * (2 : R) ^ (2 * (m + 1))) := by
          rw [hkill_p, hfac_cancel, hcb, h4eq]
      _ = ((10 : R) * inv2 ^ 4) * (p : R) ^ 4 * (-1 : R) ^ (m + 1) * (Nat.centralBinom (m + 1) : R) *
            ((((m + 1 : ℕ) : R) * ((m + 1 : ℕ) : R)⁻¹) ^ 2) * ((((m + 1 : ℕ) : R)⁻¹) ^ 2) *
            ((2 : R) ^ (2 * (m + 1)) * ((2 : R) ^ (2 * (m + 1)))⁻¹) := by ring
      _ = inv2 ^ 3 * (p : R) ^ 4 *
            ((5 : R) * ((-1 : R) ^ (m + 1) * (Nat.centralBinom (m + 1) : R) *
              (((m + 1 : ℕ) : R) ^ 2)⁻¹)) := by
          rw [hten, hm1_mul, one_pow, mul_one, h2n, mul_one, hinv_sq]; ring
  rw [h0, Finset.sum_congr rfl hrest_eq, ← Finset.mul_sum, ← Finset.mul_sum]
  rcases GuilleraSupercong.FiniteDilog.p_dvd_five_mul_sum_alt_centralBinom_div_sq
      hp hp3 (by decide : (5 : ℕ) ≠ 0) with ⟨q, hq⟩
  rw [hq]
  calc
    (p : R) ^ 2 + inv2 ^ 3 * (p : R) ^ 4 * ((p : R) * q)
        = (p : R) ^ 2 + (p : R) ^ 5 * (inv2 ^ 3 * q) := by ring
    _ = (p : R) ^ 2 := by rw [hp5]; ring

/--
**Guillera–Zudilin (2012, Eq. (11)) Supercongruence Modulo `p^5` (Unconditional)**:
For every prime `p > 3`,
`∑ n ∈ Finset.range ((p + 1) / 2), (-1)^n * C(2n, n)^5 * (10n^2 + 6n + 1) / 2^(8n) ≡ p^2 [MOD p^5]`.
-/
theorem guillera_zudilin_supercongruence_11 (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((-1 : ZMod (p ^ 5)) ^ n * (Nat.centralBinom n : ZMod (p ^ 5)) ^ 5 *
        (10 * (n : ZMod (p ^ 5)) ^ 2 + 6 * (n : ZMod (p ^ 5)) + 1) *
        ((2 : ZMod (p ^ 5)) ^ (8 * n))⁻¹) = (p : ZMod (p ^ 5)) ^ 2 := by
  set R := ZMod (p ^ 5)
  set inv2 : R := (2 : R)⁻¹
  set invFac : ℕ → R := fun m => (m.factorial : R)⁻¹
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2 := two_mul_inv_zmod_pow (r := 5) hp hp2
  have hF0_eq : ∀ n ∈ Finset.range ((p + 1) / 2),
      (-1 : R) ^ n * (Nat.centralBinom n : R) ^ 5 *
        (10 * (n : R) ^ 2 + 6 * (n : R) + 1) * ((2 : R) ^ (8 * n))⁻¹ =
      F11 inv2 invFac n 0 := by
    intro n hn
    have hnp : n < p := by
      have := Finset.mem_range.mp hn
      omega
    have hcb := zPoch_inv2_mul_invFac (r := 5) hp hp2 hnp
    have h2n := two_pow_mul_inv_zmod_pow (r := 5) (k := 2 * n) hp hp2
    have h4pow : ((-4 : R) ^ n) = (-1 : R) ^ n * (2 : R) ^ (2 * n) := by
      rw [show (-4 : R) = (-1 : R) * 4 by ring, mul_pow, show (4 : R) = (2 : R) ^ 2 by norm_num,
        ← pow_mul]
    have h8pow : ((2 : R) ^ (8 * n))⁻¹ = (((2 : R) ^ (2 * n))⁻¹) ^ 4 := by
      have hunit : (2 : R) ^ (8 * n) * (((2 : R) ^ (2 * n))⁻¹) ^ 4 = 1 := by
        calc
          (2 : R) ^ (8 * n) * (((2 : R) ^ (2 * n))⁻¹) ^ 4
              = ((2 : R) ^ (2 * n) * ((2 : R) ^ (2 * n))⁻¹) ^ 4 := by
                rw [mul_pow, ← pow_mul]; ring_nf
          _ = 1 ^ 4 := by rw [h2n]
          _ = 1 := one_pow 4
      have hmul : (2 : R) ^ (8 * n) * ((2 : R) ^ (8 * n))⁻¹ = 1 :=
        two_pow_mul_inv_zmod_pow (r := 5) (k := 8 * n) hp hp2
      calc
        ((2 : R) ^ (8 * n))⁻¹ = ((2 : R) ^ (8 * n))⁻¹ * 1 := (mul_one _).symm
        _ = ((2 : R) ^ (8 * n))⁻¹ * ((2 : R) ^ (8 * n) * (((2 : R) ^ (2 * n))⁻¹) ^ 4) := by
          rw [hunit]
        _ = (((2 : R) ^ (8 * n))⁻¹ * (2 : R) ^ (8 * n)) * (((2 : R) ^ (2 * n))⁻¹) ^ 4 := by ring
        _ = 1 * (((2 : R) ^ (2 * n))⁻¹) ^ 4 := by rw [mul_comm _ ((2 : R) ^ (8 * n)), hmul]
        _ = (((2 : R) ^ (2 * n))⁻¹) ^ 4 := one_mul _
    have hpow_cb : zPoch inv2 n * zPoch inv2 n ^ 4 * invFac n ^ 5 * (-4 : R) ^ n =
        (Nat.centralBinom n : R) ^ 5 * (((2 : R) ^ (2 * n))⁻¹) ^ 5 * (-1 : R) ^ n * (2 : R) ^ (2 * n) := by
      calc
        zPoch inv2 n * zPoch inv2 n ^ 4 * invFac n ^ 5 * (-4 : R) ^ n
            = (zPoch inv2 n * invFac n) ^ 5 * (-4 : R) ^ n := by ring
        _ = ((Nat.centralBinom n : R) * ((2 : R) ^ (2 * n))⁻¹) ^ 5 * ((-1 : R) ^ n * (2 : R) ^ (2 * n)) := by
              rw [hcb, h4pow]
        _ = (Nat.centralBinom n : R) ^ 5 * (((2 : R) ^ (2 * n))⁻¹) ^ 5 * (-1 : R) ^ n * (2 : R) ^ (2 * n) := by
              rw [mul_pow]; ring
    have hF_rw : F11 inv2 invFac n 0 =
        (10 * (n : R) ^ 2 + 6 * (n : R) + 1) *
          (zPoch inv2 n * zPoch inv2 n ^ 4 * invFac n ^ 5 * (-4 : R) ^ n) := by
      unfold F11
      simp only [Nat.cast_zero, mul_zero, add_zero]
      ring
    rw [hF_rw, hpow_cb, h8pow]
    have hcancel : (((2 : R) ^ (2 * n))⁻¹) ^ 5 * (2 : R) ^ (2 * n) =
        (((2 : R) ^ (2 * n))⁻¹) ^ 4 := by
      rw [show (((2 : R) ^ (2 * n))⁻¹) ^ 5 = (((2 : R) ^ (2 * n))⁻¹) ^ 4 * ((2 : R) ^ (2 * n))⁻¹ by ring,
        mul_assoc, mul_comm (((2 : R) ^ (2 * n))⁻¹) ((2 : R) ^ (2 * n)), h2n, mul_one]
    calc
      (-1 : R) ^ n * (Nat.centralBinom n : R) ^ 5 * (10 * (n : R) ^ 2 + 6 * (n : R) + 1) *
          (((2 : R) ^ (2 * n))⁻¹) ^ 4
          = (10 * (n : R) ^ 2 + 6 * (n : R) + 1) * (Nat.centralBinom n : R) ^ 5 *
              ((((2 : R) ^ (2 * n))⁻¹) ^ 5 * (2 : R) ^ (2 * n)) * (-1 : R) ^ n := by
            rw [hcancel]; ring
      _ = (10 * (n : R) ^ 2 + 6 * (n : R) + 1) *
            ((Nat.centralBinom n : R) ^ 5 * (((2 : R) ^ (2 * n))⁻¹) ^ 5 * (-1 : R) ^ n *
              (2 : R) ^ (2 * n)) := by ring
  have hstep_k : ∀ k : ℕ, 1 ≤ k → k ≤ (p - 1) / 2 →
      ∑ n ∈ Finset.range ((p + 1) / 2), F11 inv2 invFac n (k - 1) =
        ∑ n ∈ Finset.range ((p + 1) / 2), F11 inv2 invFac n k := by
    intro k hk1 hk2
    have hsum_eq : ∑ n ∈ Finset.range ((p + 1) / 2), (F11 inv2 invFac n (k - 1) - F11 inv2 invFac n k) =
        G11 inv2 invFac ((p + 1) / 2) k := by
      have hwz : ∑ n ∈ Finset.range ((p + 1) / 2), (F11 inv2 invFac n (k - 1) - F11 inv2 invFac n k) =
          ∑ n ∈ Finset.range ((p + 1) / 2), (G11 inv2 invFac (n + 1) k - G11 inv2 invFac n k) :=
        Finset.sum_congr rfl fun n hn => by
          have hnp : n < p := by have := Finset.mem_range.mp hn; omega
          exact wz11_eq hp hp2 n k hnp hk1
      rw [hwz, Finset.sum_range_sub (fun n => G11 inv2 invFac n k) ((p + 1) / 2)]
      simp [G11]
    have hG_vanish : G11 inv2 invFac ((p + 1) / 2) k = 0 := by
      have hm_eq : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
      rcases p_dvd_zPoch_half_succ (r := 5) hp hp2 with ⟨q1, hq1⟩
      rcases p_dvd_zPoch_half_add_k (r := 5) hp hp2 hk1 hk2 with ⟨q2, hq2⟩
      rw [hm_eq, G11_succ, ← hm_eq, hq1, hq2, mul_pow]
      have hp5 : (p : R) ^ 5 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      have hfactor : ∀ a b c : R,
          a * ((p : R) * q1) * ((p : R) ^ 4 * q2 ^ 4) * b * c =
            (p : R) ^ 5 * (a * q1 * q2 ^ 4 * b * c) := by
        intro a b c; ring
      rw [hfactor, hp5, zero_mul]
    rw [hG_vanish, Finset.sum_sub_distrib, sub_eq_zero] at hsum_eq
    exact hsum_eq
  have htel_k : ∀ k : ℕ, k ≤ (p - 1) / 2 →
      ∑ n ∈ Finset.range ((p + 1) / 2), F11 inv2 invFac n 0 =
        ∑ n ∈ Finset.range ((p + 1) / 2), F11 inv2 invFac n k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hst := hstep_k (k + 1) hk1 hk
      simp only [Nat.add_sub_cancel] at hst
      rw [ih (by omega), hst]
  rw [Finset.sum_congr rfl hF0_eq, htel_k ((p - 1) / 2) le_rfl]
  exact F11_half_sum_eq hp hp3

/-! ## Section 3: Staver's Identity & Supercongruence (10) Modulo `p^3` -/

private def staverT (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℚ) / ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2)

private def staverH (N n : ℕ) : ℚ :=
  (2 * (n : ℚ) - 3 * (N : ℚ) - 2) / ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2)

private theorem staverH_step {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M + 1) :
    2 * (2 * ((M + 2 : ℕ) : ℚ) + 1) / ((n : ℚ) ^ 2 * (Nat.choose (M + 2) n : ℚ) ^ 2) -
      ((M + 2 : ℕ) : ℚ) / ((n : ℚ) ^ 2 * (Nat.choose (M + 1) n : ℚ) ^ 2) =
    staverH (M + 2) (n + 1) - staverH (M + 2) n := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  have hdiff_pos : (0 : ℚ) < ((M + 2 : ℕ) : ℚ) - (n : ℚ) := by
    have : n < M + 2 := by omega
    have hlt : (n : ℚ) < ((M + 2 : ℕ) : ℚ) := by exact_mod_cast this
    linarith
  have hc1 : (Nat.choose (M + 2) n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ M + 2)).ne'
  have hc2 : (Nat.choose (M + 2) (n + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n + 1 ≤ M + 2)).ne'
  have hc3 : (Nat.choose (M + 1) n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ M + 1)).ne'
  have hrel1 : (Nat.choose (M + 2) (n + 1) : ℚ) * ((n : ℚ) + 1) =
      (Nat.choose (M + 2) n : ℚ) * (((M + 2 : ℕ) : ℚ) - (n : ℚ)) := by
    have hnat : Nat.choose (M + 2) (n + 1) * (n + 1) = Nat.choose (M + 2) n * (M + 2 - n) := by
      have hmul1 : Nat.choose (M + 2) (n + 1) * (n + 1) * n.factorial * (M + 1 - n).factorial =
          (M + 2).factorial := by
        have hf := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ M + 2 by omega)
        have hsub : M + 2 - (n + 1) = M + 1 - n := by omega
        rw [hsub, Nat.factorial_succ n] at hf
        calc
          Nat.choose (M + 2) (n + 1) * (n + 1) * n.factorial * (M + 1 - n).factorial
              = Nat.choose (M + 2) (n + 1) * ((n + 1) * n.factorial) * (M + 1 - n).factorial := by
                ring
          _ = (M + 2).factorial := hf
      have hmul2 : Nat.choose (M + 2) n * (M + 2 - n) * n.factorial * (M + 1 - n).factorial =
          (M + 2).factorial := by
        have hf := Nat.choose_mul_factorial_mul_factorial (show n ≤ M + 2 by omega)
        have hsub : M + 2 - n = (M + 1 - n) + 1 := by omega
        rw [hsub] at hf ⊢
        rw [Nat.factorial_succ (M + 1 - n)] at hf
        calc
          Nat.choose (M + 2) n * ((M + 1 - n) + 1) * n.factorial * (M + 1 - n).factorial
              = Nat.choose (M + 2) n * n.factorial * (((M + 1 - n) + 1) * (M + 1 - n).factorial) := by
                ring
          _ = (M + 2).factorial := hf
      have hfpos : 0 < n.factorial * (M + 1 - n).factorial :=
        Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos _)
      exact Nat.eq_of_mul_eq_mul_right hfpos (by linarith)
    have hcast : ((M + 2 - n : ℕ) : ℚ) = ((M + 2 : ℕ) : ℚ) - (n : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    have h1 := congrArg (fun x : ℕ => (x : ℚ)) hnat
    push_cast at h1
    rw [← hcast]
    exact h1
  have hrel2 : ((M + 2 : ℕ) : ℚ) * (Nat.choose (M + 1) n : ℚ) =
      (Nat.choose (M + 2) n : ℚ) * (((M + 2 : ℕ) : ℚ) - (n : ℚ)) := by
    have hnat : (M + 2) * Nat.choose (M + 1) n = Nat.choose (M + 2) n * (M + 2 - n) := by
      have h1 := Nat.choose_mul_succ_eq (M + 1) n
      -- Wait: `(M + 2 - n) * Nat.choose (M + 2) n = (M + 2) * Nat.choose (M + 1) n` or `succ_mul_choose`
      -- Check: (M+1-n+1)*C(M+2,n) = (M+2)*C(M+1,n)
      have hsub : M + 2 - n = (M + 1 - n) + 1 := by omega
      have hmul1 : Nat.choose (M + 2) n * (M + 2 - n) * n.factorial * (M + 1 - n).factorial =
          (M + 2).factorial := by
        rw [hsub]
        have hf := Nat.choose_mul_factorial_mul_factorial (show n ≤ M + 2 by omega)
        have hm2 : M + 2 - n = (M + 1 - n) + 1 := by omega
        rw [hm2, Nat.factorial_succ] at hf
        calc
          Nat.choose (M + 2) n * ((M + 1 - n) + 1) * n.factorial * (M + 1 - n).factorial
              = Nat.choose (M + 2) n * n.factorial * (((M + 1 - n) + 1) * (M + 1 - n).factorial) := by ring
          _ = (M + 2).factorial := hf
      have hmul2 : (M + 2) * Nat.choose (M + 1) n * n.factorial * (M + 1 - n).factorial =
          (M + 2).factorial := by
        have hf := Nat.choose_mul_factorial_mul_factorial (show n ≤ M + 1 by omega)
        rw [Nat.factorial_succ (M + 1)]
        calc
          (M + 2) * Nat.choose (M + 1) n * n.factorial * (M + 1 - n).factorial
              = (M + 2) * (Nat.choose (M + 1) n * n.factorial * (M + 1 - n).factorial) := by ring
          _ = (M + 2) * (M + 1).factorial := by rw [hf]
          _ = (M + 1 + 1) * (M + 1).factorial := by ring
      have hfpos : 0 < n.factorial * (M + 1 - n).factorial :=
        Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos _)
      exact Nat.eq_of_mul_eq_mul_right hfpos (by linarith)
    have hcast : ((M + 2 - n : ℕ) : ℚ) = ((M + 2 : ℕ) : ℚ) - (n : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    have h1 := congrArg (fun x : ℕ => (x : ℚ)) hnat
    rw [← hcast]
    exact_mod_cast h1
  have hC_step : (Nat.choose (M + 2) (n + 1) : ℚ) =
      (Nat.choose (M + 2) n : ℚ) * (((M + 2 : ℕ) : ℚ) - (n : ℚ)) / ((n : ℚ) + 1) := by
    rw [← hrel1]
    field_simp
  have hC_prev : (Nat.choose (M + 1) n : ℚ) =
      (Nat.choose (M + 2) n : ℚ) * (((M + 2 : ℕ) : ℚ) - (n : ℚ)) / ((M + 2 : ℕ) : ℚ) := by
    rw [← hrel2]
    have hm2 : ((M + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  unfold staverH
  rw [hC_step, hC_prev]
  push_cast
  have hm2 : ((M : ℚ) + 2) ≠ 0 := by positivity
  have hn1' : (n : ℚ) + 1 ≠ 0 := by positivity
  have hdiff' : (M : ℚ) + 2 - (n : ℚ) ≠ 0 := by
    push_cast at hdiff_pos
    exact hdiff_pos.ne'
  field_simp
  ring

private theorem staverT_rec (M : ℕ) :
    2 * (2 * ((M + 2 : ℕ) : ℚ) + 1) * staverT (M + 2) -
      ((M + 2 : ℕ) : ℚ) * staverT (M + 1) = 6 / ((M + 2 : ℕ) : ℚ) := by
  set N := M + 2
  have hN_ge : 2 ≤ N := by omega
  have hsplit : staverT N =
      (∑ n ∈ Finset.Ico 1 (M + 2), (1 : ℚ) / ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2)) +
        (1 : ℚ) / ((N : ℚ) ^ 2 * (Nat.choose N N : ℚ) ^ 2) := by
    unfold staverT
    rw [show N + 1 = (M + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 2)]
  have hsub_sum :
      2 * (2 * (N : ℚ) + 1) *
          (∑ n ∈ Finset.Ico 1 (M + 2), (1 : ℚ) / ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2)) -
        (N : ℚ) * staverT (M + 1) =
      ∑ n ∈ Finset.Ico 1 (M + 2), (staverH N (n + 1) - staverH N n) := by
    unfold staverT
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnM : n ≤ M + 1 := by have := (Finset.mem_Ico.mp hn).2; omega
    have hstep := staverH_step (M := M) hn1 hnM
    calc
      2 * (2 * (N : ℚ) + 1) * (1 / ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2)) -
          (N : ℚ) * (1 / ((n : ℚ) ^ 2 * (Nat.choose (M + 1) n : ℚ) ^ 2))
          = 2 * (2 * (N : ℚ) + 1) / ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2) -
              (N : ℚ) / ((n : ℚ) ^ 2 * (Nat.choose (M + 1) n : ℚ) ^ 2) := by ring
      _ = staverH N (n + 1) - staverH N n := hstep
  have htel : ∑ n ∈ Finset.Ico 1 (M + 2), (staverH N (n + 1) - staverH N n) =
      staverH N (M + 2) - staverH N 1 := by
    have hgen : ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ Finset.Ico 1 k, (staverH N (n + 1) - staverH N n) = staverH N k - staverH N 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk1 : 1 ≤ k
        · rw [Finset.sum_Ico_succ_top hk1, ih hk1]
          ring
        · have heq : k = 0 := by omega
          subst heq
          simp
    exact hgen (M + 2) (by omega)
  have hNN : Nat.choose N N = 1 := Nat.choose_self N
  have hN1 : Nat.choose N 1 = N := Nat.choose_one_right N
  have hN_ne : (N : ℚ) ≠ 0 := by positivity
  have hN_cast : (N : ℚ) = (M : ℚ) + 2 := by
    dsimp [N]
    push_cast
    ring
  rw [hsplit, mul_add, add_sub_right_comm, hsub_sum, htel]
  unfold staverH
  rw [hNN, hN1, hN_cast]
  field_simp
  ring

private theorem staver_identity (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 (N + 1), (Nat.centralBinom n : ℚ) / (n : ℚ) =
      (((N : ℚ) + 1) / 3) * (Nat.choose (2 * N + 1) N : ℚ) * staverT N := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      norm_num [Finset.sum_Ico_succ_top, staverT, Nat.centralBinom]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have ihm := ih hm1
      have hrec : 2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * staverT (m + 1) -
          ((m + 1 : ℕ) : ℚ) * staverT m = 6 / ((m + 1 : ℕ) : ℚ) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
        have hm_eq : m = k + 1 := by omega
        subst hm_eq
        exact staverT_rec k
      have hcb_split :
          ∑ n ∈ Finset.Ico 1 (m + 1 + 1), (Nat.centralBinom n : ℚ) / (n : ℚ) =
            (∑ n ∈ Finset.Ico 1 (m + 1), (Nat.centralBinom n : ℚ) / (n : ℚ)) +
              (Nat.centralBinom (m + 1) : ℚ) / ((m + 1 : ℕ) : ℚ) := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hC_rel1 : (Nat.choose (2 * (m + 1) + 1) (m + 1) : ℚ) * ((m : ℚ) + 2) =
          (2 * (m : ℚ) + 3) * (Nat.centralBinom (m + 1) : ℚ) := by
        have hnat : Nat.choose (2 * m + 3) (m + 1) * (m + 2) =
            (2 * m + 3) * Nat.centralBinom (m + 1) := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * m + 3 by omega)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * m + 2 by omega)
          rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 2 by omega]
          have hsub1 : 2 * m + 3 - (m + 1) = m + 2 := by omega
          have hsub2 : 2 * m + 2 - (m + 1) = m + 1 := by omega
          rw [hsub1, Nat.factorial_succ (m + 1)] at hf1
          rw [hsub2] at hf2
          have hfac_pos : 0 < (m + 1).factorial * (m + 1).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
          calc
            Nat.choose (2 * m + 3) (m + 1) * (m + 2) * ((m + 1).factorial * (m + 1).factorial)
                = Nat.choose (2 * m + 3) (m + 1) * (m + 1).factorial * ((m + 2) * (m + 1).factorial) := by ring
            _ = (2 * m + 3).factorial := hf1
            _ = (2 * m + 3) * (2 * m + 2).factorial := Nat.factorial_succ _
            _ = (2 * m + 3) * (Nat.choose (2 * m + 2) (m + 1) * ((m + 1).factorial * (m + 1).factorial)) := by
                rw [← hf2]; ring
            _ = (2 * m + 3) * Nat.choose (2 * m + 2) (m + 1) * ((m + 1).factorial * (m + 1).factorial) := by ring
        rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
        exact_mod_cast hnat
      have hC_rel2 : 2 * (Nat.choose (2 * m + 1) m : ℚ) =
          (Nat.centralBinom (m + 1) : ℚ) := by
        have hnat : 2 * Nat.choose (2 * m + 1) m = Nat.centralBinom (m + 1) := by
          rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
            Nat.choose_succ_succ (2 * m + 1) m]
          have hsym : Nat.choose (2 * m + 1) m.succ = Nat.choose (2 * m + 1) m := by
            have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            rw [show 2 * m + 1 - m = m.succ by omega] at h
            exact h
          rw [hsym]
          omega
        exact_mod_cast hnat
      rw [hcb_split, ihm]
      have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hm2_ne : ((m : ℚ) + 2) ≠ 0 := by positivity
      have hcb_pos : (Nat.centralBinom (m + 1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.centralBinom_pos (m + 1)).ne'
      have hC1 : (Nat.choose (2 * (m + 1) + 1) (m + 1) : ℚ) =
          (2 * (m : ℚ) + 3) * (Nat.centralBinom (m + 1) : ℚ) / ((m : ℚ) + 2) := by
        rw [← hC_rel1]; field_simp
      have hC2 : (Nat.choose (2 * m + 1) m : ℚ) = (Nat.centralBinom (m + 1) : ℚ) / 2 := by
        rw [← hC_rel2]; ring
      rw [hC1, hC2]
      have hm1_cast : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
      rw [hm1_cast] at hrec ⊢
      have hmid : ((m : ℚ) + 1) * staverT m + 6 / ((m : ℚ) + 1) =
          2 * (2 * ((m : ℚ) + 1) + 1) * staverT (m + 1) := by
        linear_combination -hrec
      calc
        ((m : ℚ) + 1) / 3 * ((Nat.centralBinom (m + 1) : ℚ) / 2) * staverT m +
            (Nat.centralBinom (m + 1) : ℚ) / ((m : ℚ) + 1)
            = ((Nat.centralBinom (m + 1) : ℚ) / 6) *
                (((m : ℚ) + 1) * staverT m + 6 / ((m : ℚ) + 1)) := by
              field_simp; ring
        _ = ((Nat.centralBinom (m + 1) : ℚ) / 6) *
              (2 * (2 * ((m : ℚ) + 1) + 1) * staverT (m + 1)) := by rw [hmid]
        _ = (((m : ℚ) + 1) + 1) / 3 *
              ((2 * (m : ℚ) + 3) * (Nat.centralBinom (m + 1) : ℚ) / ((m : ℚ) + 2)) *
              staverT (m + 1) := by
              field_simp; ring

private theorem p_dvd_sum_centralBinom_div_n {p r : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    (p : ZMod (p ^ r)) ∣
      ∑ n ∈ Finset.Ico 1 ((p + 1) / 2),
        (Nat.centralBinom n : ZMod (p ^ r)) * (n : ZMod (p ^ r))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set N := (p - 1) / 2
  have hN1 : 1 ≤ N := by omega
  have hN_lt : N < p := by omega
  have hN_succ : N + 1 = (p + 1) / 2 := by omega
  have hp_eq : 2 * N + 1 = p := by omega
  set D : ℕ := 3 * ∏ n ∈ Finset.Ico 1 (N + 1), (n ^ 2 * (Nat.choose N n) ^ 2)
  have hD_pos : 0 < D := by
    refine Nat.mul_pos (by norm_num) (Finset.prod_pos fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnN : n ≤ N := by have := (Finset.mem_Ico.mp hn).2; omega
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.choose_pos hnN))
  have hD_cop : Nat.Coprime D p := by
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun n hn => ?_)
    · exact (hp.coprime_iff_not_dvd.mpr fun h =>
        Nat.not_lt_of_ge (Nat.le_of_dvd (by norm_num) h) hp3).symm
    · have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnN : n ≤ N := by have := (Finset.mem_Ico.mp hn).2; omega
      have hnp : Nat.Coprime n p :=
        (hp.coprime_iff_not_dvd.mpr fun h =>
          Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) h) (by omega : n < p)).symm
      have hc_cop : Nat.Coprime (Nat.choose N n) p := by
        refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm
        have hfac_dvd : Nat.choose N n ∣ N.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial hnN
          exact ⟨n.factorial * (N - n).factorial, by linarith⟩
        exact Nat.not_le_of_gt hN_lt (hp.dvd_factorial.mp (dvd_trans hd hfac_dvd))
      exact Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hnp) (Nat.Coprime.pow_left 2 hc_cop)
  set prodDen : ℕ := ∏ n ∈ Finset.Ico 1 (N + 1), (n ^ 2 * (Nat.choose N n) ^ 2)
  have hD_def : D = 3 * prodDen := rfl
  have h_each_dvd_prod : ∀ n ∈ Finset.Ico 1 (N + 1), (n ^ 2 * (Nat.choose N n) ^ 2) ∣ prodDen :=
    fun n hn => Finset.dvd_prod_of_mem _ hn
  have h_lhs_int : ∃ L : ℕ,
      (D : ℚ) * (∑ n ∈ Finset.Ico 1 (N + 1), (Nat.centralBinom n : ℚ) / (n : ℚ)) = (L : ℚ) ∧
      (D : ZMod (p ^ r)) *
          (∑ n ∈ Finset.Ico 1 (N + 1), (Nat.centralBinom n : ZMod (p ^ r)) * (n : ZMod (p ^ r))⁻¹) =
        (L : ZMod (p ^ r)) := by
    choose q hq using h_each_dvd_prod
    let term : ℕ → ℕ := fun n =>
      if h : n ∈ Finset.Ico 1 (N + 1) then
        3 * Nat.centralBinom n * n * (Nat.choose N n) ^ 2 * q n h
      else 0
    refine ⟨∑ n ∈ Finset.Ico 1 (N + 1), term n, ?_, ?_⟩
    · rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hDq : (D : ℚ) = 3 * ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2 * (q n hn : ℚ)) := by
        rw [hD_def]
        have := congrArg (fun x : ℕ => (3 * x : ℚ)) (hq n hn)
        push_cast at this ⊢
        exact this
      dsimp only [term]
      split_ifs
      push_cast
      rw [hDq]
      field_simp
    · rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_lt : n < p := by have := (Finset.mem_Ico.mp hn).2; omega
      have hmul : (n : ZMod (p ^ r)) * (n : ZMod (p ^ r))⁻¹ = 1 :=
        nat_mul_inv_zmod_pow hp hn_lt hn1
      have hDq : (D : ZMod (p ^ r)) =
          3 * ((n : ZMod (p ^ r)) ^ 2 * (Nat.choose N n : ZMod (p ^ r)) ^ 2 *
            (q n hn : ZMod (p ^ r))) := by
        rw [hD_def]
        have := congrArg (fun x : ℕ => (3 * x : ZMod (p ^ r))) (hq n hn)
        push_cast at this ⊢
        exact this
      dsimp only [term]
      split_ifs
      push_cast
      rw [hDq]
      calc
        3 * ((n : ZMod (p ^ r)) ^ 2 * (Nat.choose N n : ZMod (p ^ r)) ^ 2 *
              (q n hn : ZMod (p ^ r))) *
            ((Nat.centralBinom n : ZMod (p ^ r)) * (n : ZMod (p ^ r))⁻¹)
            = 3 * (Nat.centralBinom n : ZMod (p ^ r)) * (n : ZMod (p ^ r)) *
                (Nat.choose N n : ZMod (p ^ r)) ^ 2 * (q n hn : ZMod (p ^ r)) *
                ((n : ZMod (p ^ r)) * (n : ZMod (p ^ r))⁻¹) := by ring
        _ = 3 * (Nat.centralBinom n : ZMod (p ^ r)) * (n : ZMod (p ^ r)) *
              (Nat.choose N n : ZMod (p ^ r)) ^ 2 * (q n hn : ZMod (p ^ r)) := by
            rw [hmul, mul_one]
  have h_rhs_int : ∃ Rnat : ℕ,
      (D : ℚ) * (((N : ℚ) + 1) / 3 * (Nat.choose (2 * N + 1) N : ℚ) * staverT N) = (Rnat : ℚ) ∧
      p ∣ Rnat := by
    choose q hq using h_each_dvd_prod
    let qterm : ℕ → ℕ := fun n => if h : n ∈ Finset.Ico 1 (N + 1) then q n h else 0
    let tsum := ∑ n ∈ Finset.Ico 1 (N + 1), qterm n
    refine ⟨(N + 1) * Nat.choose (2 * N + 1) N * tsum, ?_, ?_⟩
    · have hprod_staver : (prodDen : ℚ) * staverT N = (tsum : ℚ) := by
        unfold staverT
        rw [Finset.mul_sum]
        dsimp [tsum]
        push_cast
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hnN : n ≤ N := by have := (Finset.mem_Ico.mp hn).2; omega
        have hden : ((n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2) ≠ 0 := by
          have hnp : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
          have hcp : (0 : ℚ) < (Nat.choose N n : ℚ) := by exact_mod_cast Nat.choose_pos hnN
          positivity
        have hpq : (prodDen : ℚ) = (n : ℚ) ^ 2 * (Nat.choose N n : ℚ) ^ 2 * (q n hn : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) (hq n hn)
          push_cast at this
          exact this
        dsimp only [qterm]
        split_ifs
        have hc_ne : (Nat.choose N n : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnN).ne'
        rw [hpq]
        field_simp
      calc
        (D : ℚ) * (((N : ℚ) + 1) / 3 * (Nat.choose (2 * N + 1) N : ℚ) * staverT N)
            = ((N : ℚ) + 1) * (Nat.choose (2 * N + 1) N : ℚ) * ((prodDen : ℚ) * staverT N) := by
              have hD_eq : (D : ℚ) = 3 * (prodDen : ℚ) := by
                rw [hD_def]; push_cast; rfl
              rw [hD_eq]; ring
        _ = (((N + 1) * Nat.choose (2 * N + 1) N * tsum : ℕ) : ℚ) := by
              rw [hprod_staver]; push_cast; ring
    · rw [hp_eq]
      have hdvdC : p ∣ Nat.choose p N := hp.dvd_choose_self (by omega : N ≠ 0) hN_lt
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvdC (N + 1)) tsum
  rcases h_lhs_int with ⟨L, hLq, hLz⟩
  rcases h_rhs_int with ⟨Rnat, hRq, hpR⟩
  have hL_eq_R : L = Rnat := by
    have hst := staver_identity N hN1
    have hq_eq : (L : ℚ) = (Rnat : ℚ) := by
      rw [← hLq, ← hRq, hst]
    exact Nat.cast_injective hq_eq
  have hpL : p ∣ L := hL_eq_R ▸ hpR
  rcases hpL with ⟨u, hu⟩
  have hD_unit : (D : ZMod (p ^ r)) * (D : ZMod (p ^ r))⁻¹ = 1 := by
    have hcop_r : Nat.Coprime D (p ^ r) := hD_cop.pow_right r
    rw [mul_comm]
    exact ZMod.inv_mul_of_unit (D : ZMod (p ^ r)) ((ZMod.isUnit_iff_coprime D (p ^ r)).mpr hcop_r)
  have hL_mod : (L : ZMod (p ^ r)) = (p : ZMod (p ^ r)) * (u : ZMod (p ^ r)) := by
    rw [hu]; push_cast; rfl
  rw [← hN_succ]
  refine ⟨(D : ZMod (p ^ r))⁻¹ * (u : ZMod (p ^ r)), ?_⟩
  calc
    ∑ n ∈ Finset.Ico 1 (N + 1), (Nat.centralBinom n : ZMod (p ^ r)) * (n : ZMod (p ^ r))⁻¹
        = ((D : ZMod (p ^ r))⁻¹ * (D : ZMod (p ^ r))) *
            ∑ n ∈ Finset.Ico 1 (N + 1), (Nat.centralBinom n : ZMod (p ^ r)) * (n : ZMod (p ^ r))⁻¹ := by
          rw [mul_comm ((D : ZMod (p ^ r))⁻¹) _, hD_unit, one_mul]
    _ = (D : ZMod (p ^ r))⁻¹ * (L : ZMod (p ^ r)) := by rw [mul_assoc, hLz]
    _ = (p : ZMod (p ^ r)) * ((D : ZMod (p ^ r))⁻¹ * (u : ZMod (p ^ r))) := by
          rw [hL_mod]; ring

/-! ## Section 4: Finite WZ Proof of Supercongruence (10) Modulo `p^3` -/

private def F10 {R : Type*} [CommRing R] (inv2 : R) (invFac : ℕ → R) (n k : ℕ) : R :=
  (3 * (n : R) + 2 * (k : R) + 1) * zPoch inv2 n * (zPoch (inv2 + (k : R)) n) ^ 2 *
    (invFac n) ^ 3 * (4 : R) ^ n

private def G10 {R : Type*} [CommRing R] (inv2 : R) (invFac : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | m + 1, k =>
    -(zPoch inv2 (m + 1) * (zPoch (inv2 + (k : R)) m) ^ 2 * (invFac m) ^ 3 * (4 : R) ^ (m + 1))

@[simp] private theorem G10_succ {R : Type*} [CommRing R] (inv2 : R) (invFac : ℕ → R)
    (m k : ℕ) :
    G10 inv2 invFac (m + 1) k =
      -(zPoch inv2 (m + 1) * (zPoch (inv2 + (k : R)) m) ^ 2 * (invFac m) ^ 3 * (4 : R) ^ (m + 1)) := rfl

private theorem poly10_wz_zero {R : Type*} [CommRing R] {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    (k : R) :
    (2 * (k - 1) + 1) - (2 * k + 1) = -inv2 * 4 := by
  calc
    (2 * (k - 1) + 1) - (2 * k + 1) = -2 := by ring
    _ = -(2 * inv2) * 2 := by rw [h2]; ring
    _ = -inv2 * 4 := by ring

private theorem poly10_wz_succ {R : Type*} [CommRing R] {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    (m k : R) :
    (3 * (m + 1) + 2 * (k - 1) + 1) * (inv2 + k - 1) ^ 2 -
      (3 * (m + 1) + 2 * k + 1) * (inv2 + k + m) ^ 2 =
      -4 * (inv2 + m + 1) * (inv2 + k + m) ^ 2 + (m + 1) ^ 3 := by
  have ha : inv2 + k - 1 = inv2 * (2 * k - 1) := by linear_combination -k * h2 + h2
  have hb : inv2 + k + m = inv2 * (2 * k + 2 * m + 1) := by linear_combination -(k + m) * h2
  have hc : inv2 + m + 1 = inv2 * (2 * m + 3) := by linear_combination -(m + 1) * h2
  have h4 : (4 : R) * inv2 ^ 2 = 1 := by
    calc
      (4 : R) * inv2 ^ 2 = ((2 : R) * inv2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [h2]
      _ = 1 := one_pow 2
  rw [ha, hb, hc, mul_pow, mul_pow]
  have hstep1 :
      (3 * (m + 1) + 2 * (k - 1) + 1) * (inv2 ^ 2 * (2 * k - 1) ^ 2) -
        (3 * (m + 1) + 2 * k + 1) * (inv2 ^ 2 * (2 * k + 2 * m + 1) ^ 2) =
      inv2 ^ 2 * (-2 * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 2 + 4 * (m + 1) ^ 3) := by
    calc
      (3 * (m + 1) + 2 * (k - 1) + 1) * (inv2 ^ 2 * (2 * k - 1) ^ 2) -
          (3 * (m + 1) + 2 * k + 1) * (inv2 ^ 2 * (2 * k + 2 * m + 1) ^ 2)
          = inv2 ^ 2 *
              ((3 * (m + 1) + 2 * (k - 1) + 1) * (2 * k - 1) ^ 2 -
                (3 * (m + 1) + 2 * k + 1) * (2 * k + 2 * m + 1) ^ 2) := by ring
      _ = inv2 ^ 2 * (-2 * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 2 + 4 * (m + 1) ^ 3) := by
            congr 1; ring
  have hstep2 :
      -4 * (inv2 * (2 * m + 3)) * (inv2 ^ 2 * (2 * k + 2 * m + 1) ^ 2) + (m + 1) ^ 3 =
      inv2 ^ 2 * (-2 * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 2 + 4 * (m + 1) ^ 3) := by
    calc
      -4 * (inv2 * (2 * m + 3)) * (inv2 ^ 2 * (2 * k + 2 * m + 1) ^ 2) + (m + 1) ^ 3
          = -2 * (2 * inv2) * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 2 * inv2 ^ 2 +
              (m + 1) ^ 3 * (4 * inv2 ^ 2) := by
            rw [h4]; ring
      _ = -2 * 1 * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 2 * inv2 ^ 2 +
              4 * inv2 ^ 2 * (m + 1) ^ 3 := by rw [h2]; ring
      _ = inv2 ^ 2 * (-2 * (2 * m + 3) * (2 * k + 2 * m + 1) ^ 2 + 4 * (m + 1) ^ 3) := by ring
  exact hstep1.trans hstep2.symm

private theorem wz10_eq {p r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (n k : ℕ) (hn : n < p) (hk : 1 ≤ k) :
    let R := ZMod (p ^ r)
    let inv2 : R := (2 : R)⁻¹
    let invFac : ℕ → R := fun m => (m.factorial : R)⁻¹
    F10 inv2 invFac n (k - 1) - F10 inv2 invFac n k =
      G10 inv2 invFac (n + 1) k - G10 inv2 invFac n k := by
  intro R inv2 invFac
  have h2 : (2 : R) * inv2 = 1 := two_mul_inv_zmod_pow hp hp2
  cases n with
  | zero =>
    unfold F10 G10
    dsimp only [invFac]
    have h1inv : ((1 : R)⁻¹) = 1 := by dsimp only [R]; simp
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, zPoch_succ, zPoch_zero, pow_zero,
      one_mul, mul_one, Nat.factorial_zero, Nat.cast_one, h1inv, one_pow]
    have hkm : ((k - 1 : ℕ) : R) = (k : R) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hkm]
    have hpoly := poly10_wz_zero h2 (k : R)
    linear_combination hpoly
  | succ m =>
    have hm_succ : m + 1 < p := hn
    have hm1_mul : ((m : R) + 1) * ((m : R) + 1)⁻¹ = 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using nat_mul_inv_zmod_pow (r := r) hp hm_succ (Nat.succ_pos m)
    have hinvFac_succ : invFac (m + 1) * ((m : R) + 1) = invFac m :=
      invFac_succ_mul hp hm_succ
    have hinvFac_split : invFac (m + 1) = invFac m * ((m : R) + 1)⁻¹ := by
      calc
        invFac (m + 1) = invFac (m + 1) * (((m : R) + 1) * ((m : R) + 1)⁻¹) := by
          rw [hm1_mul, mul_one]
        _ = (invFac (m + 1) * ((m : R) + 1)) * ((m : R) + 1)⁻¹ := by ring
        _ = invFac m * ((m : R) + 1)⁻¹ := by rw [hinvFac_succ]
    have hkm : ((k - 1 : ℕ) : R) = (k : R) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    have hPoch_km : zPoch (inv2 + ((k - 1 : ℕ) : R)) (m + 1) =
        (inv2 + (k : R) - 1) * zPoch (inv2 + (k : R)) m := by
      rw [hkm, show inv2 + ((k : R) - 1) = (inv2 + (k : R)) - 1 by ring, zPoch_sub_one_succ]
    have hPoch_k : zPoch (inv2 + (k : R)) (m + 1) =
        zPoch (inv2 + (k : R)) m * (inv2 + (k : R) + (m : R)) := zPoch_succ _ _
    have hA_succ : zPoch inv2 (m + 2) = zPoch inv2 (m + 1) * (inv2 + (m : R) + 1) := by
      rw [zPoch_succ]; push_cast; ring
    set A := zPoch inv2 (m + 1)
    set B := zPoch (inv2 + (k : R)) m
    set C := invFac m
    set base : R := A * B ^ 2 * C ^ 3 * (4 : R) ^ (m + 1) * (((m : R) + 1)⁻¹) ^ 3
    have hF1 : F10 inv2 invFac (m + 1) (k - 1) =
        base * ((3 * ((m : R) + 1) + 2 * ((k : R) - 1) + 1) * (inv2 + (k : R) - 1) ^ 2) := by
      unfold F10
      rw [hPoch_km, hkm, hinvFac_split]
      push_cast
      dsimp [base, A, B, C]
      ring
    have hF2 : F10 inv2 invFac (m + 1) k =
        base * ((3 * ((m : R) + 1) + 2 * (k : R) + 1) * (inv2 + (k : R) + (m : R)) ^ 2) := by
      unfold F10
      rw [hPoch_k, hinvFac_split]
      push_cast
      dsimp [base, A, B, C]
      ring
    have hG2 : G10 inv2 invFac (m + 2) k =
        base * (-4 * (inv2 + (m : R) + 1) * (inv2 + (k : R) + (m : R)) ^ 2) := by
      rw [G10_succ, hA_succ, hPoch_k, hinvFac_split, pow_succ (4 : R) (m + 1)]
      dsimp [base, A, B, C]
      ring
    have hG1 : G10 inv2 invFac (m + 1) k = base * (-((m : R) + 1) ^ 3) := by
      rw [G10_succ]
      have hid1 : (((m : R) + 1)⁻¹) ^ 3 * ((m : R) + 1) ^ 3 = 1 := by
        rw [← mul_pow, mul_comm, hm1_mul, one_pow]
      calc
        -(A * B ^ 2 * C ^ 3 * (4 : R) ^ (m + 1))
            = -(A * B ^ 2 * C ^ 3 * (4 : R) ^ (m + 1)) * ((((m : R) + 1)⁻¹) ^ 3 * ((m : R) + 1) ^ 3) := by
              rw [hid1, mul_one]
        _ = base * (-((m : R) + 1) ^ 3) := by dsimp [base]; ring
    rw [hF1, hF2, hG2, hG1]
    have hpoly := poly10_wz_succ h2 (m : R) (k : R)
    linear_combination base * hpoly

private theorem F10_half_sum_eq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    let R := ZMod (p ^ 3)
    let inv2 : R := (2 : R)⁻¹
    let invFac : ℕ → R := fun m => (m.factorial : R)⁻¹
    ∑ n ∈ Finset.range ((p + 1) / 2), F10 inv2 invFac n ((p - 1) / 2) = (p : R) := by
  intro R inv2 invFac
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2 := two_mul_inv_zmod_pow (r := 3) hp hp2
  have hpos : 0 < (p + 1) / 2 := by omega
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos]
  have h0 : F10 inv2 invFac 0 ((p - 1) / 2) = (p : R) := by
    unfold F10
    dsimp only [invFac]
    have h1inv : ((1 : R)⁻¹) = 1 := by dsimp only [R]; simp
    simp only [Nat.cast_zero, mul_zero, zero_add, zPoch_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, h1inv, one_pow]
    have h := congrArg (Nat.cast : ℕ → R) (show 2 * ((p - 1) / 2) + 1 = p by omega)
    push_cast at h
    exact h
  have hbase : inv2 + (((p - 1) / 2 : ℕ) : R) = inv2 * (p : R) := by
    have hmul : (2 : R) * (inv2 + (((p - 1) / 2 : ℕ) : R)) = (p : R) := by
      calc
        (2 : R) * (inv2 + (((p - 1) / 2 : ℕ) : R)) = (2 : R) * inv2 + 2 * (((p - 1) / 2 : ℕ) : R) := by ring
        _ = 1 + 2 * (((p - 1) / 2 : ℕ) : R) := by rw [h2]
        _ = ((2 * ((p - 1) / 2) + 1 : ℕ) : R) := by push_cast; ring
        _ = (p : R) := by rw [show 2 * ((p - 1) / 2) + 1 = p by omega]
    calc
      inv2 + (((p - 1) / 2 : ℕ) : R) = (inv2 * 2) * (inv2 + (((p - 1) / 2 : ℕ) : R)) := by
        rw [mul_comm inv2 2, h2, one_mul]
      _ = inv2 * (2 * (inv2 + (((p - 1) / 2 : ℕ) : R))) := by ring
      _ = inv2 * (p : R) := by rw [hmul]
  have hp3_zero : (p : R) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hrest_eq : ∀ n ∈ Finset.Ico 1 ((p + 1) / 2),
      F10 inv2 invFac n ((p - 1) / 2) =
        3 * inv2 ^ 2 * (p : R) ^ 2 * ((Nat.centralBinom n : R) * (n : R)⁻¹) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnp : n < p := by have := (Finset.mem_Ico.mp hn).2; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hPoch_shift : zPoch (inv2 + (((p - 1) / 2 : ℕ) : R)) (m + 1) =
        (inv2 * (p : R)) * zPoch (inv2 * (p : R) + 1) m := by
      rw [hbase]
      have h := zPoch_add_one (inv2 * (p : R)) m
      -- Wait: `zPoch (c) (m + 1) = zPoch c m * (c + m) = c * zPoch (c + 1) m`!
      rw [zPoch_succ, ← h]
    have hmod_p : ∃ q : R, zPoch (inv2 * (p : R) + 1) m = (m.factorial : R) + (p : R) * q := by
      rcases p_dvd_zPoch_add_one_sub_fac (inv2 * (p : R)) m with ⟨t, ht⟩
      refine ⟨inv2 * t, ?_⟩
      linear_combination ht
    rcases hmod_p with ⟨q, hq⟩
    have hsq : (zPoch (inv2 + (((p - 1) / 2 : ℕ) : R)) (m + 1)) ^ 2 =
        inv2 ^ 2 * (p : R) ^ 2 * (m.factorial : R) ^ 2 := by
      rw [hPoch_shift, hq, mul_pow, mul_pow]
      calc
        inv2 ^ 2 * (p : R) ^ 2 * ((m.factorial : R) + (p : R) * q) ^ 2
            = inv2 ^ 2 * (p : R) ^ 2 * (m.factorial : R) ^ 2 +
                (p : R) ^ 3 * (inv2 ^ 2 * (2 * (m.factorial : R) * q + (p : R) * q ^ 2)) := by ring
        _ = inv2 ^ 2 * (p : R) ^ 2 * (m.factorial : R) ^ 2 := by rw [hp3_zero]; ring
    have hkill_p : (3 * ((m + 1 : ℕ) : R) + 2 * (((p - 1) / 2 : ℕ) : R) + 1) * (p : R) ^ 2 =
        3 * ((m + 1 : ℕ) : R) * (p : R) ^ 2 := by
      have hp_lin : 2 * (((p - 1) / 2 : ℕ) : R) + 1 = (p : R) := by
        have h := congrArg (Nat.cast : ℕ → R) (show 2 * ((p - 1) / 2) + 1 = p by omega)
        push_cast at h
        exact h
      calc
        (3 * ((m + 1 : ℕ) : R) + 2 * (((p - 1) / 2 : ℕ) : R) + 1) * (p : R) ^ 2
            = 3 * ((m + 1 : ℕ) : R) * (p : R) ^ 2 + (2 * (((p - 1) / 2 : ℕ) : R) + 1) * (p : R) ^ 2 := by
              ring
        _ = 3 * ((m + 1 : ℕ) : R) * (p : R) ^ 2 + (p : R) ^ 3 := by rw [hp_lin]; ring
        _ = 3 * ((m + 1 : ℕ) : R) * (p : R) ^ 2 := by rw [hp3_zero, add_zero]
    have hm1_mul : ((m + 1 : ℕ) : R) * ((m + 1 : ℕ) : R)⁻¹ = 1 :=
      nat_mul_inv_zmod_pow hp hnp hn1
    have hfac_m1 := fac_mul_inv_zmod_pow (r := 3) hp hnp
    have hcb := zPoch_inv2_mul_invFac (r := 3) hp hp2 hnp
    have h2n := two_pow_mul_inv_zmod_pow (r := 3) (k := 2 * (m + 1)) hp hp2
    have h4eq : (4 : R) ^ (m + 1) = (2 : R) ^ (2 * (m + 1)) := by
      rw [show (4 : R) = (2 : R) ^ 2 by norm_num, ← pow_mul]
    have hfac_cancel : (m.factorial : R) ^ 2 * (invFac (m + 1)) ^ 2 = (((m + 1 : ℕ) : R)⁻¹) ^ 2 := by
      dsimp [invFac]
      have hfac_rel : ((m + 1 : ℕ) : R) * (m.factorial : R) * ((m + 1).factorial : R)⁻¹ = 1 := by
        have hcast : ((m + 1 : ℕ) : R) * (m.factorial : R) = ((m + 1).factorial : R) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hcast]
        exact hfac_m1
      calc
        (m.factorial : R) ^ 2 * (((m + 1).factorial : R)⁻¹) ^ 2
            = ((m.factorial : R) * ((m + 1).factorial : R)⁻¹) ^ 2 *
                (((m + 1 : ℕ) : R) * ((m + 1 : ℕ) : R)⁻¹) ^ 2 := by
              rw [hm1_mul, one_pow, mul_one]; ring
        _ = (((m + 1 : ℕ) : R) * (m.factorial : R) * ((m + 1).factorial : R)⁻¹) ^ 2 *
              (((m + 1 : ℕ) : R)⁻¹) ^ 2 := by ring
        _ = (((m + 1 : ℕ) : R)⁻¹) ^ 2 := by rw [hfac_rel, one_pow, one_mul]
    unfold F10
    rw [hsq]
    calc
      (3 * ((m + 1 : ℕ) : R) + 2 * (((p - 1) / 2 : ℕ) : R) + 1) * zPoch inv2 (m + 1) *
          (inv2 ^ 2 * (p : R) ^ 2 * (m.factorial : R) ^ 2) * (invFac (m + 1)) ^ 3 * (4 : R) ^ (m + 1)
          = ((3 * ((m + 1 : ℕ) : R) + 2 * (((p - 1) / 2 : ℕ) : R) + 1) * (p : R) ^ 2) *
              inv2 ^ 2 * ((m.factorial : R) ^ 2 * (invFac (m + 1)) ^ 2) *
              (zPoch inv2 (m + 1) * invFac (m + 1)) * (4 : R) ^ (m + 1) := by ring
      _ = (3 * ((m + 1 : ℕ) : R) * (p : R) ^ 2) * inv2 ^ 2 * (((m + 1 : ℕ) : R)⁻¹) ^ 2 *
            ((Nat.centralBinom (m + 1) : R) * ((2 : R) ^ (2 * (m + 1)))⁻¹) * (2 : R) ^ (2 * (m + 1)) := by
          rw [hkill_p, hfac_cancel, hcb, h4eq]
      _ = 3 * inv2 ^ 2 * (p : R) ^ 2 * (Nat.centralBinom (m + 1) : R) * ((m + 1 : ℕ) : R)⁻¹ *
            (((m + 1 : ℕ) : R) * ((m + 1 : ℕ) : R)⁻¹) *
            ((2 : R) ^ (2 * (m + 1)) * ((2 : R) ^ (2 * (m + 1)))⁻¹) := by ring
      _ = 3 * inv2 ^ 2 * (p : R) ^ 2 * ((Nat.centralBinom (m + 1) : R) * ((m + 1 : ℕ) : R)⁻¹) := by
          rw [hm1_mul, h2n, mul_one, mul_one]; ring
  rw [h0, Finset.sum_congr rfl hrest_eq, ← Finset.mul_sum]
  rcases p_dvd_sum_centralBinom_div_n (r := 3) hp hp3 with ⟨q, hq⟩
  rw [hq]
  calc
    (p : R) + 3 * inv2 ^ 2 * (p : R) ^ 2 * ((p : R) * q)
        = (p : R) + (p : R) ^ 3 * (3 * inv2 ^ 2 * q) := by ring
    _ = (p : R) := by rw [hp3_zero, zero_mul, add_zero]

private theorem guillera_zudilin_supercongruence_10_gt3 (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((Nat.centralBinom n : ZMod (p ^ 3)) ^ 3 * (3 * (n : ZMod (p ^ 3)) + 1) *
        ((2 : ZMod (p ^ 3)) ^ (4 * n))⁻¹) = (p : ZMod (p ^ 3)) := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set R := ZMod (p ^ 3)
  set inv2 : R := (2 : R)⁻¹
  set invFac : ℕ → R := fun m => (m.factorial : R)⁻¹
  have h2 := two_mul_inv_zmod_pow (r := 3) hp hp2
  have hF0_eq : ∀ n ∈ Finset.range ((p + 1) / 2),
      (Nat.centralBinom n : R) ^ 3 * (3 * (n : R) + 1) * ((2 : R) ^ (4 * n))⁻¹ =
        F10 inv2 invFac n 0 := by
    intro n hn
    have hnp : n < p := by have := Finset.mem_range.mp hn; omega
    have hcb := zPoch_inv2_mul_invFac (r := 3) hp hp2 hnp
    have h2n := two_pow_mul_inv_zmod_pow (r := 3) (k := 2 * n) hp hp2
    have h4pow : ((2 : R) ^ (4 * n))⁻¹ = (((2 : R) ^ (2 * n))⁻¹) ^ 2 := by
      have hunit : (2 : R) ^ (4 * n) * (((2 : R) ^ (2 * n))⁻¹) ^ 2 = 1 := by
        calc
          (2 : R) ^ (4 * n) * (((2 : R) ^ (2 * n))⁻¹) ^ 2
              = ((2 : R) ^ (2 * n) * ((2 : R) ^ (2 * n))⁻¹) ^ 2 := by
                rw [mul_pow, ← pow_mul]; ring_nf
          _ = 1 ^ 2 := by rw [h2n]
          _ = 1 := one_pow 2
      have hmul : (2 : R) ^ (4 * n) * ((2 : R) ^ (4 * n))⁻¹ = 1 :=
        two_pow_mul_inv_zmod_pow (r := 3) (k := 4 * n) hp hp2
      calc
        ((2 : R) ^ (4 * n))⁻¹ = ((2 : R) ^ (4 * n))⁻¹ * 1 := (mul_one _).symm
        _ = ((2 : R) ^ (4 * n))⁻¹ * ((2 : R) ^ (4 * n) * (((2 : R) ^ (2 * n))⁻¹) ^ 2) := by
          rw [hunit]
        _ = (((2 : R) ^ (4 * n))⁻¹ * (2 : R) ^ (4 * n)) * (((2 : R) ^ (2 * n))⁻¹) ^ 2 := by ring
        _ = 1 * (((2 : R) ^ (2 * n))⁻¹) ^ 2 := by rw [mul_comm _ ((2 : R) ^ (4 * n)), hmul]
        _ = (((2 : R) ^ (2 * n))⁻¹) ^ 2 := one_mul _
    have h4eq : (4 : R) ^ n = (2 : R) ^ (2 * n) := by
      rw [show (4 : R) = (2 : R) ^ 2 by norm_num, ← pow_mul]
    have hcancel : (((2 : R) ^ (2 * n))⁻¹) ^ 3 * (2 : R) ^ (2 * n) =
        (((2 : R) ^ (2 * n))⁻¹) ^ 2 := by
      rw [show (((2 : R) ^ (2 * n))⁻¹) ^ 3 = (((2 : R) ^ (2 * n))⁻¹) ^ 2 * ((2 : R) ^ (2 * n))⁻¹ by ring,
        mul_assoc, mul_comm (((2 : R) ^ (2 * n))⁻¹) ((2 : R) ^ (2 * n)), h2n, mul_one]
    have hpow_cb : zPoch inv2 n * zPoch inv2 n ^ 2 * invFac n ^ 3 * (4 : R) ^ n =
        (Nat.centralBinom n : R) ^ 3 * (((2 : R) ^ (2 * n))⁻¹) ^ 3 * (2 : R) ^ (2 * n) := by
      calc
        zPoch inv2 n * zPoch inv2 n ^ 2 * invFac n ^ 3 * (4 : R) ^ n
            = (zPoch inv2 n * invFac n) ^ 3 * (4 : R) ^ n := by ring
        _ = ((Nat.centralBinom n : R) * ((2 : R) ^ (2 * n))⁻¹) ^ 3 * (2 : R) ^ (2 * n) := by
              rw [hcb, h4eq]
        _ = (Nat.centralBinom n : R) ^ 3 * (((2 : R) ^ (2 * n))⁻¹) ^ 3 * (2 : R) ^ (2 * n) := by
              rw [mul_pow]
    have hF_rw : F10 inv2 invFac n 0 =
        (3 * (n : R) + 1) * (zPoch inv2 n * zPoch inv2 n ^ 2 * invFac n ^ 3 * (4 : R) ^ n) := by
      unfold F10
      simp only [Nat.cast_zero, mul_zero, add_zero]
      ring
    rw [hF_rw, hpow_cb, h4pow]
    calc
      (Nat.centralBinom n : R) ^ 3 * (3 * (n : R) + 1) * (((2 : R) ^ (2 * n))⁻¹) ^ 2
          = (3 * (n : R) + 1) * (Nat.centralBinom n : R) ^ 3 *
              ((((2 : R) ^ (2 * n))⁻¹) ^ 3 * (2 : R) ^ (2 * n)) := by rw [hcancel]; ring
      _ = (3 * (n : R) + 1) *
            ((Nat.centralBinom n : R) ^ 3 * (((2 : R) ^ (2 * n))⁻¹) ^ 3 * (2 : R) ^ (2 * n)) := by
            ring
  have hstep_k : ∀ k : ℕ, 1 ≤ k → k ≤ (p - 1) / 2 →
      ∑ n ∈ Finset.range ((p + 1) / 2), F10 inv2 invFac n (k - 1) =
        ∑ n ∈ Finset.range ((p + 1) / 2), F10 inv2 invFac n k := by
    intro k hk1 hk2
    have hsum_eq : ∑ n ∈ Finset.range ((p + 1) / 2), (F10 inv2 invFac n (k - 1) - F10 inv2 invFac n k) =
        G10 inv2 invFac ((p + 1) / 2) k := by
      have hwz : ∑ n ∈ Finset.range ((p + 1) / 2), (F10 inv2 invFac n (k - 1) - F10 inv2 invFac n k) =
          ∑ n ∈ Finset.range ((p + 1) / 2), (G10 inv2 invFac (n + 1) k - G10 inv2 invFac n k) :=
        Finset.sum_congr rfl fun n hn => by
          have hnp : n < p := by have := Finset.mem_range.mp hn; omega
          exact wz10_eq hp hp2 n k hnp hk1
      rw [hwz, Finset.sum_range_sub (fun n => G10 inv2 invFac n k) ((p + 1) / 2)]
      simp [G10]
    have hG_vanish : G10 inv2 invFac ((p + 1) / 2) k = 0 := by
      have hm_eq : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
      rcases p_dvd_zPoch_half_succ (r := 3) hp hp2 with ⟨q1, hq1⟩
      rcases p_dvd_zPoch_half_add_k (r := 3) hp hp2 hk1 hk2 with ⟨q2, hq2⟩
      rw [hm_eq, G10_succ, ← hm_eq, hq1, hq2]
      have hp3_zero : (p : R) ^ 3 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [mul_pow]
      rw [show -((p : R) * q1 * ((p : R) ^ 2 * q2 ^ 2) * (invFac ((p - 1) / 2)) ^ 3 * (4 : R) ^ ((p + 1) / 2))
            = -((p : R) ^ 3) * (q1 * q2 ^ 2 * (invFac ((p - 1) / 2)) ^ 3 * (4 : R) ^ ((p + 1) / 2)) by ring]
      rw [hp3_zero, neg_zero, zero_mul]
    rw [hG_vanish, Finset.sum_sub_distrib, sub_eq_zero] at hsum_eq
    exact hsum_eq
  have htel_k : ∀ k : ℕ, k ≤ (p - 1) / 2 →
      ∑ n ∈ Finset.range ((p + 1) / 2), F10 inv2 invFac n 0 =
        ∑ n ∈ Finset.range ((p + 1) / 2), F10 inv2 invFac n k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hst := hstep_k (k + 1) hk1 hk
      simp only [Nat.add_sub_cancel] at hst
      rw [ih (by omega), hst]
  rw [Finset.sum_congr rfl hF0_eq, htel_k ((p - 1) / 2) le_rfl]
  exact F10_half_sum_eq hp hp3

/--
**Guillera–Zudilin (2012, Eq. (10)) Supercongruence Modulo `p^3` (Unconditional)**:
For every odd prime `p` (`p ≠ 2`),
`∑ n ∈ Finset.range ((p + 1) / 2), C(2n, n)^3 * (3n + 1) / 2^(4n) ≡ p [MOD p^3]`.
-/
theorem guillera_zudilin_supercongruence_10 (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((Nat.centralBinom n : ZMod (p ^ 3)) ^ 3 * (3 * (n : ZMod (p ^ 3)) + 1) *
        ((2 : ZMod (p ^ 3)) ^ (4 * n))⁻¹) = (p : ZMod (p ^ 3)) := by
  by_cases hp3 : 3 < p
  · exact guillera_zudilin_supercongruence_10_gt3 p hp hp3
  · have hp_eq3 : p = 3 := by
      have hge2 := hp.two_le
      omega
    subst hp_eq3
    have hinv16 : (16 : ZMod (3 ^ 3)) * (16 : ZMod (3 ^ 3))⁻¹ = 1 := by
      have h := two_pow_mul_inv_zmod_pow (p := 3) (r := 3) (k := 4) hp hp2
      rwa [show (2 : ZMod (3 ^ 3)) ^ 4 = 16 by norm_num] at h
    rw [show (3 + 1) / 2 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    norm_num [Nat.centralBinom]
    have hsum : (1 : ZMod (3 ^ 3)) + 2 * ((16 : ZMod (3 ^ 3)) * (16 : ZMod (3 ^ 3))⁻¹) = 3 := by
      rw [hinv16, mul_one]
      norm_num
    linear_combination hsum

end GuilleraSupercong.GuilleraSupercongUnconditional
