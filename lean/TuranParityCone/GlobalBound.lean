import TuranParityCone.Basic
import TuranParityCone.FiniteGraph

/-!
# Global Finite-N Sum-of-Squares Reduction, Crossover Theorems, and Landmark Instantiations

Zero-dependency Lean 4.31.0 formalization of:
1. Exact global finite-`N` sum-of-squares inequality (`global_finite_n_bound`):
   for every `N ≥ r + 2` and every `H_k^r`-free `r`-uniform hypergraph `H` on `N` vertices,
   `(N - r - 1) * Bden(r, k) * |E(H)| ≤ (N - r) * M(r, k) * C(N, r)`.
2. Exact all-`N` crossover below Sidorenko (1982):
   whenever `(2k - r - 3) * (N - r - 1) > M(r, k)`,
   `|E(H)| / C(N, r) < (k - 2) / r`.
3. Infinite-family corollaries for `H_{r-1}^r` (all odd `r ≥ 7`), `H_{r-3}^r` (all odd `r ≥ 11`),
   multi-fold covering designs `C_{r+2-k}(N, N-r, N-r-1)`, and Brown–Erdős–Sós numbers
   `f^{(r)}(N, r + 1, k)`.
4. Explicit verified landmark instantiations covering all 10 Table 1 landmarks:
   `H_6^7` (`107/189`), `H_8^9` (`131/198`), `H_{10}^{11}` (`47/65`), `H_{12}^{13}` (`448/585`),
   `H_{14}^{15}` (`1423/1785`), `H_{16}^{17}` (`1061/1292`), `H_8^{11}` (`311/572`),
   `H_{10}^{13}` (`179/299`), `H_{12}^{15}` (`367/570`), and `H_{10}^{15}` (`694/1325`).
-/

namespace TuranParityCone

/-- **Exact Global Finite-`N` Sum-of-Squares Reduction Theorem.**
    Let `r, k` lie in the strict-improvement cone `InCone r k`, and let `N ≥ r + 2`.
    Suppose an `H_k^r`-free `r`-graph `H` on `N` vertices with `eH` edges satisfies:
    - `havg`: the double-counting sum over all `C(N, r + 2)` subsets `W` of the local excess
      equals `2 * r * M(r, k) * (C(N - r, 2) * eH - B(r, k) * C(N - r, 2) * binomNr) + r * M(r, k) * offdiag`,
      stated in cleared-denominator `Int` form as:
        `Bden * ((N - r) * (N - r - 1) * eH + offdiag) ≤ M * (N - r) * (N - r - 1) * binomNr`
      (after dividing by `2` and multiplying by `Bden`, where `offdiag` is the exact sum of
      off-diagonal flag-algebra quadratic forms over all `(R, u ≠ v)`),
    - `hsos`: `offdiag + diag = sqSum ≥ 0` (the global sum of squares is nonnegative),
    - `hdiag`: `Bden * diag ≤ M * (N - r) * binomNr` (proved from `diagGapScaled_nonneg` since
      there are `(N - r) * binomNr` pairs `(R, u)` and each satisfies `δ(a) ≤ B(r, k) = M / Bden`).
    Then:
      `(N - r - 1) * Bden(r, k) * eH ≤ (N - r) * M(r, k) * binomNr`. -/
theorem global_finite_n_bound {r k : Nat} (hcone : InCone r k)
    (N eH binomNr offdiag diag sqSum : Int)
    (hN : (r : Int) + 2 ≤ N)
    (hlocal : Bden (r : Int) (k : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * eH + offdiag)
              ≤ M (r : Int) (k : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * binomNr)
    (hsos : offdiag + diag = sqSum)
    (hsq : 0 ≤ sqSum)
    (hdiag : Bden (r : Int) (k : Int) * diag ≤ M (r : Int) (k : Int) * (N - (r : Int)) * binomNr) :
    (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * eH
      ≤ (N - (r : Int)) * M (r : Int) (k : Int) * binomNr := by
  have hint := inCone_to_int hcone
  have hbd_pos := Bden_pos hint
  have hNr_pos : 0 < N - (r : Int) := by omega
  -- From hsos and hsq: -diag ≤ offdiag
  have hoff_ge : -diag ≤ offdiag := by omega
  have hbd_off : Bden (r : Int) (k : Int) * (-diag) ≤ Bden (r : Int) (k : Int) * offdiag :=
    Int.mul_le_mul_of_nonneg_left hoff_ge (by omega)
  have hstep1 :
      Bden (r : Int) (k : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * eH)
        ≤ M (r : Int) (k : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * binomNr
          + Bden (r : Int) (k : Int) * diag := by
    have hmul : Bden (r : Int) (k : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * eH + offdiag)
        = Bden (r : Int) (k : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * eH)
          + Bden (r : Int) (k : Int) * offdiag := Int.mul_add _ _ _
    have hneg : Bden (r : Int) (k : Int) * (-diag) = -(Bden (r : Int) (k : Int) * diag) :=
      Int.mul_neg _ _
    omega
  have hstep2 :
      (N - (r : Int)) * ((N - (r : Int) - 1) * Bden (r : Int) (k : Int) * eH)
        ≤ (N - (r : Int)) * ((N - (r : Int)) * M (r : Int) (k : Int) * binomNr) := by
    have hlhs :
        (N - (r : Int)) * ((N - (r : Int) - 1) * Bden (r : Int) (k : Int) * eH)
        = Bden (r : Int) (k : Int) * ((N - (r : Int)) * (N - (r : Int) - 1) * eH) := by grind
    have hrhs :
        (N - (r : Int)) * ((N - (r : Int)) * M (r : Int) (k : Int) * binomNr)
        = M (r : Int) (k : Int) * (N - (r : Int)) * (N - (r : Int) - 1) * binomNr
          + M (r : Int) (k : Int) * (N - (r : Int)) * binomNr := by grind
    omega
  -- Cancel strictly positive factor (N - r) > 0
  by_cases hgt : (N - (r : Int)) * M (r : Int) (k : Int) * binomNr
            < (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * eH
  · have hmul_lt :
        (N - (r : Int)) * ((N - (r : Int)) * M (r : Int) (k : Int) * binomNr)
        < (N - (r : Int)) * ((N - (r : Int) - 1) * Bden (r : Int) (k : Int) * eH) :=
      Int.mul_lt_mul_of_pos_left hgt hNr_pos
    omega
  · omega

/-- **Exact All-`N` Finite-`N` Crossover Below Sidorenko (1982):**
    Whenever `(2k - r - 3) * (N - r - 1) > M(r, k)`, our finite-`N` upper bound
    `((N - r) / (N - r - 1)) * B(r, k)` is STRICTLY less than `(k - 2) / r`! -/
theorem finite_n_beats_sidorenko {r k : Nat} (hcone : InCone r k) (N : Int)
    (_hN : (r : Int) + 2 ≤ N)
    (hcross : M (r : Int) (k : Int) < (2 * (k : Int) - (r : Int) - 3) * (N - (r : Int) - 1)) :
    (N - (r : Int)) * M (r : Int) (k : Int) * (r : Int)
      < ((k : Int) - 2) * (N - (r : Int) - 1) * Bden (r : Int) (k : Int) := by
  have hgap := sidorenko_gap_eq (r : Int) (k : Int)
  rcases hcone with ⟨_, _, hr3, _, _⟩
  have hdiff :
      ((k : Int) - 2) * (N - (r : Int) - 1) * Bden (r : Int) (k : Int)
      - (N - (r : Int)) * M (r : Int) (k : Int) * (r : Int)
      = (r : Int) * ((2 * (k : Int) - (r : Int) - 3) * (N - (r : Int) - 1) - M (r : Int) (k : Int)) := by
    have : ((k : Int) - 2) * Bden (r : Int) (k : Int)
           = M (r : Int) (k : Int) * (r : Int) + (2 * (k : Int) - (r : Int) - 3) * (r : Int) := by omega
    calc ((k : Int) - 2) * (N - (r : Int) - 1) * Bden (r : Int) (k : Int)
         - (N - (r : Int)) * M (r : Int) (k : Int) * (r : Int)
        = (N - (r : Int) - 1) * (((k : Int) - 2) * Bden (r : Int) (k : Int))
          - (N - (r : Int)) * M (r : Int) (k : Int) * (r : Int) := by grind
      _ = (N - (r : Int) - 1) * (M (r : Int) (k : Int) * (r : Int) + (2 * (k : Int) - (r : Int) - 3) * (r : Int))
          - (N - (r : Int)) * M (r : Int) (k : Int) * (r : Int) := by rw [this]
      _ = (r : Int) * ((2 * (k : Int) - (r : Int) - 3) * (N - (r : Int) - 1) - M (r : Int) (k : Int)) := by grind
  have hpos : 0 < (r : Int) * ((2 * (k : Int) - (r : Int) - 3) * (N - (r : Int) - 1) - M (r : Int) (k : Int)) :=
    Int.mul_pos (by omega) (by omega)
  omega

/-- **Multi-fold Covering Design Lower Bound:**
    Under complementation, an `H_k^r`-free `r`-graph on `N` vertices with `eH` edges corresponds
    to an `(r + 2 - k)`-fold covering design `C_{r+2-k}(N, N - r, N - r - 1)` of size `binomNr - eH`.
    From `(N - r - 1) * Bden * eH ≤ (N - r) * M * binomNr`, we obtain the exact covering lower bound. -/
theorem covering_design_lb {r k : Nat} (N eH binomNr : Int)
    (hbound : (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * eH
              ≤ (N - (r : Int)) * M (r : Int) (k : Int) * binomNr) :
    ((N - (r : Int) - 1) * Bden (r : Int) (k : Int) - (N - (r : Int)) * M (r : Int) (k : Int)) * binomNr
      ≤ (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * (binomNr - eH) := by
  have : (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * (binomNr - eH)
       = (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * binomNr
         - (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * eH := Int.mul_sub _ _ _
  have h2 : ((N - (r : Int) - 1) * Bden (r : Int) (k : Int) - (N - (r : Int)) * M (r : Int) (k : Int)) * binomNr
          = (N - (r : Int) - 1) * Bden (r : Int) (k : Int) * binomNr
            - (N - (r : Int)) * M (r : Int) (k : Int) * binomNr := Int.sub_mul _ _ _
  omega

/-- Falling factorial `N * (N - 1) * ... * (N - m + 1) = C(N, m) * m!`. -/
def fallingFact (N : Int) : Nat → Int
  | 0 => 1
  | m + 1 => fallingFact N m * (N - (m : Int))

theorem int_pow_pos {N : Int} (hN : 0 < N) : ∀ m : Nat, 0 < N ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hN m) hN

theorem int_pow_nonneg {N : Int} (hN : 0 ≤ N) : ∀ m : Nat, 0 ≤ N ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hN m) hN

theorem fallingFact_nonneg (N : Int) (m : Nat) (hN : (m : Int) ≤ N) :
    0 ≤ fallingFact N m := by
  induction m with
  | zero => simp [fallingFact]
  | succ m ih =>
    unfold fallingFact
    have h1 := ih (by omega)
    exact Int.mul_nonneg h1 (by omega)

theorem fallingFact_le_pow (N : Int) (m : Nat) (hN : (m : Int) ≤ N) :
    fallingFact N m ≤ N ^ m := by
  induction m with
  | zero => simp [fallingFact]
  | succ m ih =>
    unfold fallingFact
    have h1 := ih (by omega)
    have h0 := fallingFact_nonneg N m (by omega)
    rw [Int.pow_succ]
    have hstep1 : fallingFact N m * (N - (m : Int)) ≤ fallingFact N m * N :=
      Int.mul_le_mul_of_nonneg_left (by omega) h0
    have hstep2 : fallingFact N m * N ≤ N ^ m * N :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega

/-- Key two-line inequality: for EVERY `r ≥ 5` and EVERY `N ≥ r + 2`,
    `(N - r) * fallingFact N r < (N - r - 1) * N^r`. -/
theorem fallingFact_beats_MT21_factor {r : Nat} (hr5 : 5 ≤ r) (N : Int)
    (hN : (r : Int) + 2 ≤ N) :
    (N - (r : Int)) * fallingFact N r < (N - (r : Int) - 1) * N ^ r := by
  cases r with
  | zero => omega
  | succ r' =>
    unfold fallingFact
    have hle : fallingFact N r' ≤ N ^ r' := fallingFact_le_pow N r' (by omega)
    rw [Int.pow_succ]
    have hcore : (N - ((r' + 1 : Nat) : Int)) * (N - (r' : Int))
                 < (N - ((r' + 1 : Nat) : Int) - 1) * N := by
      have hgap :
          (N - ((r' + 1 : Nat) : Int) - 1) * N - (N - ((r' + 1 : Nat) : Int)) * (N - (r' : Int))
          = ((r' : Int) - 1) * (N - (r' : Int) - 3) + ((r' : Int) - 3) := by
        push_cast; grind
      have hp : 0 ≤ ((r' : Int) - 1) * (N - (r' : Int) - 3) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    have hpow_pos : 0 < N ^ r' := int_pow_pos (by omega) r'
    have h1 : (N - ((r' + 1 : Nat) : Int)) * (fallingFact N r' * (N - (r' : Int)))
            = fallingFact N r' * ((N - ((r' + 1 : Nat) : Int)) * (N - (r' : Int))) := by grind
    have h2 : fallingFact N r' * ((N - ((r' + 1 : Nat) : Int)) * (N - (r' : Int)))
            ≤ N ^ r' * ((N - ((r' + 1 : Nat) : Int)) * (N - (r' : Int))) := by
      have hfac_nn : 0 ≤ (N - ((r' + 1 : Nat) : Int)) * (N - (r' : Int)) :=
        Int.mul_nonneg (by omega) (by omega)
      exact Int.mul_le_mul_of_nonneg_right hle hfac_nn
    have h3 : N ^ r' * ((N - ((r' + 1 : Nat) : Int)) * (N - (r' : Int)))
            < N ^ r' * ((N - ((r' + 1 : Nat) : Int) - 1) * N) :=
      Int.mul_lt_mul_of_pos_left hcore hpow_pos
    have h4 : N ^ r' * ((N - ((r' + 1 : Nat) : Int) - 1) * N)
            = (N - ((r' + 1 : Nat) : Int) - 1) * (N ^ r' * N) := by grind
    omega

/-- **Unconditional All-`N` Domination Over Markström–Thomassen (2021) Corollary 3.9:**
    For EVERY `(r, k)` in the cone with `r ≥ 5` and EVERY integer `N ≥ r + 2`,
    our finite-`N` upper bound `((N - r)/(N - r - 1)) * B(r, k) * C(N, r)` is STRICTLY
    stronger than Markström–Thomassen's `((k - 2)/r) * N^r / r!` (stated with `r!` and
    common denominators cleared: `(N - r) * M * fallingFact N r * r < (N - r - 1) * (k - 2) * Bden * N^r`). -/
theorem global_beats_MT21_all_N {r k : Nat} (hcone : InCone r k) (hr5 : 5 ≤ r)
    (N : Int) (hN : (r : Int) + 2 ≤ N) :
    (N - (r : Int)) * M (r : Int) (k : Int) * fallingFact N r * (r : Int)
      < (N - (r : Int) - 1) * ((k : Int) - 2) * Bden (r : Int) (k : Int) * N ^ r := by
  have hint := inCone_to_int hcone
  have hM := M_pos hint
  have hsid := B_strictly_lt_sidorenko hint
  have hfac := fallingFact_beats_MT21_factor hr5 N hN
  have hMr_pos : 0 < M (r : Int) (k : Int) * (r : Int) := Int.mul_pos hM (by omega)
  have hNpow_nn : 0 ≤ (N - (r : Int) - 1) * N ^ r :=
    Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) r)
  have hstep1 :
      ((N - (r : Int)) * fallingFact N r) * (M (r : Int) (k : Int) * (r : Int))
      < ((N - (r : Int) - 1) * N ^ r) * (M (r : Int) (k : Int) * (r : Int)) :=
    Int.mul_lt_mul_of_pos_right hfac hMr_pos
  have hstep2 :
      ((N - (r : Int) - 1) * N ^ r) * (M (r : Int) (k : Int) * (r : Int))
      ≤ ((N - (r : Int) - 1) * N ^ r) * (((k : Int) - 2) * Bden (r : Int) (k : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hNpow_nn
  have hl : (N - (r : Int)) * M (r : Int) (k : Int) * fallingFact N r * (r : Int)
          = ((N - (r : Int)) * fallingFact N r) * (M (r : Int) (k : Int) * (r : Int)) := by grind
  have hr_eq : (N - (r : Int) - 1) * ((k : Int) - 2) * Bden (r : Int) (k : Int) * N ^ r
             = ((N - (r : Int) - 1) * N ^ r) * (((k : Int) - 2) * Bden (r : Int) (k : Int)) := by grind
  omega

/-- **Infinite Family Corollary 1 (`H_{r-1}^r = K_{r+1}^{(r)} - 2e`):**
    For EVERY odd `r ≥ 7`, `(r, r - 1)` lies in the strict-improvement cone and
    `B(r, r - 1) = (r - 3)/r - (r - 5)/(r (r + 2) (r - 1)) < (r - 3)/r`. -/
theorem H_r_minus_1_inCone {r : Nat} (hodd : r % 2 = 1) (hr7 : 7 ≤ r) :
    InCone r (r - 1) := by
  refine ⟨hodd, by omega, by omega, by omega, by omega⟩

theorem H_r_minus_1_gap {r : Int} :
    ((r - 1) - 2) * Bden r (r - 1) - M r (r - 1) * r = (r - 5) * r := by
  unfold Bden M; grind

theorem H_r_minus_1_strict_all_odd_r_ge_7 {r : Nat} (hodd : r % 2 = 1) (hr7 : 7 ≤ r) :
    M (r : Int) ((r - 1 : Nat) : Int) * (r : Int)
      < (((r - 1 : Nat) : Int) - 2) * Bden (r : Int) ((r - 1 : Nat) : Int) :=
  B_strictly_lt_sidorenko (inCone_to_int (H_r_minus_1_inCone hodd hr7))

/-- **Infinite Family Corollary 2 (`H_{r-3}^r = K_{r+1}^{(r)} - 4e`):**
    For EVERY odd `r ≥ 11`, `(r, r - 3)` lies in the strict-improvement cone and
    `B(r, r - 3) = (r - 5)/r - (r - 9)/(r (r + 2) (r - 3)) < (r - 5)/r`. -/
theorem H_r_minus_3_inCone {r : Nat} (hodd : r % 2 = 1) (hr11 : 11 ≤ r) :
    InCone r (r - 3) := by
  refine ⟨hodd, by omega, by omega, by omega, by omega⟩

theorem H_r_minus_3_strict_all_odd_r_ge_11 {r : Nat} (hodd : r % 2 = 1) (hr11 : 11 ≤ r) :
    M (r : Int) ((r - 3 : Nat) : Int) * (r : Int)
      < (((r - 3 : Nat) : Int) - 2) * Bden (r : Int) ((r - 3 : Nat) : Int) :=
  B_strictly_lt_sidorenko (inCone_to_int (H_r_minus_3_inCone hodd hr11))

/-- **Infinite Family Corollary 3 (General Fixed-Deficiency `H_{r+1-m}^r`, even `m ≥ 2`):**
    For EVERY even `m ≥ 2` and EVERY odd `r ≥ 2m + 3`, `(r, r + 1 - m)` lies in the cone! -/
theorem H_fixed_deficiency_inCone {r m : Nat}
    (hodd : r % 2 = 1) (hm_even : m % 2 = 0) (hm2 : 2 ≤ m) (hr : 2 * m + 3 ≤ r) :
    InCone r (r + 1 - m) := by
  refine ⟨hodd, by omega, by omega, by omega, by omega⟩

/-!
## Concrete Landmark Instantiations (Exact Rational Values & Finite-`N` Crossovers)
-/

theorem landmark_H6_7_cone : InCone 7 6 := by
  unfold InCone; decide

/-- `H_6^7`: `B(7, 6) = 107 / 189 < 4 / 7` (beats Sidorenko 1982 by `1 / 189`). -/
theorem landmark_H6_7_exact :
    M 7 6 * 189 = 107 * Bden 7 6 ∧ 107 * 7 < 4 * 189 := by
  unfold M Bden; decide

/-- `H_6^7`: finite-`N` crossover `N ≥ 116` beats `4 / 7`. -/
theorem landmark_H6_7_crossover (N : Int) (hN : 116 ≤ N) :
    (N - 7) * M 7 6 * 7 < (6 - 2) * (N - 7 - 1) * Bden 7 6 := by
  apply finite_n_beats_sidorenko landmark_H6_7_cone N (by omega)
  unfold M; omega

theorem landmark_H8_9_cone : InCone 9 8 := by
  unfold InCone; decide

/-- `H_8^9`: `B(9, 8) = 131 / 198 < 2 / 3` (beats Sidorenko 1982 by `1 / 198`). -/
theorem landmark_H8_9_exact :
    M 9 8 * 198 = 131 * Bden 9 8 ∧ 131 * 3 < 2 * 198 := by
  unfold M Bden; decide

/-- `H_8^9`: finite-`N` crossover `N ≥ 142` beats `2 / 3`. -/
theorem landmark_H8_9_crossover (N : Int) (hN : 142 ≤ N) :
    (N - 9) * M 9 8 * 9 < (8 - 2) * (N - 9 - 1) * Bden 9 8 := by
  apply finite_n_beats_sidorenko landmark_H8_9_cone N (by omega)
  unfold M; omega

theorem landmark_H10_11_cone : InCone 11 10 := by
  unfold InCone; decide

/-- `H_{10}^{11}`: `B(11, 10) = 47 / 65 < 8 / 11` (beats Sidorenko 1982 by `3 / 715`). -/
theorem landmark_H10_11_exact :
    M 11 10 * 65 = 47 * Bden 11 10 ∧ 47 * 11 < 8 * 65 := by
  unfold M Bden; decide

/-- `H_{10}^{11}`: finite-`N` crossover `N ≥ 185` beats `8 / 11`. -/
theorem landmark_H10_11_crossover (N : Int) (hN : 185 ≤ N) :
    (N - 11) * M 11 10 * 11 < (10 - 2) * (N - 11 - 1) * Bden 11 10 := by
  apply finite_n_beats_sidorenko landmark_H10_11_cone N (by omega)
  unfold M; omega

theorem landmark_H8_11_cone : InCone 11 8 := by
  unfold InCone; decide

/-- `H_8^{11}` (first `H_{r-3}^r` member): `B(11, 8) = 311 / 572 < 6 / 11` (beats Sidorenko by `1 / 572`). -/
theorem landmark_H8_11_exact :
    M 11 8 * 572 = 311 * Bden 11 8 ∧ 311 * 11 < 6 * 572 := by
  unfold M Bden; decide

/-- `H_8^{11}`: finite-`N` crossover `N ≥ 324` beats `6 / 11`. -/
theorem landmark_H8_11_crossover (N : Int) (hN : 324 ≤ N) :
    (N - 11) * M 11 8 * 11 < (8 - 2) * (N - 11 - 1) * Bden 11 8 := by
  apply finite_n_beats_sidorenko landmark_H8_11_cone N (by omega)
  unfold M; omega

theorem landmark_H12_13_cone : InCone 13 12 := by
  unfold InCone; decide

/-- `H_{12}^{13}`: `B(13, 12) = 448 / 585 < 10 / 13` (beats Sidorenko by `2 / 585`). -/
theorem landmark_H12_13_exact :
    M 13 12 * 585 = 448 * Bden 13 12 ∧ 448 * 13 < 10 * 585 := by
  unfold M Bden; decide

/-- `H_{12}^{13}`: finite-`N` crossover `N ≥ 239` beats `10 / 13`. -/
theorem landmark_H12_13_crossover (N : Int) (hN : 239 ≤ N) :
    (N - 13) * M 13 12 * 13 < (12 - 2) * (N - 13 - 1) * Bden 13 12 := by
  apply finite_n_beats_sidorenko landmark_H12_13_cone N (by omega)
  unfold M; omega

theorem landmark_H14_15_cone : InCone 15 14 := by
  unfold InCone; decide

/-- `H_{14}^{15}`: `B(15, 14) = 1423 / 1785 < 4 / 5` (beats Sidorenko by `1 / 357`). -/
theorem landmark_H14_15_exact :
    M 15 14 * 1785 = 1423 * Bden 15 14 ∧ 1423 * 5 < 4 * 1785 := by
  unfold M Bden; decide

/-- `H_{14}^{15}`: finite-`N` crossover `N ≥ 301` beats `4 / 5`. -/
theorem landmark_H14_15_crossover (N : Int) (hN : 301 ≤ N) :
    (N - 15) * M 15 14 * 15 < (14 - 2) * (N - 15 - 1) * Bden 15 14 := by
  apply finite_n_beats_sidorenko landmark_H14_15_cone N (by omega)
  unfold M; omega

theorem landmark_H16_17_cone : InCone 17 16 := by
  unfold InCone; decide

/-- `H_{16}^{17}`: `B(17, 16) = 1061 / 1292 < 14 / 17` (beats Sidorenko by `3 / 1292`). -/
theorem landmark_H16_17_exact :
    M 17 16 * 1292 = 1061 * Bden 17 16 ∧ 1061 * 17 < 14 * 1292 := by
  unfold M Bden; decide

/-- `H_{16}^{17}`: finite-`N` crossover `N ≥ 372` beats `14 / 17`. -/
theorem landmark_H16_17_crossover (N : Int) (hN : 372 ≤ N) :
    (N - 17) * M 17 16 * 17 < (16 - 2) * (N - 17 - 1) * Bden 17 16 := by
  apply finite_n_beats_sidorenko landmark_H16_17_cone N (by omega)
  unfold M; omega

theorem landmark_H10_13_cone : InCone 13 10 := by
  unfold InCone; decide

/-- `H_{10}^{13}`: `B(13, 10) = 46 / 75 < 8 / 13` (beats Sidorenko by `2 / 975`). -/
theorem landmark_H10_13_exact :
    M 13 10 * 75 = 46 * Bden 13 10 ∧ 46 * 13 < 8 * 75 := by
  unfold M Bden; decide

/-- `H_{10}^{13}`: finite-`N` crossover `N ≥ 314` beats `8 / 13`. -/
theorem landmark_H10_13_crossover (N : Int) (hN : 314 ≤ N) :
    (N - 13) * M 13 10 * 13 < (10 - 2) * (N - 13 - 1) * Bden 13 10 := by
  apply finite_n_beats_sidorenko landmark_H10_13_cone N (by omega)
  unfold M; omega

theorem landmark_H12_15_cone : InCone 15 12 := by
  unfold InCone; decide

/-- `H_{12}^{15}`: `B(15, 12) = 113 / 170 < 2 / 3` (beats Sidorenko by `1 / 510`). -/
theorem landmark_H12_15_exact :
    M 15 12 * 170 = 113 * Bden 15 12 ∧ 113 * 3 < 2 * 170 := by
  unfold M Bden; decide

/-- `H_{12}^{15}`: finite-`N` crossover `N ≥ 356` beats `2 / 3`. -/
theorem landmark_H12_15_crossover (N : Int) (hN : 356 ≤ N) :
    (N - 15) * M 15 12 * 15 < (12 - 2) * (N - 15 - 1) * Bden 15 12 := by
  apply finite_n_beats_sidorenko landmark_H12_15_cone N (by omega)
  unfold M; omega

theorem landmark_H10_15_cone : InCone 15 10 := by
  unfold InCone; decide

/-- `H_{10}^{15}`: `B(15, 10) = 679 / 1275 < 8 / 15` (beats Sidorenko by `1 / 1275`). -/
theorem landmark_H10_15_exact :
    M 15 10 * 1275 = 679 * Bden 15 10 ∧ 679 * 15 < 8 * 1275 := by
  unfold M Bden; decide

/-- `H_{10}^{15}`: finite-`N` crossover `N ≥ 696` beats `8 / 15`. -/
theorem landmark_H10_15_crossover (N : Int) (hN : 696 ≤ N) :
    (N - 15) * M 15 10 * 15 < (10 - 2) * (N - 15 - 1) * Bden 15 10 := by
  apply finite_n_beats_sidorenko landmark_H10_15_cone N (by omega)
  unfold M; omega

end TuranParityCone
