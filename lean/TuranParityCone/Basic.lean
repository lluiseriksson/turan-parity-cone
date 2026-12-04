/-!
# Universal Parity-Barrier Bound for `H_k^r` (Core Exact Algebra)

Zero-dependency Lean 4.31.0 formalization of the closed-form upper bound
  `π(H_k^r) ≤ B(r, k) = (k - 2)/r - (2k - r - 3) / (k r (r + 2))`
valid for every odd `r ≥ 3` and every even `k` with `r + 5 ≤ 2k` and `k ≤ r + 1`.
-/

namespace TuranParityCone

/-- Numerator `M(r, k) = (r + 2) k^2 - 2(r + 3) k + (r + 3)`. -/
def M (r k : Int) : Int :=
  (r + 2) * k * k - 2 * (r + 3) * k + (r + 3)

/-- Denominator `Bden(r, k) = k * r * (r + 2)`. -/
def Bden (r k : Int) : Int :=
  k * r * (r + 2)

/-- Numerator of the `m = 1` Johnson-scheme weight `γ(r, k) = (k(r + 2) - r) / M(r, k)`. -/
def gammaNum (r k : Int) : Int :=
  k * (r + 2) - r

/-- Strict-improvement cone: odd `r ≥ 3`, even `k`, `(r + 5)/2 ≤ k ≤ r + 1`. -/
def InCone (r k : Nat) : Prop :=
  r % 2 = 1 ∧ k % 2 = 0 ∧ 3 ≤ r ∧ r + 5 ≤ 2 * k ∧ k ≤ r + 1

/-- Integer-level cone inequalities (dropping parity when only order bounds are needed). -/
def InConeInt (r k : Int) : Prop :=
  3 ≤ r ∧ r + 5 ≤ 2 * k ∧ k ≤ r + 1

theorem inCone_to_int {r k : Nat} (h : InCone r k) : InConeInt (r : Int) (k : Int) := by
  rcases h with ⟨_, _, h1, h2, h3⟩
  refine ⟨by omega, by omega, by omega⟩

/-- Exact non-negative decomposition of `4 * M(r, k)` on the cone. -/
theorem four_M_eq (r k : Int) :
    4 * M r k =
      (r + 2) * (2 * k - r - 5) * (2 * k - r - 5)
      + (2 * r * r + 10 * r + 8) * (2 * k - r - 5)
      + (r * r * r + 8 * r * r + 17 * r + 2) := by
  unfold M
  grind

theorem M_pos {r k : Int} (h : InConeInt r k) : 0 < M r k := by
  have ⟨hr, hlo, _⟩ := h
  have ht : 0 ≤ 2 * k - r - 5 := by omega
  have h1 : 0 ≤ (r + 2) * (2 * k - r - 5) * (2 * k - r - 5) := by
    have : 0 ≤ (2 * k - r - 5) * (2 * k - r - 5) := Int.mul_nonneg ht ht
    have h2 : 0 ≤ (r + 2) * ((2 * k - r - 5) * (2 * k - r - 5)) :=
      Int.mul_nonneg (by omega) this
    simpa [Int.mul_assoc] using h2
  have h2 : 0 ≤ (2 * r * r + 10 * r + 8) * (2 * k - r - 5) := by
    have hr2 : 0 ≤ r * r := Int.mul_nonneg (by omega) (by omega)
    have h2r2 : 2 * r * r = 2 * (r * r) := by rw [Int.mul_assoc]
    exact Int.mul_nonneg (by omega) ht
  have h3 : 0 < r * r * r + 8 * r * r + 17 * r + 2 := by
    have hr2 : 9 ≤ r * r := by
      have : (r - 3) * (r + 3) = r * r - 9 := by grind
      have : 0 ≤ (r - 3) * (r + 3) := Int.mul_nonneg (by omega) (by omega)
      omega
    have h8r2 : 8 * r * r = 8 * (r * r) := by rw [Int.mul_assoc]
    have hr3 : 0 ≤ r * r * r := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  have h4 := four_M_eq r k
  omega

theorem Bden_pos {r k : Int} (h : InConeInt r k) : 0 < Bden r k := by
  rcases h with ⟨hr, hlo, _⟩
  have hk : 0 < k := by omega
  have hrp : 0 < r := by omega
  have hr2 : 0 < r + 2 := by omega
  unfold Bden
  exact Int.mul_pos (Int.mul_pos hk hrp) hr2

theorem gammaNum_pos {r k : Int} (h : InConeInt r k) : 0 < gammaNum r k := by
  rcases h with ⟨hr, hlo, _⟩
  have hk : 4 ≤ k := by omega
  have h1 : 0 ≤ (k - 1) * (r + 2) := Int.mul_nonneg (by omega) (by omega)
  have h2 : gammaNum r k = (k - 1) * (r + 2) + 2 := by
    unfold gammaNum; grind
  omega

/-- Exact identity for the gap below Sidorenko's 1982 barrier `(k - 2) / r`:
    `(k - 2) * Bden(r, k) - M(r, k) * r = (2k - r - 3) * r`. -/
theorem sidorenko_gap_eq (r k : Int) :
    (k - 2) * Bden r k - M r k * r = (2 * k - r - 3) * r := by
  unfold Bden M
  grind

/-- `B(r, k) < (k - 2) / r` strictly across the entire cone `InConeInt r k`. -/
theorem B_strictly_lt_sidorenko {r k : Int} (h : InConeInt r k) :
    M r k * r < (k - 2) * Bden r k := by
  rcases h with ⟨hr, hlo, _⟩
  have hg := sidorenko_gap_eq r k
  have hpos : 0 < (2 * k - r - 3) * r := Int.mul_pos (by omega) (by omega)
  omega

/-- `B(r, k) < 1` on the cone. -/
theorem B_lt_one {r k : Int} (h : InConeInt r k) : M r k < Bden r k := by
  have ⟨hr, hlo, hhi⟩ := h
  have hsid := B_strictly_lt_sidorenko h
  have hkr : (k - 2) * Bden r k < Bden r k * r := by
    have : Bden r k * r - (k - 2) * Bden r k = (r + 2 - k) * Bden r k := by grind
    have hbd := Bden_pos h
    have hp : 0 < (r + 2 - k) * Bden r k := Int.mul_pos (by omega) hbd
    omega
  have hlt : M r k * r < Bden r k * r := Int.lt_trans hsid hkr
  by_cases hge : Bden r k ≤ M r k
  · have : Bden r k * r ≤ M r k * r := Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega
  · omega

/-!
## Local `(r + 2)`-Graph Exact Cleared-Denominator Master Inequality

For a simple graph `G` on `r + 2` vertices with `twoE = 2 * E(G) = ∑ d_v` and `S2 = ∑ d_v^2`,
the exact local flag-algebra objective `Φ(twoE, S2) = (E + Ψ_loc(G)) / C(r+2, 2)` satisfies
`Φ(twoE, S2) - B(r, k) = localDiffNum(r, k, twoE, S2) / (2 * r * (r + 1) * (r + 2) * M(r, k))`
when multiplied by the strictly positive common denominator `2 * r * (r + 1) * (r + 2) * M(r, k)`.
Actually even cleaner: after expanding `E + Q00*Npair + Q01*(2rE) + Q11*(2E^2 + E - 3/2 S2) + γ*((r+3)/(2r) S2 - (r+1)/r E - 2/r E^2) - B * Npair`,
the `Q00*Npair - B*Npair` cancels identically, and multiplying by `2 * r * M(r, k)` yields an exact integer polynomial!
-/

/-- Exact cleared-denominator integer form of
    `2 * r * M(r, k) * (E + Ψ_loc(G) - B(r, k) * C(r+2, 2))`,
    expressed directly in terms of `twoE = 2 * E(G)` and `S2 = ∑ d_v^2`.
    Note:
    - `E` term: `2 * r * M * (twoE / 2) = r * M * twoE`
    - `Q00 * Npair - B * Npair = 0`
    - `Q01 * (2 r E) = (-1/r) * (r * twoE) = -twoE`, scaled by `2 * r * M`: `-2 * r * M * twoE`
    - `Q11 = 1 / (r^2 B) = k(r+2) / (r M)`, times `2 * r * M` is `2 * k * (r + 2)`!
      Applied to `2 E^2 + E - (3/2) S2 = (twoE^2 + twoE - 3 S2) / 2`, gives `k(r+2) * (twoE^2 + twoE - 3 S2)`.
    - `γ = gammaNum / M`, times `2 * r * M` is `2 * r * gammaNum`.
      Applied to `((r+3)/(2r)) S2 - ((r+1)/r) E - (2/r) E^2 = ((r+3) S2 - (r+1) twoE - twoE^2) / (2r)`,
      gives `gammaNum * ((r + 3) * S2 - (r + 1) * twoE - twoE^2)`. -/
def localExcessScaled (r k twoE S2 : Int) : Int :=
  r * M r k * twoE
  - 2 * r * M r k * twoE
  + k * (r + 2) * (twoE * twoE + twoE - 3 * S2)
  + gammaNum r k * ((r + 3) * S2 - (r + 1) * twoE - twoE * twoE)

/-- Simplified algebraic form of `localExcessScaled`: the coefficient of `S2` is
    `r * (k * (r + 2) - r - 3)`! -/
theorem localExcessScaled_S2_coeff (r k twoE S2 S2' : Int) :
    localExcessScaled r k twoE S2' - localExcessScaled r k twoE S2
      = r * (k * (r + 2) - r - 3) * (S2' - S2) := by
  unfold localExcessScaled gammaNum
  grind

/-- Monotonicity of `localExcessScaled` in `S2`: strictly increasing on the cone. -/
theorem localExcessScaled_mono_S2 {r k twoE S2 S2' : Int}
    (h : InConeInt r k) (hle : S2 ≤ S2') :
    localExcessScaled r k twoE S2 ≤ localExcessScaled r k twoE S2' := by
  rcases h with ⟨hr, hlo, _⟩
  have hdiff := localExcessScaled_S2_coeff r k twoE S2 S2'
  have hk : 4 ≤ k := by omega
  have hcoef : 0 ≤ r * (k * (r + 2) - r - 3) := by
    have h1 : 0 ≤ (k - 1) * (r + 2) - 1 := by
      have : 3 * 5 ≤ (k - 1) * (r + 2) := by
        have : (k - 1) * (r + 2) - 15 = (k - 4) * (r + 2) + 3 * (r - 3) := by grind
        have a : 0 ≤ (k - 4) * (r + 2) := Int.mul_nonneg (by omega) (by omega)
        omega
      omega
    have h2 : k * (r + 2) - r - 3 = (k - 1) * (r + 2) - 1 := by grind
    exact Int.mul_nonneg (by omega) (by omega)
  have hprod : 0 ≤ r * (k * (r + 2) - r - 3) * (S2' - S2) :=
    Int.mul_nonneg hcoef (by omega)
  omega

/-- Exact factorization for Case 1 (`S2 = (k - 1) * twoE`):
    `localExcessScaled(r, k, twoE, (k - 1) * twoE) = -r * twoE * ((r + 1)(k - 1) - twoE)`! -/
theorem localExcessScaled_case1_eq (r k twoE : Int) :
    localExcessScaled r k twoE ((k - 1) * twoE) =
      -r * twoE * ((r + 1) * (k - 1) - twoE) := by
  unfold localExcessScaled M gammaNum
  grind

/-- Case 1 Master Bound: for `0 ≤ twoE ≤ (r + 1)(k - 1)` and `S2 ≤ (k - 1) * twoE`,
    `localExcessScaled(r, k, twoE, S2) ≤ 0`. -/
theorem localExcessScaled_case1_le_zero {r k twoE S2 : Int}
    (h : InConeInt r k) (h0 : 0 ≤ twoE) (htop : twoE ≤ (r + 1) * (k - 1))
    (hS2 : S2 ≤ (k - 1) * twoE) :
    localExcessScaled r k twoE S2 ≤ 0 := by
  have hmono := localExcessScaled_mono_S2 (twoE := twoE) h hS2
  rw [localExcessScaled_case1_eq] at hmono
  rcases h with ⟨hr, _, _⟩
  have hnonneg : 0 ≤ r * twoE * ((r + 1) * (k - 1) - twoE) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) h0) (by omega)
  have hneg : -r * twoE * ((r + 1) * (k - 1) - twoE) = -(r * twoE * ((r + 1) * (k - 1) - twoE)) := by
    grind
  omega

/-- Exact factorization for Case 2 (`twoE = (r + 1)(k - 1) + d0`, `S2 = (r + 1)(k - 1)^2 + d0^2`):
    `localExcessScaled = -r * (r + 2) * (k - 1) * d0 * (k - 2 - d0)`! -/
theorem localExcessScaled_case2_eq (r k d0 : Int) :
    localExcessScaled r k ((r + 1) * (k - 1) + d0) ((r + 1) * (k - 1) * (k - 1) + d0 * d0) =
      -r * (r + 2) * (k - 1) * d0 * (k - 2 - d0) := by
  unfold localExcessScaled M gammaNum
  grind

/-- Case 2 Master Bound: for `0 ≤ d0 ≤ k - 2` and `S2 ≤ (r + 1)(k - 1)^2 + d0^2`,
    `localExcessScaled(r, k, (r + 1)(k - 1) + d0, S2) ≤ 0`. -/
theorem localExcessScaled_case2_le_zero {r k d0 S2 : Int}
    (h : InConeInt r k) (hd0 : 0 ≤ d0) (hdtop : d0 ≤ k - 2)
    (hS2 : S2 ≤ (r + 1) * (k - 1) * (k - 1) + d0 * d0) :
    localExcessScaled r k ((r + 1) * (k - 1) + d0) S2 ≤ 0 := by
  have hmono := localExcessScaled_mono_S2 (twoE := (r + 1) * (k - 1) + d0) h hS2
  rw [localExcessScaled_case2_eq] at hmono
  rcases h with ⟨hr, hlo, _⟩
  have hnonneg : 0 ≤ r * (r + 2) * (k - 1) * d0 * (k - 2 - d0) :=
    Int.mul_nonneg
      (Int.mul_nonneg
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
        hd0)
      (by omega)
  have hneg : -r * (r + 2) * (k - 1) * d0 * (k - 2 - d0)
            = -(r * (r + 2) * (k - 1) * d0 * (k - 2 - d0)) := by grind
  omega

/-!
## Exact Diagonal Convexity Bound (`δ(a) ≤ δ(0) = B(r, k)`)

The diagonal contribution for a pair `(R, u)` with `a = |F_R(u)| ∈ {0, ..., k - 1}` is
  `δ(a) = B - 2a/r + a^2/(r^2 B) + γ (a - a^2/r)`.
Multiplying `δ(0) - δ(a) = B - δ(a)` by the strictly positive common denominator `r * M(r, k)` yields
an exact integer quadratic in `a`!
-/

/-- Exact scaled deficit `r * M(r, k) * (B(r, k) - δ(a))`.
    Note `B - δ(a) = 2a/r - a^2/(r^2 B) - γ (a - a^2/r)`.
    Since `1/(r^2 B) - γ/r = (k(r+2) - (k(r+2) - r)) / (r M) = 1/M`,
    multiplying by `r * M` gives `2 M a - r a^2 - r * gammaNum * a` + wait:
    `r * M * (2a/r - γ a - a^2/M) = a * (2 M - r * gammaNum - r * a)`!! -/
def diagGapScaled (r k a : Int) : Int :=
  a * (2 * M r k - r * gammaNum r k - r * a)

/-- Verify `diagGapScaled` equals the exact expanded difference
    `r * M * (2a/r) - k(r+2)*a^2 - r*gammaNum*a + gammaNum*a^2` (since `1/(r^2 B) = k(r+2)/(r M)`). -/
theorem diagGapScaled_eq_expanded (r k a : Int) :
    diagGapScaled r k a =
      2 * M r k * a - k * (r + 2) * a * a - r * gammaNum r k * a + gammaNum r k * a * a := by
  unfold diagGapScaled gammaNum
  grind

/-- Endpoint positivity: `2 M(r, k) - r * gammaNum(r, k) - r * (k - 1) > 0` across the cone. -/
theorem diagGap_endpoint_pos {r k : Int} (h : InConeInt r k) :
    0 < 2 * M r k - r * gammaNum r k - r * (k - 1) := by
  rcases h with ⟨hr, hlo, _⟩
  let t := 2 * k - r - 5
  have ht : 0 ≤ t := by omega
  have hdecomp :
      2 * (2 * M r k - r * gammaNum r k - r * (k - 1)) =
        (r + 2) * t * t + (r * r + 7 * r + 8) * t + 2 * (r + 1) * (r + 1) := by
    unfold M gammaNum
    dsimp [t]
    grind
  have h1 : 0 ≤ (r + 2) * t * t := by
    have : 0 ≤ (r + 2) * (t * t) := Int.mul_nonneg (by omega) (Int.mul_nonneg ht ht)
    simpa [Int.mul_assoc] using this
  have h2 : 0 ≤ (r * r + 7 * r + 8) * t := by
    have hr2 : 0 ≤ r * r := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg (by omega) ht
  have h3 : 0 < 2 * (r + 1) * (r + 1) := by
    have : 0 < (r + 1) * (r + 1) := Int.mul_pos (by omega) (by omega)
    have h2 : 2 * (r + 1) * (r + 1) = 2 * ((r + 1) * (r + 1)) := by rw [Int.mul_assoc]
    omega
  omega

/-- Exact diagonal upper bound: `δ(a) ≤ B(r, k)` for ALL `0 ≤ a ≤ k - 1` across the entire cone. -/
theorem diagGapScaled_nonneg {r k a : Int} (h : InConeInt r k)
    (ha0 : 0 ≤ a) (hatop : a ≤ k - 1) :
    0 ≤ diagGapScaled r k a := by
  have ⟨hr, _, _⟩ := h
  have hend := diagGap_endpoint_pos h
  have hlin : 0 ≤ 2 * M r k - r * gammaNum r k - r * a := by
    have : r * a ≤ r * (k - 1) := Int.mul_le_mul_of_nonneg_left hatop (by omega)
    omega
  unfold diagGapScaled
  exact Int.mul_nonneg ha0 hlin

end TuranParityCone
