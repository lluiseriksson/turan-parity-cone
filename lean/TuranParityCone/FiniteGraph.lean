import TuranParityCone.Basic

/-!
# Finite Simple Graphs, Handshaking Parity Obstruction, and Exact Local Identities

Zero-dependency Lean 4.31.0 formalization of:
1. Finite summation algebra over `Fin n`.
2. Handshaking Lemma (`sumDeg_even`) for every `SimpleGraph n`.
3. Parity obstruction (`parity_obstruction`): for odd `r` and even `k`,
   every simple graph on `r + 2` vertices with `Δ(G) ≤ k - 1` satisfies
   `2 |E(G)| ≤ (r + 2)(k - 1) - 1`.
4. Elementary Case-1 and Case-2 `∑ d_v^2` bounds (`sumDegSq_case1`, `sumDegSq_case2`).
5. Exact wedge-count identity (`sum_commonNbrs_eq`) and pair-product identity (`sum_adj_deg_prod_eq`).
6. End-to-end local master inequality (`local_master_graph_ineq`) directly on ANY
   `SimpleGraph (r + 2)` with `Δ(G) ≤ k - 1`.
-/

namespace TuranParityCone

/-- Finite sum `∑_{i : Fin n} f i` defined recursively on `n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_const (n : Nat) (c : Int) :
    finSum (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp [finSum, ih]
    grind

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

/-- Fubini / swap of finite double sums over `Fin m × Fin n`. -/
theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

/-- Product of two sums equals the double sum of products. -/
theorem finSum_mul_finSum {m n : Nat} (f : Fin m → Int) (g : Fin n → Int) :
    finSum f * finSum g = finSum (fun i => finSum (fun j => f i * g j)) := by
  have h1 : ∀ i : Fin m, finSum (fun j : Fin n => f i * g j) = f i * finSum g :=
    fun i => finSum_mul_left (f i) g
  rw [finSum_congr h1, finSum_mul_right]

/-- Diagonal extraction: `∑_i ∑_j f i j = ∑_i f i i + ∑_i ∑_j (if i = j then 0 else f i j)`. -/
theorem finSum_diag_split {n : Nat} (f : Fin n → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun i => f i i) +
      finSum (fun i => finSum (fun j => if i = j then 0 else f i j)) := by
  have hrow : ∀ i : Fin n,
      finSum (fun j => f i j) = f i i + finSum (fun j => if i = j then 0 else f i j) := by
    intro i
    have hdelta : ∀ (k : Nat) (idx : Fin k) (g : Fin k → Int),
        finSum (fun j : Fin k => if idx = j then g j else 0) = g idx := by
      intro k
      induction k with
      | zero => intro idx; exact Fin.elim0 idx
      | succ k ih =>
        intro idx g
        simp only [finSum]
        by_cases hlast : idx = ⟨k, Nat.lt_succ_self k⟩
        · subst hlast
          have hzero : finSum (fun j : Fin k =>
              if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then g j.castSucc else 0) = 0 := by
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero k
            · intro j
              have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j.castSucc := by
                intro heq
                have := congrArg Fin.val heq
                simp at this
                omega
              simp [hne]
          simp [hzero]
        · have hlt : idx.val < k := by
            have := idx.isLt
            have : idx.val ≠ k := by
              intro hv
              apply hlast
              exact Fin.ext hv
            omega
          let idx' : Fin k := ⟨idx.val, hlt⟩
          have hcast : idx = idx'.castSucc := Fin.ext rfl
          have hstep :
              finSum (fun j : Fin k => if idx = j.castSucc then g j.castSucc else 0) =
              finSum (fun j : Fin k => if idx' = j then g j.castSucc else 0) := by
            apply finSum_congr
            intro j
            have hiff : (idx = j.castSucc) ↔ (idx' = j) := by
              constructor
              · intro heq
                have hval : idx.val = j.val := congrArg Fin.val heq
                exact Fin.ext hval
              · intro heq; rw [hcast, heq]
            by_cases hcond : idx' = j
            · have hc2 : idx = j.castSucc := hiff.mpr hcond
              simp [hcond, hc2]
            · have hc2 : idx ≠ j.castSucc := fun hc => hcond (hiff.mp hc)
              simp [hcond, hc2]
          rw [hstep, ih idx' (fun j => g j.castSucc)]
          rw [if_neg hlast, Int.add_zero, hcast]
    have hsplit : ∀ j : Fin n, f i j = (if i = j then f i j else 0) + (if i = j then 0 else f i j) := by
      intro j; by_cases hij : i = j <;> simp [hij]
    rw [finSum_congr hsplit, finSum_add, hdelta n i (f i)]
  rw [finSum_congr hrow, finSum_add]

/-- Core one-line Book lemma: for non-negative integers `x : Fin n → Int`,
    `∑_i (x i)^2 ≤ (∑_i x i)^2`. -/
theorem finSum_sq_le_sq_finSum {n : Nat} {x : Fin n → Int} (hx : ∀ i, 0 ≤ x i) :
    finSum (fun i => x i * x i) ≤ finSum x * finSum x := by
  rw [finSum_mul_finSum, finSum_diag_split]
  have hoff : 0 ≤ finSum (fun i => finSum (fun j => if i = j then 0 else x i * x j)) := by
    apply finSum_nonneg; intro i
    apply finSum_nonneg; intro j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
      exact Int.mul_nonneg (hx i) (hx j)
  omega

/-- Finite simple graph on `Fin n` (symmetric, irreflexive). -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Indicator `0/1` of an edge `uv ∈ E(G)`. -/
def edgeInd {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Int :=
  if G.adj u v then 1 else 0

theorem edgeInd_symm {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    edgeInd G u v = edgeInd G v u := by
  unfold edgeInd; rw [G.symm]

theorem edgeInd_diag {n : Nat} (G : SimpleGraph n) (u : Fin n) :
    edgeInd G u u = 0 := by
  unfold edgeInd; rw [G.loopless]; rfl

/-- Degree of vertex `u` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Int :=
  finSum (fun v => edgeInd G u v)

theorem deg_nonneg {n : Nat} (G : SimpleGraph n) (u : Fin n) : 0 ≤ deg G u := by
  unfold deg
  apply finSum_nonneg
  intro v; unfold edgeInd; cases G.adj u v <;> decide

/-- Sum of all degrees `2 |E(G)| = ∑_u deg(u)`. -/
def sumDeg {n : Nat} (G : SimpleGraph n) : Int :=
  finSum (fun u => deg G u)

/-- Sum of squared degrees `S_2(G) = ∑_u deg(u)^2`. -/
def sumDegSq {n : Nat} (G : SimpleGraph n) : Int :=
  finSum (fun u => deg G u * deg G u)

/-- Common neighbor count `c_G(u, v) = |N_G(u) ∩ N_G(v)|`. -/
def commonNbrs {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Int :=
  finSum (fun w => edgeInd G u w * edgeInd G v w)

/-- Helper: restrict a simple graph on `Fin (n + 1)` to `Fin n`. -/
def SimpleGraph.restrict {n : Nat} (G : SimpleGraph (n + 1)) : SimpleGraph n where
  adj u v := G.adj u.castSucc v.castSucc
  symm u v := G.symm u.castSucc v.castSucc
  loopless u := G.loopless u.castSucc

/-- **Handshaking Lemma:** for every finite simple graph `G`, `∑_u deg(u)` is even. -/
theorem sumDeg_even {n : Nat} (G : SimpleGraph n) : ∃ E : Int, sumDeg G = 2 * E := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih G.restrict with ⟨E', hE'⟩
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hsplit : sumDeg G = sumDeg G.restrict + 2 * deg G last := by
      unfold sumDeg
      simp only [finSum]
      have hdeg_cast : ∀ u : Fin n, deg G u.castSucc = deg G.restrict u + edgeInd G u.castSucc last := by
        intro u
        unfold deg SimpleGraph.restrict edgeInd
        simp [finSum, last]
      rw [finSum_congr hdeg_cast, finSum_add]
      have hlast_deg : deg G last = finSum (fun u : Fin n => edgeInd G u.castSucc last) := by
        unfold deg
        simp only [finSum]
        change finSum (fun i : Fin n => edgeInd G last i.castSucc) + edgeInd G last last = _
        rw [edgeInd_diag, Int.add_zero]
        apply finSum_congr
        intro u
        exact edgeInd_symm G last u.castSucc
      rw [← hlast_deg]
      change sumDeg G.restrict + deg G last + deg G last = sumDeg G.restrict + 2 * deg G last
      omega
    exact ⟨E' + deg G last, by omega⟩

/-- **Handshaking Parity Obstruction:** when `r` is odd and `k` is even, no simple graph on `r + 2`
    vertices with `Δ(G) ≤ k - 1` can be `(k - 1)`-regular, so `∑ d_v ≤ (r + 2)(k - 1) - 1`. -/
theorem parity_obstruction {r k : Nat} (hodd : r % 2 = 1) (heven : k % 2 = 0)
    (G : SimpleGraph (r + 2)) (hdeg : ∀ u, deg G u ≤ (k : Int) - 1) :
    sumDeg G ≤ ((r : Int) + 2) * ((k : Int) - 1) - 1 := by
  have hle : sumDeg G ≤ ((r : Int) + 2) * ((k : Int) - 1) := by
    unfold sumDeg
    have := finSum_le (f := fun u => deg G u) (g := fun _ => (k : Int) - 1) hdeg
    rw [finSum_const] at this
    simpa [Int.natCast_add] using this
  rcases sumDeg_even G with ⟨E, hE⟩
  have hodd_prod : (((r : Int) + 2) * ((k : Int) - 1)) % 2 = 1 := by
    have hr1 : ((r : Int) + 2) % 2 = 1 := by omega
    have hk1 : ((k : Int) - 1) % 2 = 1 := by omega
    have hmul : (((r : Int) + 2) * ((k : Int) - 1)) % 2
        = ((((r : Int) + 2) % 2) * (((k : Int) - 1) % 2)) % 2 := Int.mul_emod _ _ _
    rw [hmul, hr1, hk1]
    rfl
  omega

/-- Case 1 degree-square bound: `∀ u, deg(u) ≤ D → ∑ deg(u)^2 ≤ D * ∑ deg(u)`. -/
theorem sumDegSq_case1 {n : Nat} (G : SimpleGraph n) (D : Int)
    (hdeg : ∀ u, deg G u ≤ D) :
    sumDegSq G ≤ D * sumDeg G := by
  unfold sumDegSq sumDeg
  rw [← finSum_mul_left]
  apply finSum_le
  intro u
  have h0 := deg_nonneg G u
  have hu := hdeg u
  have : 0 ≤ (D - deg G u) * deg G u := Int.mul_nonneg (by omega) h0
  grind

/-- Case 2 degree-square bound (one-line Book proof via `x_u = D - deg(u) ≥ 0` and
    `∑ x_u^2 ≤ (∑ x_u)^2`): if `sumDeg G = (n - 1) * D + d0` and `∀ u, deg(u) ≤ D`, then
    `sumDegSq G ≤ (n - 1) * D^2 + d0^2`. -/
theorem sumDegSq_case2 {n : Nat} (G : SimpleGraph n) (D d0 : Int)
    (hdeg : ∀ u, deg G u ≤ D)
    (hsum : sumDeg G = ((n : Int) - 1) * D + d0) :
    sumDegSq G ≤ ((n : Int) - 1) * D * D + d0 * d0 := by
  let x : Fin n → Int := fun u => D - deg G u
  have hx : ∀ u, 0 ≤ x u := fun u => by dsimp [x]; have := hdeg u; omega
  have hsum_x : finSum x = D - d0 := by
    dsimp [x]
    rw [finSum_sub, finSum_const]
    change (n : Int) * D - sumDeg G = D - d0
    rw [hsum]
    grind
  have hsq_x : finSum (fun u => x u * x u) = (n : Int) * D * D - 2 * D * sumDeg G + sumDegSq G := by
    have hpt : ∀ u, x u * x u = D * D - 2 * D * deg G u + deg G u * deg G u := by
      intro u; dsimp [x]; grind
    rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_const, finSum_mul_left]
    change (n : Int) * (D * D) - 2 * D * sumDeg G + sumDegSq G
         = (n : Int) * D * D - 2 * D * sumDeg G + sumDegSq G
    grind
  have hineq := finSum_sq_le_sq_finSum hx
  rw [hsq_x, hsum_x, hsum] at hineq
  have halg :
      (n : Int) * D * D - 2 * D * (((n : Int) - 1) * D + d0) + sumDegSq G ≤ (D - d0) * (D - d0)
      → sumDegSq G ≤ ((n : Int) - 1) * D * D + d0 * d0 := by
    grind
  exact halg hineq

/-- **Exact Wedge-Count Identity:** `∑_{u ≠ v} c_G(u, v) = ∑_w d_w (d_w - 1)`. -/
theorem sum_commonNbrs_eq {n : Nat} (G : SimpleGraph n) :
    finSum (fun u => finSum (fun v => if u = v then 0 else commonNbrs G u v)) =
      sumDegSq G - sumDeg G := by
  -- First compute ∑_u ∑_v commonNbrs G u v = ∑_w d_w^2
  have hall : finSum (fun u => finSum (fun v => commonNbrs G u v)) = sumDegSq G := by
    unfold commonNbrs
    -- Swap outer sum over u with inner sum over w:
    have h1 : ∀ u, finSum (fun v => finSum (fun w => edgeInd G u w * edgeInd G v w)) =
        finSum (fun w => finSum (fun v => edgeInd G u w * edgeInd G v w)) :=
      fun u => finSum_swap _
    rw [finSum_congr h1, finSum_swap]
    unfold sumDegSq
    apply finSum_congr
    intro w
    have h2 : ∀ u, finSum (fun v => edgeInd G u w * edgeInd G v w) = edgeInd G w u * deg G w := by
      intro u
      rw [finSum_mul_left, edgeInd_symm G u w]
      congr 1
      unfold deg
      apply finSum_congr
      intro v; exact edgeInd_symm G v w
    rw [finSum_congr h2, finSum_mul_right]
    rfl
  -- Diagonal: commonNbrs G u u = deg G u (since edgeInd ∈ {0, 1})
  have hdiag : finSum (fun u => commonNbrs G u u) = sumDeg G := by
    unfold sumDeg commonNbrs deg
    apply finSum_congr
    intro u
    apply finSum_congr
    intro w
    unfold edgeInd
    cases G.adj u w <;> decide
  have hsp := finSum_diag_split (fun u v => commonNbrs G u v)
  rw [hall, hdiag] at hsp
  omega

/-- **Exact Pair-Product Identity:**
    `∑_{u ≠ v} (d_u - t_{uv})(d_v - t_{uv}) = (∑ d_u)^2 + ∑ d_u - 3 ∑ d_u^2`. -/
theorem sum_adj_deg_prod_eq {n : Nat} (G : SimpleGraph n) :
    finSum (fun u => finSum (fun v =>
        if u = v then 0 else (deg G u - edgeInd G u v) * (deg G v - edgeInd G u v))) =
      sumDeg G * sumDeg G + sumDeg G - 3 * sumDegSq G := by
  -- Step 1: ∑_{u ≠ v} d_u d_v = (∑ d_u)^2 - ∑ d_u^2
  have hdd : finSum (fun u => finSum (fun v => if u = v then 0 else deg G u * deg G v)) =
      sumDeg G * sumDeg G - sumDegSq G := by
    have h1 := finSum_diag_split (fun u v => deg G u * deg G v)
    rw [← finSum_mul_finSum] at h1
    change sumDeg G * sumDeg G = sumDegSq G + _ at h1
    omega
  -- Step 2: ∑_{u ≠ v} t_{uv} (d_u + d_v) = 2 ∑ d_u^2 (since t_{uu} = 0)
  have htd : finSum (fun u => finSum (fun v =>
      if u = v then 0 else edgeInd G u v * (deg G u + deg G v))) = 2 * sumDegSq G := by
    have hdrop : ∀ u v, (if u = v then (0 : Int) else edgeInd G u v * (deg G u + deg G v))
        = edgeInd G u v * deg G u + edgeInd G u v * deg G v := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp [edgeInd_diag]
      · simp [huv, Int.mul_add]
    have hsum1 : finSum (fun u => finSum (fun v => edgeInd G u v * deg G u)) = sumDegSq G := by
      unfold sumDegSq
      apply finSum_congr
      intro u
      rw [finSum_mul_right]
      rfl
    have hsum2 : finSum (fun u => finSum (fun v => edgeInd G u v * deg G v)) = sumDegSq G := by
      rw [finSum_swap]
      unfold sumDegSq
      apply finSum_congr
      intro v
      rw [finSum_mul_right]
      congr 1
      unfold deg
      apply finSum_congr
      intro u; exact edgeInd_symm G u v
    have hcomb : ∀ u, finSum (fun v =>
        if u = v then 0 else edgeInd G u v * (deg G u + deg G v)) =
        finSum (fun v => edgeInd G u v * deg G u) + finSum (fun v => edgeInd G u v * deg G v) := by
      intro u
      rw [← finSum_add]
      apply finSum_congr; intro v; exact hdrop u v
    rw [finSum_congr hcomb, finSum_add, hsum1, hsum2]
    omega
  -- Step 3: ∑_{u ≠ v} t_{uv}^2 = ∑ d_u
  have htt : finSum (fun u => finSum (fun v =>
      if u = v then 0 else edgeInd G u v * edgeInd G u v)) = sumDeg G := by
    unfold sumDeg deg
    apply finSum_congr
    intro u
    apply finSum_congr
    intro v
    by_cases huv : u = v
    · subst huv; simp [edgeInd_diag]
    · simp only [huv, ite_false]
      unfold edgeInd
      cases G.adj u v <;> decide
  -- Combine: (d_u - t)(d_v - t) = d_u d_v - t(d_u + d_v) + t^2
  have hexp : ∀ u, finSum (fun v =>
        if u = v then 0 else (deg G u - edgeInd G u v) * (deg G v - edgeInd G u v)) =
      finSum (fun v => if u = v then 0 else deg G u * deg G v)
      - finSum (fun v => if u = v then 0 else edgeInd G u v * (deg G u + deg G v))
      + finSum (fun v => if u = v then 0 else edgeInd G u v * edgeInd G u v) := by
    intro u
    rw [← finSum_sub, ← finSum_add]
    apply finSum_congr
    intro v
    by_cases huv : u = v <;> simp [huv]
    grind
  rw [finSum_congr hexp, finSum_add, finSum_sub, hdd, htd, htt]
  omega

/-- **END-TO-END LOCAL MASTER GRAPH THEOREM:**
    For EVERY odd `r ≥ 3`, EVERY even `k` with `r + 5 ≤ 2k` and `k ≤ r + 1`, and EVERY
    simple graph `G` on `r + 2` vertices with maximum degree `Δ(G) ≤ k - 1`,
    the exact cleared-denominator local excess `localExcessScaled(r, k, sumDeg G, sumDegSq G) ≤ 0`. -/
theorem local_master_graph_ineq {r k : Nat} (hcone : InCone r k)
    (G : SimpleGraph (r + 2)) (hdeg : ∀ u, deg G u ≤ (k : Int) - 1) :
    localExcessScaled (r : Int) (k : Int) (sumDeg G) (sumDegSq G) ≤ 0 := by
  have hint := inCone_to_int hcone
  rcases hcone with ⟨hodd, heven, hr3, hlo, hhi⟩
  have hsum_nonneg : 0 ≤ sumDeg G := by
    unfold sumDeg
    exact finSum_nonneg (fun u => deg_nonneg G u)
  have hpar := parity_obstruction hodd heven G hdeg
  by_cases hcase : sumDeg G ≤ ((r : Int) + 1) * ((k : Int) - 1)
  · have hS2 := sumDegSq_case1 G ((k : Int) - 1) hdeg
    exact localExcessScaled_case1_le_zero hint hsum_nonneg hcase hS2
  · let d0 : Int := sumDeg G - ((r : Int) + 1) * ((k : Int) - 1)
    have hd0_pos : 0 ≤ d0 := by dsimp [d0]; omega
    have hd0_top : d0 ≤ (k : Int) - 2 := by
      dsimp [d0]
      have : ((r : Int) + 2) * ((k : Int) - 1) - 1 - ((r : Int) + 1) * ((k : Int) - 1) = (k : Int) - 2 := by
        grind
      omega
    have hsum_eq : sumDeg G = (((r + 2 : Nat) : Int) - 1) * ((k : Int) - 1) + d0 := by
      dsimp [d0]
      push_cast
      grind
    have hS2 := sumDegSq_case2 G ((k : Int) - 1) d0 hdeg hsum_eq
    have hS2' : sumDegSq G ≤ ((r : Int) + 1) * ((k : Int) - 1) * ((k : Int) - 1) + d0 * d0 := by
      have : (((r + 2 : Nat) : Int) - 1) = (r : Int) + 1 := by push_cast; omega
      rw [this] at hS2
      exact hS2
    have hrewrite : sumDeg G = ((r : Int) + 1) * ((k : Int) - 1) + d0 := by
      dsimp [d0]; omega
    rw [hrewrite]
    exact localExcessScaled_case2_le_zero hint hd0_pos hd0_top hS2'

end TuranParityCone
