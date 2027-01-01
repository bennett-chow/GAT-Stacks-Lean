/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabWorldlineChartSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreDriftProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarKernelMassBallSplit

/-! # Two producers from the static flat cone limit for four `hDevWA` leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7169–7199 (static split cone limit along `L`), 7244 (`ν_{x'ᵢ} → μ`), 7262–7288 (Claim
`Cl_x_pp_no_expansion`); Bamler II (arXiv:2102.07055) Thm 9.31 (smooth convergence on the
regular part); Perelman's pseudolocality for the last unit of time.

Two producers, stated at the row level along `L`:

* **(SC)** `WeakBckwdsDevStaticConeFarFlatStatement`: far smooth flat convergence. Row points far
  from the axis, measured at any slice `s₀ ∈ [T - 131, t]` through the basepoint proxy
  `∫ d_{s₀}(z, ·) dν_{x, T; s₀} ∈ [A₀, D']` with `|yⱼ(z)| ≤ C`, carry an `η`-controlled chart
  `B(0, ρ)` for every `g_s`, `s ∈ [T - 131, t]`, and `|Rm| ≤ η` on every `B_{s'}(z, ρ)` at every
  time in `[T - 131, T]`;
* **(FX)** `WeakBckwdsDevStaticConeFarKernelStatement`: far kernel persistence. Row points within
  `W₁`-distance `C` of `ν_{x', T; s₀}` (`x'` far as in (S1)), `s₀ ∈ [T - 131, t]`, are at
  distance `≥ A/2 - B` and `≤ R + B` from `ν_{x, T; s₀}` and have `|yⱼ| ≤ B`.

Discharged here from the producers by glue, with the `H_n`-centre tools of J85/J89:

* (WC1) `WeakBckwdsDevWideSlabWorldlinePointStatement` from (FX);
* (WC2) `WeakBckwdsDevWideSlabFarChartStatement` from (SC);
* (D-K) `WeakBckwdsDevWideSlabCentreCurvStatement` from (SC) and (FX);
* (K1-a) `WeakBckwdsDevFarKernelFlatBallStatement` from (SC) and (FX).

*Sanity for `n = 2, 3`.* For `n = 2` there are no splitting coordinates (`Fin 0`), the limit is
the flat cone `C(S¹_θ)`, `θ ≥ 2π e^{-Y}`, and "far from the axis" is "far from the tip"; for
`n = 3` the limit is `C(S¹_θ) × ℝ` and the coordinate `y` bounds the position along the line,
so the basepoint proxy with `|y| ≤ C` again forces distance from the axis. In both cases the
static flat rows `ℝⁿ` satisfy (SC) with `A₀ = 0`, `Φ = z + id`, and (FX) with `B` of order
`√(131 n) + C` (kernels move by their Gaussian width only).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The producers -/

variable (E) in
/-- **Producer (SC): far smooth flat convergence along `L`** (Bamler III, lines 7186–7199 and
7278–7283; Bamler II, Thm 9.31; pseudolocality). For a row-maximal cone limit `L`, every `C` and
`η, ρ > 0` there is `A₀` such that for every `D'`, eventually along `L`, for every slice
`s₀ ∈ [T - 131, t]` and every row point `z` with `A₀ ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀} ≤ D'`
(`x` the basepoint) and `|yⱼ(s₀, z)| ≤ C`:
(a) there is a chart `Φ : B(0, ρ) → M`, `Φ 0 = z`, `η`-controlled for every `g_s`,
`s ∈ [T - 131, t]`;
(b) `|Rm|(g_s) ≤ η` on `B_{s'}(z, ρ)` for all `s, s' ∈ [T - 131, T]`.

*Why true.* Otherwise along a subsequence there are bad `(s₀ₖ, zₖ)`. Pass to a further
subsequence with `𝔽`-convergence on compact time intervals of `(-∞, 0)` to the static split cone
`ℛ = (C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ = 2π e^{W∞} ≥ 2π e^{-Y}` (lines 7186–7199, every time is
time-wise), with `s₀ₖ - Tₖ → s₀∞ ∈ [-131, -1]`. As `W₁(ν_x, δ_{zₖ}) ≤ D'`, `zₖ → z∞` within
the correspondence; `∫ d(z∞, ·) dν_{x∞; s₀∞} ≥ A₀` and `|y∞(z∞)| ≤ C` give cone radius
`r(z∞) ≥ A₀ - C - C''(n)` (`∫ r dν_{x∞; s} ≤ C''(n)` for `s ∈ [-131, 0)`), so for
`A₀ ≥ A₀(n, Y, C, ρ, η)` the static ball `B(z∞, 10 ρ + 10)` is Euclidean (injectivity radius
`≥ r sin(min(θ, π)/2)` on the cone) and relatively compact in `ℛ`. (a): smooth convergence on it,
uniform over `[-131, -1]`, with `ψₖ^* ∂_t → ∂_𝔱`, makes `ψ_{k, s₀}(exp_{wₖ} ·)` `η`-controlled
at all those times (as in (WC2)). (b): for `s ≤ T - 1` the same smooth convergence; on
`[T - 1, T]` Perelman's pseudolocality from the almost-Euclidean ball `B_{T-1}(zₖ, 10ρ + 10)` gives
`|Rm| ≤ η`, and the resulting distance distortion puts `B_{s'}(zₖ, ρ)` inside that ball.

*Refute note.* Static flat rows `ℝⁿ`: `A₀ = 0`, `Φ = z + id`, `Rm ≡ 0`. Without `D'` it fails
(closed rows carry curvature far away); without `|y| ≤ C` it fails for `n ≥ 3` (points far
along the axis). -/
def WeakBckwdsDevStaticConeFarFlatStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      (∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ) ∧
      ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time,
      ∀ s' ∈ Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time,
      ∀ w : (X (L.subsequence k)).data.M,
        weakBckwdsDevDist (X (L.subsequence k)) s' z w < ρ →
        Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) w 4
          ((X (L.subsequence k)).data.S.base.rm04 s w)) ≤ η

variable (E) in
/-- **Producer (FX): far kernels stay far across the slab** (Bamler III, lines 7244,
7262–7281). For a row-maximal cone limit `L` and every `C` there are `B, A₁` such that for
`A ≥ A₁`, `R` and far points `x'ᵢ` (as in (S1)), eventually along `L`, for every slice
`s₀ ∈ [T - 131, t]` and every row point `z` with `∫ d_{s₀}(z, ·) dν_{x', T; s₀} ≤ C`:
`A/2 - B ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀} ≤ R + B` and `|yⱼ(s₀, z)| ≤ B`.

*Why true.* Sub-subsequence argument (`B, A₁` do not depend on the subsequence). Along a further
subsequence the rows converge to the static cone `ℛ` and `ν_{x'ᵢ} → μ` (line 7244); line 7275
gives `z'∞` with `W₁(ν_{x∞; t*}, δ_{z'∞}) ≥ A/2`, `Var(μ_{t*}, δ_{z'∞}) ≤ C₀`,
`|y∞(z'∞)|² ≤ C₀` (`C₀` universal), hence cone radius `r(z'∞) ≥ A/2 - C₀'`. Static flow and
`Δ d² ≤ 2n` on the cone (angle `≤ 2π`) give `∫ d(z'∞, ·) dμ_{s} ≤ √(C₀ + 262 n)` for
`s ∈ [-131, t*]`, so a limit `z∞` of the `zₖ` lies within `C + √(C₀ + 262 n)` of `z'∞`, has
`|y∞| ≤ B` and `∫ d(z∞, ·) dν_{x∞; s} ≥ r(z∞) - C''(n) ≥ A/2 - B`; for `A ≥ A₁` this region is
in the flat regular part, where `y` and the distances converge. The upper bound is row level:
`W₁`-monotonicity gives `d_{W₁}^{g_{s₀}}(ν_x, ν_{x'}) ≤ d_T(x, x') ≤ R`, plus the triangle
inequality.

*Refute note.* Static flat rows `ℝⁿ` with `x'` at distance `A` along the first factor and `y`
linear: `z` with `∫ |z - ·| dν_{x'} ≤ C` lies within `C + √(262 n)` of `x'`, so `B = C + √(262 n)`
works. -/
def WeakBckwdsDevStaticConeFarKernelStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) s₀)) ≤ C →
      A / 2 - B ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ∧
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ R + B ∧
      ∀ j, |y (L.subsequence k) j s₀ z| ≤ B

/-! ## Row-level helper -/

/-- An `H_n`-centre `z` of `ν_{x, T; s}` has `∫ d_s(z, ·) dν_{x, T; s} ≤ √(H_n (T - s))`. -/
private theorem integral_self_le_of_isHnCenter (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (has : X.kernelStart ≤ s) {x z : X.data.M}
    (hz : IsHnCenter X.data.S.base.metric X.kernel x X.time s z) :
    ∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) := by
  have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter X has (c := z) hz
  have h0 : weakBckwdsDevDist X s z z = 0 := by
    simp only [weakBckwdsDevDist, riemannianEDistOf_self, ENNReal.toReal_zero]
  rwa [h0, zero_add] at h1

/-! ## The four leaves -/

/-- **(WC2) from (SC)** at the slice `s₀ = T - 125`, charts read at `T - τ`, `τ ∈ [120, 130]`. -/
theorem weakBckwdsDevWideSlabFarChart_of_staticCone
    (hSC : WeakBckwdsDevStaticConeFarFlatStatement.{u} E) :
    WeakBckwdsDevWideSlabFarChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₀, h⟩ := hSC n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  refine ⟨A₀, fun D' => ?_⟩
  filter_upwards [h D'] with k hk z hlo hup hy
  have hts := ht (L.subsequence k)
  obtain ⟨⟨Φ, hsrc, h0, hctl⟩, -⟩ := hk ((X (L.subsequence k)).time - 125)
    ⟨by linarith, by linarith [hts.2]⟩ z hlo hup hy
  exact ⟨Φ, hsrc, h0, fun τ hτ => hctl _ ⟨by linarith [hτ.2], by linarith [hτ.1, hts.2]⟩⟩

/-- **(WC1) from (FX)**: `z` an `H_n`-centre of `ν_{x', T; T - 125}`, `C = √(125 H_n)`,
`C₁ = max B C`. -/
theorem weakBckwdsDevWideSlabWorldlinePoint_of_staticCone
    (hFX : WeakBckwdsDevStaticConeFarKernelStatement.{u} E) :
    WeakBckwdsDevWideSlabWorldlinePointStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  set C : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 125) with hC
  obtain ⟨B, A₁, h⟩ := hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  refine ⟨max B C, A₁, fun A hA R x' hx' => ?_⟩
  filter_upwards [h A hA R x' hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin
  have has : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 125 := by
    linarith [hrows.kernel_start (L.subsequence k)]
  obtain ⟨z, hz⟩ := (X (L.subsequence k)).exists_isHnCenter_of_regular hn
    (hrows.regular (L.subsequence k)) has (by linarith) (x' (L.subsequence k))
  have hzC := integral_self_le_of_isHnCenter (X (L.subsequence k)) has hz
  rw [show (X (L.subsequence k)).time - ((X (L.subsequence k)).time - 125) = 125 by ring]
    at hzC
  have hts := ht (L.subsequence k)
  obtain ⟨hlo, hup, hy⟩ := hk ((X (L.subsequence k)).time - 125)
    ⟨by linarith, by linarith [hts.2]⟩ z hzC
  have hB : B ≤ max B C := le_max_left _ _
  exact ⟨z, hzC.trans (le_max_right _ _), by linarith, by linarith,
    fun j => (hy j).trans hB⟩

/-- **(D-K) from (SC) and (FX)**: at the slice `T - 125`, (FX) with `C = √(125 H_n)` puts the
centre `cᵢ` in the far window `[A/2 - B, R + B]` with `|y| ≤ B`; (SC) with `C = B`, `η = 1`,
`ρ = r` and `D' = R + B` gives the curvature on `B_s(cᵢ, r)`, `s ∈ [T - 130, T - 120]`. -/
theorem weakBckwdsDevWideSlabCentreCurv_of_staticCone
    (hSC : WeakBckwdsDevStaticConeFarFlatStatement.{u} E)
    (hFX : WeakBckwdsDevStaticConeFarKernelStatement.{u} E) :
    WeakBckwdsDevWideSlabCentreCurvStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL r hr
  set C : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 125) with hC
  obtain ⟨B, A₁, hF⟩ := hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨A₀, hS⟩ := hSC n hdim h2n Y X D ε y U ψ hrows t ht L hL B 1 one_pos r hr
  refine ⟨max A₁ (2 * (A₀ + B)), fun A hA R x' hx' c hc => ?_⟩
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : 2 * (A₀ + B) ≤ A := le_trans (le_max_right _ _) hA
  filter_upwards [hF A hA1 R x' hx', hS (R + B), L.strictMono.tendsto_atTop.eventually hc,
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hsc hck hwin s hs w hw
  have has : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 125 := by
    linarith [hrows.kernel_start (L.subsequence k)]
  have hcC := integral_self_le_of_isHnCenter (X (L.subsequence k)) has hck
  rw [show (X (L.subsequence k)).time - ((X (L.subsequence k)).time - 125) = 125 by ring]
    at hcC
  have hts := ht (L.subsequence k)
  have hs₀ : (X (L.subsequence k)).time - 125 ∈
      Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)) :=
    ⟨by linarith, by linarith [hts.2]⟩
  obtain ⟨hlo, hup, hy⟩ := hk _ hs₀ (c (L.subsequence k)) hcC
  obtain ⟨-, hcurv⟩ := hsc _ hs₀ (c (L.subsequence k)) (by linarith) hup hy
  have hsI : s ∈ Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcn : RicciFlow.Pseudolocality.curvatureNorm
      ((X (L.subsequence k)).data.S.base.metric s) w =
        Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) w 4
          ((X (L.subsequence k)).data.S.base.rm04 s w)) := by
    simp only [RicciFlow.Pseudolocality.curvatureNorm, SolutionFamily.rm04, metricRm04_apply]
  rw [hcn]
  exact hcurv s hsI s hsI w (ENNReal.toReal_lt_of_lt_ofReal hw)

/-- **(K1-a) from (SC) and (FX)**: `z` an `H_n`-centre of `ν_{x', T; t}`; the mass on
`B_t(z, A'/4)` is `≥ 1 - 2 H_n / (A'/4)² ≥ 4/5` for `A' ≥ 160 H_n + 1`; (FX) with
`C = √(2 H_n)` and (SC) with `C = B`, `η = 1`, `ρ = A'`, `D' = R + B` at the slice `s₀ = t` give
the curvature on `B_t(z, A') × [t, T]`. -/
theorem weakBckwdsDevFarKernelFlatBall_of_staticCone
    (hSC : WeakBckwdsDevStaticConeFarFlatStatement.{u} E)
    (hFX : WeakBckwdsDevStaticConeFarKernelStatement.{u} E) :
    WeakBckwdsDevFarKernelFlatBallStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  set H : ℝ := Hn (Module.finrank ℝ E) with hH
  have hH0 : 0 < H := Hn_pos _
  obtain ⟨B, A₁, hF⟩ := hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL (Real.sqrt (H * 2))
  refine ⟨160 * H + 1, fun A' hA' => ?_⟩
  have hA'1 : 1 ≤ A' := by linarith
  obtain ⟨A₀, hS⟩ := hSC n hdim h2n Y X D ε y U ψ hrows t ht L hL B 1 one_pos A' (by linarith)
  refine ⟨max A₁ (2 * (A₀ + B)), fun A hA R x' hx' => ?_⟩
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : 2 * (A₀ + B) ≤ A := le_trans (le_max_right _ _) hA
  filter_upwards [hF A hA1 R x' hx', hS (R + B),
    L.strictMono.tendsto_atTop.eventually (hrows.eventually_slice ht)] with k hk hsc hsl
  obtain ⟨z, hz⟩ := (X (L.subsequence k)).exists_isHnCenter_of_regular hn
    (hrows.regular (L.subsequence k)) hsl.1 hsl.2 (x' (L.subsequence k))
  have hts := ht (L.subsequence k)
  have hzC := (integral_self_le_of_isHnCenter (X (L.subsequence k)) hsl.1 hz).trans
    (Real.sqrt_le_sqrt (show H * ((X (L.subsequence k)).time - t (L.subsequence k)) ≤ H * 2 by
      nlinarith [hts.2]))
  have hs₀ : t (L.subsequence k) ∈
      Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)) :=
    ⟨by linarith [hts.2], le_rfl⟩
  obtain ⟨hlo, hup, hy⟩ := hk _ hs₀ z hzC
  obtain ⟨-, hcurv⟩ := hsc _ hs₀ z (by linarith) hup hy
  refine ⟨z, ?_, fun s hs w hw => hcurv s ⟨by linarith [hs.1, hts.2], hs.2⟩ _
    ⟨by linarith [hts.2], by linarith [hts.1]⟩ w hw⟩
  have hm := hz.one_sub_variance_div_le_ball_mass (X (L.subsequence k)).isKernel hsl.1 le_rfl
    (r := A' / 4) (by positivity)
  have hsub : riemannianBallOf ((X (L.subsequence k)).data.S.base.metric (t (L.subsequence k)))
      z (A' / 4) ⊆ {w | weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) z w <
        A' / 4} := fun w hw => ENNReal.toReal_lt_of_lt_ofReal hw
  have := (X (L.subsequence k)).isKernel.isProbabilityMeasure_conjugate hsl.1 hsl.2 le_rfl
    (x' (L.subsequence k))
  have hle := measureReal_mono (μ := conjugateKernelMeasure
    (X (L.subsequence k)).data.S.base.metric (X (L.subsequence k)).kernel
    (X (L.subsequence k)).time (x' (L.subsequence k)) (t (L.subsequence k))) hsub
  have hfrac : H * ((X (L.subsequence k)).time - t (L.subsequence k)) / (A' / 4) ^ 2 ≤
      1 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hts.2]
  linarith

end RicciFlow.Bamler.Structure
