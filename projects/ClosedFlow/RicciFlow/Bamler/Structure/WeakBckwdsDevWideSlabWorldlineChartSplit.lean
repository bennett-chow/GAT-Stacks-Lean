/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreFlatSplit
import RicciFlow.Bamler.Structure.Box210BoundsSmooth
import RicciFlow.Bamler.Structure.ConeLimitRowAdapter
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # (WC) of (F): one controlled chart along the static worldline of `z'∞`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7244 (`ν_{x'ᵢ} → μ`), 7262–7283 (Claim
`Cl_x_pp_no_expansion`: the point `z'∞` far from the axis and its Euclidean ball).

Target: `WeakBckwdsDevWideSlabWorldlineChartStatement` (WC,
`WeakBckwdsDevWideSlabCentreFlatSplit.lean`). Closed here
(`weakBckwdsDevWideSlabWorldlineChart_of_children`) over two open children and one proved piece:

* **(WC1)** `WeakBckwdsDevWideSlabWorldlinePointStatement` (open): a row point `zₖ` at time
  `T - 125` with `∫ d(zₖ, ·) dν_{x'} ≤ C₁`, far from the basepoint kernel
  (`∫ d(zₖ, ·) dν_x ≥ A/2 - C₁`), not too far (`≤ R + C₁`) and with bounded splitting
  coordinates (`|yⱼ(zₖ)| ≤ C₁`);
* **(WC2)** `WeakBckwdsDevWideSlabFarChartStatement` (open): every row point in that far
  region (far threshold `A₀(C, η, ρ)`) carries a chart `B(0, ρ) → M` centred at it which is
  `η`-controlled for every `g_{T-τ}`, `τ ∈ [120, 130]`;
* **(WC3)** `weakBckwdsDevWideSlabScalarLower` (proved): `R(g_{T-τ}) ≥ -η` everywhere on the row
  for `τ ∈ [120, 130]`, eventually, from `R ≥ -n/(2c)` with past room `c ≥ Dᵢ - 130 → ∞`
  (`scalar_ge_of_past_room`, Bamler I `Lem_lower_scal`).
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

/-! ## The children -/

variable (E) in
/-- **Child (WC1): the worldline point** (Bamler III, lines 7244, 7262–7277). For a row-maximal
cone limit `L` there are `C₁, A₁` such that for `A ≥ A₁` and far points `x'ᵢ` (as in (S1)),
eventually along `L` there is a row point `z` with, at time `T - 125`,
`∫ d(z, ·) dν_{x'} ≤ C₁`, `A/2 - C₁ ≤ ∫ d(z, ·) dν_x ≤ R + C₁` (`x` the basepoint) and
`|yⱼ(z)| ≤ C₁` for every splitting coordinate.

*Why true.* Per-index existential with universal constants, so the sub-subsequence argument
applies. Along a further subsequence the rows `𝔽`-converge on `[T - 131, T - 119]` to the static
split cone `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` (lines 7186–7199, a static limit: every time is time-wise)
and `ν_{x'ᵢ} → μ` (line 7244). Line 7275 gives `z'∞ ∈ ℛ_{t*}` with
`W₁(ν_{x∞; t*}, δ_{z'∞}) ≥ A/2`, `Var(μ_{t*}, δ_{z'∞}) ≤ C`, `|y∞(z'∞)|² ≤ C`; its static
worldline keeps its cone coordinates, so at time `-125` its distance to the axis is
`≥ A/2 - C'` and `∫ d(z'∞, ·) dμ_{-125} ≤ √(C + 250 n)` (`Δ d² ≤ 2n` on a cone of angle
`≤ 2π`); also `∫ r dν_{x∞; -125} ≤ C''(n)`. Take `zₖ = ψₖ(z'∞(-125))`; `W₁`-convergence at
`-125` and smooth convergence of `y` near `z'∞` give the first, second and fourth bounds with
`C₁ = C + C' + C'' + √(C + 250 n) + 1`. The upper bound is row-level: by `W₁`-monotonicity
`d_{W₁}^{g_{T-125}}(ν_x, ν_{x'}) ≤ d_T(x, x') ≤ R`, and the triangle inequality.

*Refute note.* Static flat rows `ℝⁿ` (`y` linear, `x'` at distance `A` in the first factor):
`z = x'` gives `∫ d(x', ·) dν_{x'} ≤ √(250 n)`, `∫ d(x', ·) dν_x ∈ [A - √(250 n), A + √(250 n)]`. -/
def WeakBckwdsDevWideSlabWorldlinePointStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₁ A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop, ∃ z : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
        ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
          (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
          ((X (L.subsequence k)).time - 125))) ≤ C₁ ∧
      A / 2 - C₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint ((X (L.subsequence k)).time - 125))) ∧
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint ((X (L.subsequence k)).time - 125))) ≤
        R + C₁ ∧
      ∀ j, |y (L.subsequence k) j ((X (L.subsequence k)).time - 125) z| ≤ C₁

variable (E) in
/-- **Child (WC2): controlled charts in the far region** (Bamler III, lines 7186–7199 and
7279–7283; Bamler II smooth convergence on the regular part, Thm 9.31). For a row-maximal cone
limit `L`, every `C` and `η, ρ > 0` there is `A₀` such that for every `D'`, eventually along
`L`, every row point `z` with, at time `T - 125`, `A₀ ≤ ∫ d(z, ·) dν_x ≤ D'` (`x` the
basepoint) and `|yⱼ(z)| ≤ C` carries a chart `Φ : B(0, ρ) → M`, `Φ 0 = z`, which is
`η`-controlled for `g_{T-τ}` at every `τ ∈ [120, 130]`.

*Why true.* Otherwise, along a subsequence there are bad points `zₖ`; pass to a further
subsequence with `𝔽`-convergence on `[T - 131, T - 119]` to the static split cone
`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` (lines 7186–7199). As `W₁(ν_x, δ_{zₖ}) ≤ D'` and conjugate heat kernels
of noncollapsed rows put mass `≥ c(D', r) > 0` on `r`-balls about such points, `zₖ → z∞` in
`𝒳_{-125}` within the correspondence (static limit: `-125` is time-wise). Then
`W₁(ν_{x∞; -125}, δ_{z∞}) ≥ A₀` and `|y∞(z∞)| ≤ C`, so the cone radius of `z∞` is
`≥ A₀ - C - C''(n)`; the link circle has length `2π e^{W∞} ≥ 2π e^{-Y}`, so for
`A₀ ≥ A₀(n, Y, C, ρ)` the ball `B(z∞, ρ + 2)` is Euclidean, relatively compact in `ℛ` and the
same for all times (static worldlines). Smooth convergence on that compact set, uniformly over
`[-130, -120]`, with `ψₖ^* ∂_t → ∂_𝔱` (so `ψ_{k, t}` agrees with `ψ_{k, -125}` up to `o(1)` in
`C¹`), makes `Φₖ(v) = ψ_{k, -125}(exp_{wₖ} v)` `η`-controlled for all `g_{T-τ}`, where
`ψ_{k, -125}(wₖ) = zₖ`, `wₖ → z∞` — contradicting badness.

*Refute note.* Static flat rows `ℝⁿ`: `Φ = z + id` works for all `z`, `A₀ = 0`. -/
def WeakBckwdsDevWideSlabFarChartStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop, ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint ((X (L.subsequence k)).time - 125))) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint ((X (L.subsequence k)).time - 125))) ≤ D' →
      (∀ j, |y (L.subsequence k) j ((X (L.subsequence k)).time - 125) z| ≤ C) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ τ ∈ Icc (120 : ℝ) 130,
          WideSlabChartControlled (X (L.subsequence k)) ((X (L.subsequence k)).time - τ) η Φ

/-! ## (WC3): the scalar lower bound, proved -/

/-- The scalar curvature is unchanged by the model change. -/
private theorem metricScalarAt_modelChanged' {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : ModelChanged E M) :
    metricScalarAt (modelChangedMetric g) p = metricScalarAt g (p : M) := by
  rw [modelChangedMetric, Diffeomorph.pullbackMetricCross_eq_localPullMetric]
  exact metricScalarAt_localPull g _ (modelChangeDiffeomorph E M).isLocalDiffeomorph p

/-- **(WC3) The scalar lower bound on the wide slab** (Bamler I, `Lem_lower_scal`). Under the
row hypotheses, for every `η > 0`, eventually `R(g_{T-τ}) ≥ -η` on the whole row for every
`τ ∈ [120, 130]`: the flow is a Ricci flow on the regular kernel slab
`[kernelStart, T] ⊇ [T - Dᵢ, T]`, so the past room at `T - τ` is `≥ Dᵢ - 130 → ∞`. -/
theorem weakBckwdsDevWideSlabScalarLower {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {D ε : ℕ → ℝ} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (hrows : WeakBckwdsRowHyps n Y X D ε y U ψ) (hn : 0 < Module.finrank ℝ E)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ τ ∈ Icc (120 : ℝ) 130, ∀ p : (X i).data.M,
      -η ≤ metricScalarAt ((X i).data.S.base.metric ((X i).time - τ)) p := by
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  set m : ℝ := (Module.finrank ℝ E : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  filter_upwards [hrows.window_tendsto.eventually_ge_atTop (131 + m / (2 * η))] with i hi τ hτ p
  have hks := hrows.kernel_start i
  have hq : 0 ≤ m / (2 * η) := by positivity
  set c : ℝ := (X i).time - τ - (X i).kernelStart with hc
  have hc1 : m / (2 * η) ≤ c := by linarith [hτ.2]
  have hcpos : 0 < c := by linarith [hτ.2]
  have hflow := (X i).isRicciFlowOn_kernelSlab ⟨by linarith, hrows.regular i⟩
  have h := scalar_ge_of_past_room hflow hcpos (a := (X i).kernelStart)
    (s := (X i).time - τ) (by linarith [hc])
    (fun r hr => ⟨hr.1, by linarith [hr.2, hτ.1]⟩) p
  have hkey : m / (2 * c) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hc1
    nlinarith
  rw [neg_div] at h
  linarith

/-! ## (WC) over the children -/

/-- **(WC) over (WC1) and (WC2)**, with (WC3) proved. `C₁` from (WC1); given `η, ρ`, `A₀` from
(WC2) at `C = C₁`, and the threshold `max A₁ (2 (A₀ + C₁))`; the far window is
`[A/2 - C₁, R + C₁]`. -/
theorem weakBckwdsDevWideSlabWorldlineChart_of_children
    (hWC1 : WeakBckwdsDevWideSlabWorldlinePointStatement.{u} E)
    (hWC2 : WeakBckwdsDevWideSlabFarChartStatement.{u} E) :
    WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₁, A₁, h1⟩ := hWC1 n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨C₁, fun η hη ρ hρ => ?_⟩
  obtain ⟨A₀, h2⟩ := hWC2 n hdim h2n Y X D ε y U ψ hrows t ht L hL C₁ η hη ρ hρ
  refine ⟨max A₁ (2 * (A₀ + C₁)), fun A hA R x' hx' => ?_⟩
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : 2 * (A₀ + C₁) ≤ A := le_trans (le_max_right _ _) hA
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  filter_upwards [h1 A hA1 R x' hx', h2 (R + C₁),
    L.strictMono.tendsto_atTop.eventually (weakBckwdsDevWideSlabScalarLower hrows hn η hη)]
    with k hk1 hk2 hk3
  obtain ⟨z, hzint, hfar, hup, hy⟩ := hk1
  obtain ⟨Φ, hsrc, h0, hctl⟩ := hk2 z (by linarith) hup hy
  refine ⟨z, hzint, Φ, hsrc, h0, fun τ hτ => ⟨hctl τ hτ, fun w _ => ?_⟩⟩
  rw [metricScalarAt_modelChanged']
  exact hk3 τ hτ _

end RicciFlow.Bamler.Structure
