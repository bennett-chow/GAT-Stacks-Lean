/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeLimitSplit

/-! # Producer (SC) over a limit chart child and a row-level pseudolocality child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit along `L`, cone angle `θ ≥ 2π e^{-Y}`), 7240–7290
(Claim `Cl_x_pp_no_expansion`; line 7244 `ν_{x'ᵢ} → μ`, line 7275 the far limit point,
pseudolocality on `[T - 1, T]`); Bamler II (arXiv:2102.07055) Thm 9.31 (smooth convergence on
the regular part, point clause); Perelman's pseudolocality (Perelman 2002, 10.3).

`WeakBckwdsDevStaticConeFarFlatStatement` (SC) is split into

* **(SC-a)** `WeakBckwdsDevStaticConeFarChartCurvStatement`: the limit-level part. Far row points
  carry a chart `B(0, ρ) → M`, `Φ 0 = z`, that is `η`-controlled for every `g_s`,
  `s ∈ [T - 131, t]`, with `|Rm|(g_s) ≤ η` on its image at those times (smooth convergence to the
  flat cone away from the axis; only times `≤ t ≤ T - 1`, so no pseudolocality);
* **(SC-P)** `WeakBckwdsDevPseudolocalFlatBallStatement`: a row-level statement about one closed
  flow, no limits. A chart of large radius `r₀`, `η₀`-controlled with `|Rm| ≤ η₀` on its image
  over `[T - 131, t₀]`, `t₀ ∈ [T - 2, T - 1]`, gives `|Rm|(g_s) ≤ η` on `B_{s'}(z, ρ)` for all
  `s, s' ∈ [T - 131, T]` (pseudolocality from `t₀` plus distance distortion).

The closer `weakBckwdsDevStaticConeFarFlat_of_children` uses (SC-a) twice: with `(η, ρ)` for (a),
and with `(η₀, r₀)` from (SC-P) for (b); this is the refuter's route fix (1) of J144 (the
pseudolocality ball has radius `r₀ ≥ ε_P(n)⁻¹ max(1, 2ρ, η^{-1/2})`, so `A₀` grows with it).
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
/-- **Child (SC-a): far controlled charts with small curvature, times `≤ t`** (Bamler III,
lines 7186–7199, 7262–7283; Bamler II, Thm 9.31). For a row-maximal cone limit `L`, every `C`
and `η, ρ > 0` there is `A₀` such that for every `D'`, eventually along `L`, for every slice
`s₀ ∈ [T - 131, t]` and every row point `z` with `A₀ ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀} ≤ D'` and
`|yⱼ(s₀, z)| ≤ C`, there is a chart `Φ : B(0, ρ) → M`, `Φ 0 = z`, which for every
`s ∈ [T - 131, t]` is `η`-controlled for `g_s` and has `|Rm|(g_s) ≤ η` on `Φ(B(0, ρ))`.

*Why true.* Otherwise along a subsequence there are bad `(s₀ₖ, zₖ)`. Pass to a further
subsequence with `𝔽`-convergence on compact time intervals of `(-∞, 0)` to the static split cone
`ℛ = (C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ≥ 2π e^{-Y}` (lines 7186–7199), and `s₀ₖ - Tₖ → s₀∞ ∈ [-131, -1]`.
Do NOT pass from `W₁(ν_x, δ_{zₖ}) ≤ D'` to a limit of the `zₖ` directly (`GW₁` misses small mass;
J144 fix (2)): as in lines 7270–7277, pass the conjugate kernels `ν_{zₖ, s₀ₖ}` (bounded `W₁`
from `ν_x` at earlier times) to a limit measure, which is concentrated near a limit point
`z∞ ∈ ℛ_{s₀∞}` by the variance bound, and use the point clause of Bamler II Thm 9.31 to get
`zₖ → z∞` within the correspondence. Then `∫ d(z∞, ·) dν_{x∞; s₀∞} ≥ A₀`, `|y∞(z∞)| ≤ C` give
cone radius `r(z∞) ≥ A₀ - C - C''(n)`, so for `A₀ ≥ A₀(n, Y, C, ρ)` the static ball
`B(z∞, 2ρ + 1)` is Euclidean (injectivity radius `≥ r sin(min(θ, π)/2)`) and relatively compact
in `ℛ`. Smooth convergence on it, uniform over `[-131, -1]` (static worldlines; `t - T ≤ -1`),
makes `ψ_{k}(exp_{wₖ} ·)`, `wₖ = ψₖ⁻¹(zₖ)`, an `η`-controlled chart at all these times with
`|Rm| → 0` on its image. No pseudolocality is needed since `t ≤ T - 1`.

*Refute note.* Static flat rows `ℝⁿ`: `A₀ = 0`, `Φ = z + id`, `Rm ≡ 0`. This is (a) of (SC) plus
the curvature on the chart image at the same times. -/
def WeakBckwdsDevStaticConeFarChartCurvStatement : Prop :=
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
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
            Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ η

variable (E) in
/-- **Child (SC-P): pseudolocality from a large controlled chart** (Bamler III, lines 7278–7283;
Perelman 2002, 10.3, closed form `RicciFlow.Pseudolocality.closed_pseudolocality`). For
`η, ρ > 0` there are `r₀, η₀ > 0` such that for every closed flow `X` regular on `[T - 131, T]`,
every `t₀ ∈ [T - 2, T - 1]` and every chart `Φ : B(0, r₀) → M`, `Φ 0 = z`, which for every
`s ∈ [T - 131, t₀]` is `η₀`-controlled for `g_s` with `|Rm|(g_s) ≤ η₀` on `Φ(B(0, r₀))`:
`|Rm|(g_s) ≤ η` on `B_{s'}(z, ρ)` for all `s, s' ∈ [T - 131, T]`.

*Why true.* Take `η₀ ≤ min(η, 1/2)` small and `r₀` large. (i) Chart containment: since
`Φ*g_{s'} ≥ (1 - η₀)² δ` and `Φ` is a homeomorphism onto an open set, a `g_{s'}`-curve from `z`
leaving `Φ(B(0, r₀))` has length `≥ (1 - η₀) r₀`, so `B_{s'}(z, r) ⊆ Φ(B(0, r / (1 - η₀)))` for
`r < (1 - η₀) r₀`, `s' ≤ t₀`; and `Φ(B(0, r)) ⊆ B_{t₀}(z, (1 + η₀) r)`. (ii) Pseudolocality at
`t₀` with radius `r = r₀ / 4`: `|Rm| ≤ η₀ ≤ r⁻²` on `B_{t₀}(z, r)` and
`vol B_{t₀}(z, r) ≥ (1 - η₀)ⁿ (1 + η₀)⁻ⁿ ωₙ rⁿ ≥ (1 - δ_P) ωₙ rⁿ` give `|Rm| ≤ (ε_P r)⁻²` on
`B_τ(z, ε_P r)`, `τ ∈ [t₀, t₀ + (ε_P r)²] ⊇ [t₀, T]`. (iii) Distance distortion under
`|Ric| ≤ (n - 1)(ε_P r)⁻²` over time `≤ 2` (continuity bootstrap) keeps all balls
`B_τ(z, 3ρ)`, `τ ∈ [t₀, T]`, and `B_{t₀}(z, 3ρ)` inside one another up to factor `2` and inside
`B_τ(z, ε_P r) ∩ Φ(B(0, r₀))`. So for `r₀ ≥ 4 ε_P(n)⁻¹ max(1, 4ρ, η^{-1/2})` every case
`s, s' ≶ t₀` lands in a region where `|Rm|(g_s) ≤ η`.

*Refute note.* Static flat `ℝⁿ` (or a flat torus of large injectivity radius): `Rm ≡ 0`. Without
`|Rm| ≤ η₀` on the image the volume condition alone needs Perelman 10.1 (bound `α/(t - t₀)`), so
the curvature hypothesis is kept. -/
def WeakBckwdsDevPseudolocalFlatBallStatement : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ r₀ η₀ : ℝ, 0 < r₀ ∧ 0 < η₀ ∧
  ∀ X : ClosedUnitRicciSource.{u} E, Icc (X.time - 131) X.time ⊆ X.domain.regular →
  ∀ t₀ ∈ Icc (X.time - 2) (X.time - 1), ∀ z : X.data.M,
  ∀ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
    Φ.source = Metric.ball 0 r₀ → Φ 0 = (z : ModelChanged E X.data.M) →
    (∀ s ∈ Icc (X.time - 131) t₀, WideSlabChartControlled X s η₀ Φ ∧
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀,
        Real.sqrt (normSq0S (X.data.S.base.metric s) (Φ v) 4
          (X.data.S.base.rm04 s (Φ v))) ≤ η₀) →
    ∀ s ∈ Icc (X.time - 131) X.time, ∀ s' ∈ Icc (X.time - 131) X.time, ∀ w : X.data.M,
      weakBckwdsDevDist X s' z w < ρ →
      Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ η

/-! ## The closer -/

/-- **(SC) from (SC-a) and (SC-P).** (a) is (SC-a) at `(η, ρ)`; (b) is (SC-P) applied to the
chart of (SC-a) at `(η₀, r₀)`, `t₀ = t`; `A₀` is the larger of the two thresholds. -/
theorem weakBckwdsDevStaticConeFarFlat_of_children
    (hA : WeakBckwdsDevStaticConeFarChartCurvStatement.{u} E)
    (hP : WeakBckwdsDevPseudolocalFlatBallStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨r₀, η₀, hr₀, hη₀, hPX⟩ := hP η hη ρ hρ
  obtain ⟨A₁, h₁⟩ := hA n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₂, h₂⟩ := hA n hdim h2n Y X D ε y U ψ hrows t ht L hL C η₀ hη₀ r₀ hr₀
  refine ⟨max A₁ A₂, fun D' => ?_⟩
  filter_upwards [h₁ D', h₂ D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk₁ hk₂ hwin s₀ hs₀ z hlo hup hy
  obtain ⟨Φ, hsrc, h0, hctl⟩ := hk₁ s₀ hs₀ z (le_trans (le_max_left _ _) hlo) hup hy
  obtain ⟨Φ', hsrc', h0', hctl'⟩ := hk₂ s₀ hs₀ z (le_trans (le_max_right _ _) hlo) hup hy
  have hts := ht (L.subsequence k)
  have hreg : Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time ⊆
      (X (L.subsequence k)).domain.regular := fun s hs =>
    hrows.regular _ ⟨by linarith [hrows.kernel_start (L.subsequence k), hs.1], hs.2⟩
  exact ⟨⟨Φ, hsrc, h0, fun s hs => (hctl s hs).1⟩,
    hPX (X (L.subsequence k)) hreg (t (L.subsequence k))
      ⟨by linarith [hts.2], by linarith [hts.1]⟩ z Φ' hsrc' h0' hctl'⟩

end RicciFlow.Bamler.Structure
