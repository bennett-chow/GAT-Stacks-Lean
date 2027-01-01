/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.NormalizedScalarDefect
import RicciFlow.CheegerJiangNaber.Sharp.HeatPotentialBounds
import RicciFlow.CheegerJiangNaber.Sharp.HeatSliceAverage

/-! The normalized preliminary heat potential and its actual two energy bounds.
The triple-ball Poincare convention uses an explicit radius-12 sqrt(s) buffer
for the radius-4 sqrt(s) normalization ball. No Poisson equation is asserted. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Integral.Measure Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized heat potential, using the source's quarter-mean
correction on B_(4 sqrt(s)). -/
def normalizedHeatPotential (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (s : ℝ) (x : M) : M → ℝ :=
  normalizedPotential (heatPotential n ρ s x)
    (∫ y, squaredDistanceDefect g (heatPotential n ρ s x) y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (4 * Real.sqrt s)])

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- The normalized heat potential is an actual smooth function at positive time. -/
theorem PositiveHeatKernel.normalizedHeatPotential_smooth (K : PositiveHeatKernel g)
    (n : ℕ) {s : ℝ} (hs : 0 < s) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (normalizedHeatPotential g n K.density s x) := by
  apply normalizedPotential_smooth
  unfold heatPotential
  exact contMDiff_const.mul (K.heatLogDensity_smooth n hs x)

/-- On the normalization ball, the mean-corrected heat potential has scalar
defect of order s² times its full energy on the explicit triple-radius buffer. -/
theorem PositiveHeatKernel.normalizedHeatPotential_scalarDefect_le
    (K : PositiveHeatKernel g) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {δ s C η : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) (hC : 0 ≤ C) (hscale : δ * (4 * Real.sqrt s) ≤ 1)
    (x : M) (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hlog : ∀ y ∈ riemannianBallOf g x (12 * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C s x y)
    (henergy : (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ
      (heatPotential (Module.finrank ℝ E) K.density s x) y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (12 * Real.sqrt s)]) ≤ η) :
    (∫ y, (squaredDistanceDefect g
      (normalizedHeatPotential g (Module.finrank ℝ E) K.density s x) y) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (4 * Real.sqrt s)]) ≤
        (1024 * scalarDefectPoincareConstant (Module.finrank ℝ E) * (C + 72)) * s ^ 2 * η := by
  let f := heatPotential (Module.finrank ℝ E) K.density s x
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    unfold f heatPotential
    exact contMDiff_const.mul (K.heatLogDensity_smooth _ hs x)
  have hrad : 3 * (4 * Real.sqrt s) = 12 * Real.sqrt s := by ring
  have hgrad (y : M) (hy : y ∈ riemannianBallOf g x (3 * (4 * Real.sqrt s))) :
      normGradSqFun g f y ≤ 16 * s * (C + 72) := by
    rw [hrad] at hy
    change normGradSqFun g (heatPotential (Module.finrank ℝ E) K.density s x) y ≤ _
    simpa only [show (12 : ℝ) ^ 2 / 2 = 72 by norm_num] using
      K.normGradSq_heatPotential_le (Module.finrank ℝ E) hs hy (hlog y hy)
  have he : (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ f y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (3 * (4 * Real.sqrt s))]) ≤ η := by
    rwa [hrad]
  have hb := average_normalizedPotential_scalarDefect_sq_le g hg hn hf hδ
    (show 0 < 4 * Real.sqrt s by positivity) hscale
    (show 0 ≤ 16 * s * (C + 72) by positivity) x hRic hgrad he
  change (∫ y, squaredDistanceDefect g
    (normalizedHeatPotential g (Module.finrank ℝ E) K.density s x) y ^ 2
    ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (4 * Real.sqrt s)]) ≤ _ at hb
  convert hb using 1
  rw [mul_pow, Real.sq_sqrt hs.le]
  ring

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- The normalization preserves the full actual energy pointwise. -/
theorem PositiveHeatKernel.sharpPoissonEnergy_normalizedHeatPotential
    (K : PositiveHeatKernel g) (n : ℕ) {s : ℝ} (hs : 0 < s) (δ : ℝ) (x y : M) :
    sharpPoissonEnergy g n δ (normalizedHeatPotential g n K.density s x) y =
      sharpPoissonEnergy g n δ (heatPotential n K.density s x) y := by
  apply sharpPoissonEnergy_normalizedPotential
  unfold heatPotential
  exact contMDiff_const.mul (K.heatLogDensity_smooth n hs x)

end CheegerJiangNaber
