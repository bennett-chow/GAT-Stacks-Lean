/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SolitonHeatTests
import RicciFlow.VolumeDichotomy.ScalarRegularity

/-! # Fixed-model conjugate-kernel comparison inputs

These intermediate contracts organize comparison and scalar dissipation for one
family of minimal conjugate heat kernel measures. ScalarDuhamel derives both
from a single positive-source comparison principle. KernelMeasurability proves
time measurability for the gradient defect from the ordinary kernel API.
The application to the quadratic test below checks its sign and heat residual.
-/

noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Fixed-model nonnegative supersolution comparison for the chosen minimal
conjugate kernel. The derivative hypothesis is within the closed slab. -/
def NonnegativeHeatSupersolutionComparisonStatement
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M) : Prop :=
  ∀ (x : M) (s : ℝ), s < 0 → ∀ U : ℝ → M → ℝ,
    ContinuousOn (Function.uncurry U) (Icc s 0 ×ˢ (univ : Set M)) →
    (∀ t ∈ Icc s 0, ContMDiff I 𝓘(ℝ) ∞ (U t)) →
    (∀ t ∈ Icc s 0, ∀ y : M, ∃ d : ℝ,
      HasDerivWithinAt (fun v => U v y) d (Icc s 0) t ∧
        laplacian (LeviCivita (scalarCanonicalMetric hn t))
          (scalarCanonicalMetric hn t) (U t) y ≤ d) →
    (∀ t ∈ Icc s 0, ∀ y : M, 0 ≤ U t y) →
    Integrable (U s) (μ x s) ∧ (∫ y, U s y ∂μ x s) ≤ U 0 x

/-- Full scalar Duhamel data, including the integrability needed to interpret
both the spatial expectation and the spacetime Ricci dissipation. -/
structure ScalarDuhamelData
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (x : M) (s : ℝ) : Prop where
  scalar_integrable : Integrable (scalarCanonicalScalar hn s) (μ x s)
  ricci_integrable : ∀ᵐ t ∂(volume.restrict (Icc s 0)),
    Integrable (scalarCanonicalRicciSq hn t) (μ x t)
  ricci_time_integrable : IntegrableOn
    (fun t => ∫ y, scalarCanonicalRicciSq hn t y ∂μ x t) (Icc s 0)
  scalar_duhamel : (∫ y, scalarCanonicalScalar hn s y ∂μ x s) +
    2 * (∫ t in Icc s 0, ∫ y, scalarCanonicalRicciSq hn t y ∂μ x t) ≤
      metricScalarAt g x

/-- Standard scalar evolution Duhamel estimate specialized to the fixed model. -/
def ScalarDuhamelStatement
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M) : Prop :=
  ∀ (x : M) (s : ℝ), s < 0 → ScalarDuhamelData hn μ x s

/-- Only time measurability is delegated for the explicit gradient expression.
For the centered heat coordinate divided by `sqrt p`, the potential identities
give exactly this norm-squared defect. Integrability is not assumed here. -/
def KernelDefectTimeMeasurabilityStatement
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M) : Prop :=
  ∀ (x : M) (p a b : ℝ), 0 < p → a ≤ b → b < 0 →
    AEStronglyMeasurable
      (fun t => ∫ y, |(scalarCanonicalPotential hn t y -
        (1 - t) ^ 2 * scalarCanonicalScalar hn t y) / p - 1| ∂μ x t)
      (volume.restrict (Icc a b))

/-- Named external inputs for one canonical model and its chosen kernel.
Probability is recorded at all times; any extension past time zero is unused. -/
structure FixedModelKernelInputs
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M) : Prop where
  probability : ∀ x t, IsProbabilityMeasure (μ x t)
  comparison : NonnegativeHeatSupersolutionComparisonStatement hn μ
  duhamel : ScalarDuhamelStatement hn μ
  defect_time_measurable : KernelDefectTimeMeasurabilityStatement hn μ

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- Joint continuity of the quadratic field follows from that of `H`. -/
theorem solitonHeatQuadratic_continuousOn (Y : ℝ → M → ℝ) (s b : ℝ)
    (hY : ContinuousOn (Function.uncurry Y) (Icc s 0 ×ˢ (univ : Set M))) :
    ContinuousOn (Function.uncurry (solitonHeatQuadratic Y s b))
      (Icc s 0 ×ˢ (univ : Set M)) := by
  exact (((hY.sub continuousOn_const).pow 2).add
    ((continuousOn_const.mul (continuousOn_fst.sub continuousOn_const)).mul hY)).sub
      (continuousOn_const.mul ((continuousOn_fst.pow 2).sub continuousOn_const))

/-- Apply the fixed-model comparison to the actual quadratic supersolution.
The canonical heat/potential identities are separate supplied geometric facts;
there is no quadratic moment assumption. -/
theorem quadratic_comparison_of_heat_coordinate
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hcompare : NonnegativeHeatSupersolutionComparisonStatement hn μ)
    (Y : ℝ → M → ℝ) (x : M) (s b : ℝ) (hs : s < 0)
    (hjoint : ContinuousOn (Function.uncurry Y) (Icc s 0 ×ˢ (univ : Set M)))
    (hspace : ∀ t ∈ Icc s 0, ContMDiff I 𝓘(ℝ) ∞ (Y t))
    (hheat : ∀ t ∈ Icc s 0, ∀ y : M,
      HasDerivWithinAt (fun v => Y v y)
        (laplacian (LeviCivita (scalarCanonicalMetric hn t))
          (scalarCanonicalMetric hn t) (Y t) y) (Icc s 0) t)
    (hpotential : ∀ t ∈ Icc s 0, ∀ y : M,
      Y t y = scalarCanonicalPotential hn t y + 2 * t)
    (hnonneg : ∀ t ∈ Icc s 0, ∀ y : M, 0 ≤ scalarCanonicalPotential hn t y)
    (hgradient : ∀ t ∈ Icc s 0, ∀ y : M,
      normGradSqFun (scalarCanonicalMetric hn t) (Y t) y ≤ scalarCanonicalPotential hn t y) :
    Integrable (solitonHeatQuadratic Y s b s) (μ x s) ∧
      (∫ y, solitonHeatQuadratic Y s b s y ∂μ x s) ≤ solitonHeatQuadratic Y s b 0 x := by
  apply hcompare x s hs (solitonHeatQuadratic Y s b)
    (solitonHeatQuadratic_continuousOn Y s b hjoint)
    (fun t ht => solitonHeatQuadratic_contMDiff Y s b t (hspace t ht))
  · intro t ht y
    let G := scalarCanonicalMetric hn t
    let L := laplacian (LeviCivita G) G (solitonHeatQuadratic Y s b t) y
    let R := 2 * (scalarCanonicalPotential hn t y -
      G.inner y (gradientFun G (Y t) y) (gradientFun G (Y t) y))
    refine ⟨L + R, ?_, ?_⟩
    · exact solitonHeatQuadratic_hasDerivWithinAt (LeviCivita G) G Y s b t
        (Icc s 0) y (scalarCanonicalPotential hn t y)
        (hspace t ht) (hheat t ht y) (hpotential t ht y)
    · have hgrad := hgradient t ht y
      change G.inner y (gradientFun G (Y t) y) (gradientFun G (Y t) y) ≤
        scalarCanonicalPotential hn t y at hgrad
      change L ≤ L + R
      dsimp only [R]
      linarith
  · intro t ht y
    exact solitonHeatQuadratic_nonneg Y y ht.1 (hnonneg t ht y) (hpotential t ht y)

end RicciFlow.VolumeDichotomy
