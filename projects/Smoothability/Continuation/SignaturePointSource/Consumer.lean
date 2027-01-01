import Continuation.SignaturePointSource.Native

/-! The same native column at a fixed positive elapsed time and vanishing lower endpoint. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
open IndexTheory.Analysis
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E4)).finiteDimensional_of_finite

open MeasureTheory
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def FixedElapsedColumn (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (C : ℝ) (c : M) (a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∃ P : ℝ → DifferentialForm I M 2,
    (∀ ζ : DifferentialForm I M 2,
      Tendsto (fun ε => ∫ y, (twoFormMetricData g y).inner (ζ y) (P ε y)
        ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 ((twoFormMetricData g c).inner (ζ c) a))) ∧
    ∀ t : ℝ, 0 < t → t < 1 → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ z : (tensorL2AlternatingProjection g 2).range,
        (twoFormCurvatureShiftedResolvent g ^ 2) z = twoFormHeatSemigroup g o t
          (smoothFormToAlternatingL2 g 2 (P ε)) - smoothFormToAlternatingL2 g 2 (P (t + ε)) ∧
          ‖z‖ ≤ C * t

private theorem fixedElapsed_of_column (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (B : ℝ) (c : M) (η φ : M → ℝ)
    (u : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ) (h : TwoFormPointSourceColumn g o B c η φ u a) :
    let A := Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal)
    let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
    FixedElapsedColumn g o (A * (1 + 2 * |b| + b ^ 2)) c a := by
  obtain ⟨P, _, hmass, hcor⟩ := h
  refine ⟨P, hmass, ?_⟩
  intro t ht ht1
  have hc : Continuous (fun ε : ℝ => t + ε) := continuous_const.add continuous_id
  have hl : Tendsto (fun ε : ℝ => t + ε) (𝓝[>] 0) (𝓝 t) := by
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  filter_upwards [self_mem_nhdsWithin, hl.eventually_lt_const ht1] with ε hε hsum
  simpa only [add_sub_cancel_right] using
    hcor ε (t + ε) hε (le_add_of_nonneg_left ht.le) hsum.le

-- The original graph estimate and every fixed-test limit hold for the same column,
-- with one constant chosen before the center, input, elapsed time and lower endpoint.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ∃ C ≥ (0 : ℝ), ∀ (c : M) (a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g c).inner a a ≤ 1 → FixedElapsedColumn g o C c a := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨B, _, h⟩ := exists_uniform_center_twoForm_point_source_graph g o
  let A := Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal)
  let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  refine ⟨A * (1 + 2 * |b| + b ^ 2), mul_nonneg (Real.sqrt_nonneg _) (by positivity), ?_⟩
  intro c a ha
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsrc⟩ := h c
  exact fixedElapsed_of_column g o B c _ _ _ a (hsrc a ha)

end IndexTheory
