/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.SquaredSegmentAverage
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.SquaredSegmentMajorant

/-! A jointly measurable majorant for the three actual errors in the radial distance law. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
  Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
  Geometry.Riemannian.Variation Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The canonical segment error together with both endpoint errors has a Borel
majorant, with an explicit product-volume bound from the local segment inequality. -/
theorem exists_radial_error_majorant (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ricciBoundedBelowOn g univ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (h w v : M → ℝ≥0∞) (hh : Measurable h) (hw : Measurable w) (hv : Measurable v) :
    let B := {y : M | riemannianEDist I o y < ENNReal.ofReal R}
    let U := {y : M | riemannianEDist I o y < ENNReal.ofReal (3*R)}
    let μ := riemannianVolumeMeasure I M g
    let C := ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2*R)))
    ∃ J : M × M → ℝ≥0∞, Measurable J ∧
      (∀ y z, (riemannianEDist I y z)^2 * (∫⁻ t in Icc (0 : ℝ) 1, h (minJoin g hg y z t)) +
        ENNReal.ofReal (2*R)*w z + v z + v y ≤ J (y,z)) ∧
      (∫⁻ y in B, ∫⁻ z in B, J (y,z) ∂μ ∂μ) ≤
        C * ENNReal.ofReal (2*R)^2 * (μ B + μ B) * (∫⁻ z in U, h z ∂μ) +
        μ B * (ENNReal.ofReal (2*R) * ∫⁻ z in B, w z ∂μ) + (μ B + μ B) * ∫⁻ z in B, v z ∂μ := by
  intro B U μ C
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  have hB : MeasurableSet B := (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
    (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
  obtain ⟨F, hF, hmajor, hae⟩ := exists_measurable_squared_minJoin_integral_majorant g hg h hh
  let D := ENNReal.ofReal (2*R)
  let J := fun p : M × M => F p + D * w p.2 + v p.2 + v p.1
  have hJ : Measurable J :=
    ((hF.add (measurable_const.mul (hw.comp measurable_snd))).add
      (hv.comp measurable_snd)).add (hv.comp measurable_fst)
  refine ⟨J, hJ, fun y z => add_le_add_left (add_le_add_left (add_le_add_left
    (hmajor (y,z)) _) _) _, ?_⟩
  have hseg := lintegral_squared_minJoin_le_of_subsets_ball g hg hn o hq hR hB hB
    (Subset.rfl : B ⊆ B) (Subset.rfl : B ⊆ B) (fun y _ => hRic y (mem_univ _)) h hh
  have hFS : (∫⁻ y in B, ∫⁻ z in B, F (y,z) ∂μ ∂μ) ≤
      C * D^2 * (μ B + μ B) * ∫⁻ z in U, h z ∂μ := by
    rw [← setLIntegral_prod F hF.aemeasurable.restrict, ← lintegral_congr_ae hae.restrict]
    exact hseg
  have hinner (y : M) : (∫⁻ z in B, J (y,z) ∂μ) =
      (∫⁻ z in B, F (y,z) ∂μ) + D * (∫⁻ z in B, w z ∂μ) + (∫⁻ z in B, v z ∂μ) + v y * μ B := by
    dsimp only [J]
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hv,
      lintegral_add_right _ (g := fun z => D*w z) (measurable_const.mul hw),
      lintegral_const_mul _ hw, setLIntegral_const]
  simp_rw [hinner]
  rw [lintegral_add_right _ (g := fun y => v y * μ B) (hv.mul measurable_const),
    lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
    lintegral_mul_const _ hv, setLIntegral_const,
    setLIntegral_const]
  exact (add_le_add_left (add_le_add_left (add_le_add_left hFS _) _) _).trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
