/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.MeasurableContraction

/-! Integrated sharp fixed-center radial contraction estimate. -/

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



/-- Averaging along the radial trajectories of a whole ball for times in [a,1]
costs at most the same curvature-corrected factor as contraction at time a. -/
theorem lintegral_minJoin_radial_interval_le (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q a R : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) (hR : 0 ≤ R)
    (hRic : ricciBoundedBelowOn g univ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    let B := {y : M | riemannianEDist I o y < ENNReal.ofReal R}
    let μ := riemannianVolumeMeasure I M g
    (∫⁻ x in B, ∫⁻ s in Icc a 1, e (minJoin g hg o x s) ∂volume ∂μ) ≤
      ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ∫⁻ y in B, e y ∂μ := by
  intro B μ
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  obtain ⟨Φ, hΦ, heq⟩ := exists_measurable_radial_minJoin g hg o
  let K := fun t : ℝ => ENNReal.ofReal (t⁻¹ ^ Module.finrank ℝ E *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R))
  calc
    _ = ∫⁻ x in B, ∫⁻ s in Icc a 1, e (Φ (x,s)) ∂volume ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae heq] with x hx
      exact lintegral_congr (fun s => congrArg e (hx s).symm)
    _ = ∫⁻ s in Icc a 1, ∫⁻ x in B, e (Φ (x,s)) ∂μ ∂volume :=
      lintegral_lintegral_swap (he.comp hΦ).aemeasurable
    _ ≤ ∫⁻ _s in Icc a 1, K a * ∫⁻ y in B, e y ∂μ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      have hs0 := ha.trans_le hs.1
      have heq' : (∫⁻ x in B, e (Φ (x,s)) ∂μ) = ∫⁻ x in B, e (minJoin g hg o x s) ∂μ :=
        lintegral_congr_ae ((ae_restrict_of_ae heq).mono (fun x hx => congrArg e (hx s)))
      rw [heq']
      apply (lintegral_minJoin_fraction_le g hg hn o hq hs0 hs.2 hRic e he).trans
      apply mul_le_mul'
      · apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hs0.le)
          ((inv_le_inv₀ hs0 ha).mpr hs.1) _) (Real.exp_pos _).le
      · apply lintegral_mono_set
        exact fun y hy => hy.trans_le (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hR hs.2))
    _ ≤ _ := by
      rw [setLIntegral_const, Real.volume_Icc]
      apply mul_le_of_le_one_right' _
      exact (ENNReal.ofReal_le_ofReal (by linarith : 1-a ≤ 1)).trans_eq ENNReal.ofReal_one

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
