/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.Poisson
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareTrace

/-! # Mean-zero Poisson velocity in the current volume -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- D is the desired derivative of the density relative to h.
The real Poisson source is divided by the current density. -/
def nativeVolumePoissonContract (h g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M h
  let ν := riemannianVolumeMeasure I M g
  let G := riemannianVolumeDensity h g
  ∀ D : C^∞⟮I, M; ℝ⟯, (∫ x, D x ∂μ) = 0 →
    ∃! w : C^∞⟮I, M; ℝ⟯, (∫ x, w x ∂ν) = 0 ∧
      ∀ x, ΔG g w x = 2 * D x / G x

private lemma poisson_mass {P : Type*} [MeasurableSpace P] {μ ν : Measure P}
    {G D : P → ℝ} (hG : Measurable G) (hp : ∀ x, 0 < G x)
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (G x))) (hd : (∫ x, D x ∂μ) = 0) :
    (∫ x, 2 * D x / G x ∂ν) = 0 := by
  have hm : Measurable (fun x => ENNReal.ofReal (G x)) := ENNReal.measurable_ofReal.comp hG
  rw [he, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, 2 * D x ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change (ENNReal.ofReal (G x)).toReal • (2 * D x / G x) = 2 * D x
      rw [ENNReal.toReal_ofReal (hp x).le, smul_eq_mul, mul_div_cancel₀ _ (hp x).ne']
    _ = 0 := by rw [integral_const_mul, hd, mul_zero]

/-- Changing the volume cancels exactly the denominator of
the real source, before the smooth Poisson theorem is used. -/
theorem native_volume_poisson :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (h g : SmoothRiemannianMetric I M), nativeVolumePoissonContract h g := by
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ h g
  unfold nativeVolumePoissonContract
  intro μ ν G D hd
  have hG := riemannianVolumeDensity_contMDiff h g
  have hp : ∀ x, 0 < G x := riemannianVolumeDensity_pos h g
  let f : C^∞⟮I, M; ℝ⟯ := ⟨fun x => 2 * D x / G x,
    (contMDiff_const.mul D.contMDiff).div₀ hG (fun x => (hp x).ne')⟩
  have he : ν = μ.withDensity (fun x => ENNReal.ofReal (G x)) :=
    riemannianVolumeMeasure_eq_withDensity h g
  have hf : (∫ x, f x ∂ν) = 0 :=
    poisson_mass (D := D) (G := G) hG.continuous.measurable hp he hd
  change ∃! w : C^∞⟮I, M; ℝ⟯, (∫ x, w x ∂ν) = 0 ∧ ∀ x, ΔG g w x = f x
  exact DifferentialGeometry.Analysis.Laplacian.existsUnique_meanZero_smooth_poisson g f hf

end DifferentialGeometry.PDE.RicciFlow
end
