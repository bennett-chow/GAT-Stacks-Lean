/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Smoothness of the actual Perelman density on a fixed slice -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual Harnack density of a positive smooth scalar density is smooth
on its original metric slice. No heat equation or time extension is needed. -/
theorem contMDiff_slicePerelmanV (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (slicePerelmanV g u τ) := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_perelmanPotential hu hpos hτ _
  have hd := contMDiff_laplacian_leviCivita g hf
  have he := normGradSqFun_contMDiff g hf
  have hr := metricScalar_smooth g
  have hsum := (((contMDiff_const (c := (2 : ℝ))).mul hd).sub he).add hr
  have hall := (((contMDiff_const (c := τ)).mul hsum).add hf).sub
    (contMDiff_const (c := (Module.finrank ℝ E : ℝ)))
  exact (hall.mul hu).congr (fun x => rfl)

end RicciFlow.Analysis.Entropy
