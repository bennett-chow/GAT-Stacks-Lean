/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # Scalar density and actual Harnack scaling on the same metric slice -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy

/-- The canonical potential is unchanged when the scalar density and backward
time are explicitly rescaled together. This algebraic identity does not assert
that a rescaled density is a fundamental solution. -/
theorem perelmanPotential_scaled_density {M : Type*} (n : ℕ) (u : M → ℝ)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    perelmanPotential n (c * τ) (fun x => c ^ (-(n : ℝ) / 2) * u x) =
      perelmanPotential n τ u := by
  funext x
  unfold perelmanPotential
  have hp : perelmanDensityPrefactor n (c * τ) =
      c ^ (-(n : ℝ) / 2) * perelmanDensityPrefactor n τ := by
    unfold perelmanDensityPrefactor
    rw [show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring]
    exact Real.mul_rpow hc.le (by positivity)
  rw [hp, mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos hc _))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The actual Harnack density scales by the inverse volume factor when its
same positive smooth scalar density is explicitly rescaled. No kernel existence,
uniqueness or identification is assumed or concluded. -/
theorem slicePerelmanV_scaled_density (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (x : M) :
    slicePerelmanV (scaleMetric c hc g)
        (fun y => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * u y) (c * τ) x =
      c ^ (-(Module.finrank ℝ E : ℝ) / 2) * slicePerelmanV g u τ x := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_perelmanPotential hu hpos hτ _
  have hconn : LeviCivita (scaleMetric c hc g) = LeviCivita g := lcConn_scaleMetric c hc g
  have hd := laplacian_scaleMetric c hc (LeviCivita g) g (gradientFun_mdiffAt g hf x)
  have he := normGradSqFun_scaleMetric c hc g f x
  dsimp only [slicePerelmanV]
  rw [perelmanPotential_scaled_density _ u hc hτ, hconn]
  change (c * τ * (2 * laplacian (LeviCivita g) (scaleMetric c hc g) f x -
    normGradSqFun (scaleMetric c hc g) f x + metricScalarAt (scaleMetric c hc g) x) +
    f x - (Module.finrank ℝ E : ℝ)) * (c ^ (-(Module.finrank ℝ E : ℝ) / 2) * u x) =
    c ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ((τ * (2 * laplacian (LeviCivita g) g f x - normGradSqFun g f x +
        metricScalarAt g x) + f x - (Module.finrank ℝ E : ℝ)) * u x)
  rw [hd, he, metricScalarAt_scaleMetric]
  field_simp

end RicciFlow.Analysis.Entropy
