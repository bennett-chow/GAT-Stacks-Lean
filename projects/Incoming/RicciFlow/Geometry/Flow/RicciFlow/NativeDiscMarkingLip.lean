/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectorMargin

/-! # Intrinsic Lipschitz bound from a chartwise derivative inequality -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- Convert the chartwise differential bound into an intrinsic
distance estimate with the same constant in all charts. -/
def nativeDiscMarkingLipContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (F : M → N) (a : ℝ), 0 < a →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, N) ∞ F →
    (∀ x : M, ∃ c : OpenPartialHomeomorph M E, c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M ∧
      x ∈ c.source ∧ ∀ w, let z := c x
        let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z w
        a * ‖fderiv ℝ (F ∘ c.symm) z w‖ ^ 2 ≤ g.inner (c.symm z) u u) →
    ∀ x y : M, edist (F x) (F y) ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) * riemannianEDistOf g x y

open scoped NNReal

/-- Only the chart differential needs to be inverted in the
passage to the intrinsic length estimate. -/
theorem native_disc_marking_lip : nativeDiscMarkingLipContract := by
  intro E _ _ _ M _ _ _ N _ _ g F a ha hF hchart x y
  have ha' := Real.sqrt_pos.mpr ha
  let C : ℝ≥0 := ⟨(Real.sqrt a)⁻¹, (inv_pos.mpr ha').le⟩
  have hc : 0 < C := inv_pos.mpr ha'
  have he : ENNReal.ofReal ((Real.sqrt a)⁻¹) = (C : ℝ≥0∞) :=
    by change ENNReal.ofReal (C : ℝ) = _; rw [ENNReal.ofReal_coe_nnreal]
  rw [he]
  refine edist_map_le_of_metric_mfderiv_bound g hc (hF.of_le (by simp)) ?_ x y
  intro p
  obtain ⟨c, h, hp, hw⟩ := hchart p
  have hat := ComplexManifold.maximalAtlas_real h
  have hd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hat).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hat).mdifferentiableOn (by simp)⟩
  let z := c p
  have hz : z ∈ c.target := c.map_source hp
  have hcomp := mfderiv_comp z ((hF _).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hat hz).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  have hbound (v : TangentSpace 𝓘(ℝ, E) (c.symm z)) :
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, N) F (c.symm z) v : N)‖ ≤
        (C : ℝ) * Real.sqrt (g.inner (c.symm z) v v) := by
    obtain ⟨w, rfl⟩ := (hd.symm.mfderiv_bijective hz).2 v
    have hh := Real.sqrt_le_sqrt (hw w)
    have heq : fderiv ℝ (F ∘ c.symm) (c p) w =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, N) F (c.symm z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z w) : N) :=
      DFunLike.congr_fun hcomp w
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _), heq] at hh
    exact (le_inv_mul_iff₀ ha').mpr hh
  rw [show c.symm z = p from c.left_inv hp] at hbound
  exact hbound

end DifferentialGeometry.PDE.RicciFlow
end
