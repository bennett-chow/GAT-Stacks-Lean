/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVolumeRatio

/-! # Physical metric coefficients on chart overlaps -/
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
open DifferentialGeometry.Geometry

/-- Smooth metric coefficients and the complex transition
formula in any two holomorphic charts of the same manifold. -/
def nativeDiscPullbackMetricContract (g : SmoothRiemannianMetric II M) : Prop :=
  ∀ c : OpenPartialHomeomorph M E, c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
    let H := pullbackMetricCoefficients g c.symm
    c.MDifferentiable II II ∧ ContDiffOn ℝ ∞ H c.target ∧
    (∀ z ∈ c.target, (∀ v w, H z v w = H z w v) ∧ ∀ v, v ≠ 0 → 0 < H z v v) ∧
    ∀ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
      ∀ p ∈ c.source, p ∈ e.source →
      let φ := e ∘ c.symm
      DifferentiableAt ℂ φ (c p) ∧ ∀ v w,
        H (c p) v w = pullbackMetricCoefficients g e.symm (e p)
          (fderiv ℂ φ (c p) v) (fderiv ℂ φ (c p) w)

omit [FiniteDimensional ℂ E] in
/-- Use the inverse chart differential in both slots. On an
overlap the real derivative of the holomorphic transition
is the restriction of its complex derivative. -/
theorem native_disc_pullback_metric (g : SmoothRiemannianMetric II M) :
    nativeDiscPullbackMetricContract g := by
  intro c hc H
  have hr := ComplexManifold.maximalAtlas_real hc
  have hd : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  refine ⟨hd, contDiffOn_pullback_metric_coefficients g c.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas hr), ?_, ?_⟩
  · intro z hz
    have hi : Function.Injective (mfderiv II II c.symm z) := (hd.symm.mfderiv hz).injective
    exact ⟨fun v w => g.symm _ _ _, fun _ hw => pullbackMetricCoefficients_pos g hi hw⟩
  intro e he p hp hp' φ
  have ht : c.symm (c p) ∈ e.source := by rwa [c.left_inv hp]
  have hφ : DifferentiableAt ℂ φ (c p) := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact ((contMDiffAt_of_mem_maximalAtlas he ht).mdifferentiableAt (by simp)).comp _
      ((contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)).mdifferentiableAt (by simp))
  refine ⟨hφ, ?_⟩
  intro v w
  have he' := ComplexManifold.maximalAtlas_real he
  let Φ : PartialDiffeomorph II II E M ∞ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he'
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he' }
  have h := pullbackMetricCoefficients_fderiv_symm g Φ
    (hd.mdifferentiableAt_symm (c.map_source hp)) ht v w
  change pullbackMetricCoefficients g e.symm (φ (c p))
    (fderiv ℝ φ (c p) v) (fderiv ℝ φ (c p) w) = H (c p) v w at h
  rw [show φ (c p) = e p by unfold φ; rw [Function.comp_apply, c.left_inv hp],
    hφ.fderiv_restrictScalars ℝ] at h
  exact h.symm

end DifferentialGeometry.PDE.RicciFlow
end
