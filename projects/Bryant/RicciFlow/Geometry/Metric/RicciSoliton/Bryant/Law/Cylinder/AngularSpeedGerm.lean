/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarRicciForm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingSmoothJets

/-! # Normal evolution of the angular Gram field in moving Ricci coordinates -/

noncomputable section
open Manifold Set Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Tan" => NormalEndChart.polarTangent
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Cartesian bilinear representative of the Ricci tensor of a Euclidean-space metric. -/
def modelRicciGram (G : SmoothRiemannianMetric I₄ Cart) (x : Cart) : CartesianBilinear :=
  tangentBilinearFormToModel x (ricciTensor G x)

theorem modelRicciGram_smooth (G : SmoothRiemannianMetric I₄ Cart) (x : Cart) :
    ContDiffAt ℝ ∞ (modelRicciGram G) x := by
  apply contDiffAt_bilinear_of_pairs
  intro v w
  have h := modelCovComponent_smooth G (metricRicci G) 0 (vec2 (I := I₄) (x := (0:Cart)) v w) x
  exact h.congr_of_eventuallyEq (.of_forall fun y =>
    (metricRicciAt_apply_eq_ricciTensor G y v w).symm)

/-- The axial derivative is expressed by a scalar speed and the actual Ricci
tensor tested on the two projected Euclidean vectors. -/
theorem timePartial_angular_germ (C : NormalEndChart g f) (hsol : PositiveSolitonChart g f)
    {R t : ℝ} (hR : 0 < R) {A : Two} {K : Set Cart}
    (P : PullbackGerm (normalMovingChart C R t hR) (scaleMetric R⁻¹ (inv_pos.mpr hR) g) A K)
    {q : ℝ × Cart} (hy : q.2 ≠ 0) (hx : pointFromLogPolar q ∈ P.region)
    (hS : polarOriginalScalar C R t (pointFromLogPolar q) < 1) (v w : Cart) :
    timePartial (movingAngularForm C R t v w) q =
      ((2 / √R) * (1 - polarOriginalScalar C R t (pointFromLogPolar q))⁻¹) *
      ((Real.exp q.1)^2 *
        modelRicciGram P.metric (pointFromLogPolar q) (Tan q.2 v) (Tan q.2 w)) := by
  obtain ⟨z,u⟩ := q
  have hpt := (normalMovingChart_source_iff C hR).mp (P.inside hx)
  have hs := hpt.2
  rw [norm_pointFromLogPolar hy,Real.log_exp] at hs
  have hscalar : polarOriginalScalar C R t (pointFromLogPolar (z,u)) =
      metricScalarAt g (C.chart (movingHeight R t z • NormalEndChart.radialDirection u)) := by
    unfold polarOriginalScalar
    rw [logPolarMap_at_polar hy]
  rw [hscalar] at hS
  rw [timePartial_eq_deriv_time _ ((movingAngularForm_smoothAt C v w hs hy).differentiableAt
    (by simp)),(hasDerivAt_movingAngularForm C hsol hR hy hs v w hS).deriv,hscalar]
  rw [angularRicci_eq_germ C hR P hy hx v w]
  rfl

end BryantLaw
