/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.AngularMetric
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Slice

/-! The induced quotient metric and its finite-cover integration formula on native slices. -/
noncomputable section
open Set Manifold MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone HarmonicRadius Integral.Measure
local notation "V₄" => Coordinates 4
local notation "S₃" => sphere (0 : V₄) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient V₄ 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {ε : ℝ}

/-- The original quotient boundary metric pulls back through the actual finite covering
to the metric on the Cartesian sphere used by the coarea estimate. -/
theorem exists_angular_metric_of_cartesian_collar (r : positiveRadius)
    (hS : ∀ z : Q.Q, (r,z) ∈ e.source) (G : SmoothRiemannianMetric (𝓡 4) V₄)
    (hd : ∀ u : S₃, ContMDiffAt (𝓡 4) (𝓡 4) ∞ (e ∘ roundShellCover Q) (r.val • u.val))
    (hG : ∀ u : S₃, ∀ v w : V₄, G.inner (r.val • u.val) v w =
      g.inner ((e ∘ roundShellCover Q) (r.val • u.val))
        (mfderiv (𝓡 4) (𝓡 4) (e ∘ roundShellCover Q) (r.val • u.val) v)
        (mfderiv (𝓡 4) (𝓡 4) (e ∘ roundShellCover Q) (r.val • u.val) w)) :
    let j (z : Q.Q) := e (r,z)
    ∃ h : SmoothRiemannianMetric (𝓡 3) Q.Q,
      (∀ z v w, h.inner z v w = g.inner (j z) (mfderiv (𝓡 3) (𝓡 4) j z v)
        (mfderiv (𝓡 3) (𝓡 4) j z w)) ∧
      localPullMetric h Q.proj (round_quotient_local_diffeomorph Q) =
        sphereSliceMetric G r.val r.property := by
  let j (z : Q.Q) := e (r,z)
  let φ := e ∘ roundShellCover Q
  let d (z : S₃) := r.val • z.val
  let T := (LinearEquiv.smulOfNeZero ℝ V₄ r.val r.property.ne').toContinuousLinearEquiv
  have hd' : ContMDiff (𝓡 3) (𝓡 4) ∞ d := T.toDiffeomorph.contMDiff.comp contMDiff_coe_sphere
  have hdj : (φ ∘ d) = j ∘ Q.proj := by
    funext z
    change e (roundShellCover Q (r.val • z.val)) = e (r,Q.proj z)
    rw [roundShellCover_smul_of_direction]
  obtain ⟨hj,hi⟩ := angular_slice_immersion r hS
  let h := g.pullback j hj hi
  refine ⟨h,fun _ _ _ => rfl,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hn (v : TangentSpace (𝓡 3) z) :
      mfderiv (𝓡 3) (𝓡 4) j (Q.proj z) (mfderiv (𝓡 3) (𝓡 3) Q.proj z v) =
        mfderiv (𝓡 4) (𝓡 4) φ (d z) (r.val • dIncl (n := 3) z v) := by
    rw [← mfderiv_scaled_sphere_inclusion,← mfderiv_comp_apply z
      (hd z |>.mdifferentiableAt (by simp)) (hd'.mdifferentiableAt (by simp))]
    rw [hdj,mfderiv_comp_apply z (hj.mdifferentiableAt (by simp))
      (Q.proj_smooth.mdifferentiableAt (by simp))]
  rw [localPullMetric_inner]
  refine Eq.trans ?_ (sphereSliceMetric_inner G r.val r.property z v w).symm
  refine Eq.trans ?_ (hG z _ _).symm
  let B (y : M) (a b : V₄) := g.inner y a b
  change B (j (Q.proj z)) _ _ = B (φ (d z)) _ _
  have heq : φ (d z) = j (Q.proj z) := congrFun hdj z
  exact (congrArg₂ (B (j (Q.proj z))) (hn v) (hn w)).trans
    (congrArg (fun y => B y _ _) heq.symm)

end DifferentialGeometry.FourManifold
