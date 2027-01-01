/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Energy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Conformal
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # The smooth presentation of an orbifold exterior

A smooth exterior parametrizes an open superlevel set of the potential, with genuine
metric and potential pullbacks on uniformizing charts. Their scalar curvatures and
soliton equations agree by naturality under these same coordinate changes. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]

/-- A presentation of a regular exterior as a smooth manifold with the restricted
orbifold metric and potential. The smooth domain may exclude the entire compact core. -/
structure SmoothExterior (g : RiemannianMetric A) (f : SmoothFunction A)
    (N : Type*) [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N] where
  project : OpenPartialHomeomorph N X
  full_source : project.source = univ
  threshold : ℝ
  target_eq : project.target = {p | threshold < f p}
  regular : ∀ p ∈ project.target, A.Regular p
  coordinates : ∀ p (z : (A.chart p).Domain), (A.chart p).project z ∈ project.target →
    IsLocalDiffeomorphAt model model ∞ (project.symm ∘ (A.chart p).project) z
  metric : SmoothRiemannianMetric model N
  potential : C^∞⟮model, N; ℝ⟯
  potential_project : ∀ y, f (project y) = potential y
  inner : ∀ p (z : (A.chart p).Domain), (A.chart p).project z ∈ project.target →
    ∀ v w : TangentSpace model z,
      let F := project.symm ∘ (A.chart p).project
      (g.lift p).inner z v w = metric.inner (F z)
        (mfderiv model model F z v) (mfderiv model model F z w)

namespace SmoothExterior
variable (E : SmoothExterior g f N)

theorem mem_source (y : N) : y ∈ E.project.source := E.full_source ▸ mem_univ y

theorem potential_symm {p : X} (hp : p ∈ E.project.target) :
    E.potential (E.project.symm p) = f p := by
  rw [← E.potential_project, E.project.right_inv hp]

/-- The same exterior chart represents a conformally changed orbifold metric. -/
def conformalProfile (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    SmoothExterior (g.conformal (f.profile φ hφ)) f N where
  project := E.project
  full_source := E.full_source
  threshold := E.threshold
  target_eq := E.target_eq
  regular := E.regular
  coordinates := E.coordinates
  metric := conformalMetricOfContDiff E.metric (fun y => φ (E.potential y))
    (hφ.contMDiff.comp E.potential.contMDiff)
  potential := E.potential
  potential_project := E.potential_project
  inner p z hz v w := by
    change Real.exp (2 * φ (f ((A.chart p).project z))) * (g.lift p).inner z v w =
      Real.exp (2 * φ (E.potential (E.project.symm ((A.chart p).project z)))) * _
    rw [E.potential_symm hz, E.inner p z hz]
    rfl

/-- The portion of a uniformizing ball lying in the given exterior. -/
private def patch (p : X) : TopologicalSpace.Opens (A.chart p).Domain :=
  ⟨(A.chart p).project ⁻¹' E.project.target,
    E.project.open_target.preimage (A.chart p).continuous_project⟩

private def liftMap (p : X) (z : E.patch p) : N :=
  E.project.symm ((A.chart p).project z.val)

private theorem local_liftMap (p : X) : IsLocalDiffeomorph model model ∞ (E.liftMap p) :=
  isLocalDiffeomorph_restrict_open (E.patch p) (fun y => E.coordinates p y y.property)

private theorem metric_liftMap (p : X) :
    localPullMetric E.metric (E.liftMap p) (E.local_liftMap p) =
      localPullMetric (g.lift p) (Subtype.val : E.patch p → (A.chart p).Domain)
        (isLocalDiffeomorph_subtype_val (I := model) (E.patch p)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [localPullMetric_inner, localPullMetric_inner,
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  let F := E.project.symm ∘ (A.chart p).project
  change E.metric.inner (F z.val)
    (mfderiv model model (F ∘ Subtype.val) z v)
    (mfderiv model model (F ∘ Subtype.val) z w) = _
  rw [mfderiv_comp z ((E.coordinates p z.val z.property).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := model) (U := E.patch p) (n := ∞)).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply,
    mfderiv_subtype_val_apply]
  exact (E.inner p z.val z.property v w).symm

variable [T3Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
/-- Scalar curvature in the smooth exterior equals the global orbifold scalar. -/
theorem scalar_project (y : N) : g.scalar (E.project y) = metricScalarAt E.metric y := by
  let p := E.project y
  have hp : p ∈ E.project.target := E.project.map_source (E.mem_source y)
  let z : E.patch p := ⟨(A.chart p).origin, by
    change (A.chart p).project _ ∈ E.project.target
    rwa [A.center]⟩
  have he : E.liftMap p z = y :=
    (congrArg E.project.symm (A.center p)).trans (E.project.left_inv (E.mem_source y))
  let _ : LocallyCompactSpace (A.chart p).Domain := ChartedSpace.locallyCompactSpace V _
  let _ : LocallyCompactSpace (E.patch p) := ChartedSpace.locallyCompactSpace V _
  have h := congrArg (fun k => metricScalarAt k z) (E.metric_liftMap p)
  rw [metricScalarAt_localPull, metricScalarAt_localPull, he] at h
  exact h.symm

/-- A normalized soliton in uniformizing coordinates restricts to an actual normalized
soliton in smooth exterior coordinates. -/
theorem soliton (hs : SolitonEquations g f) : PositiveSolitonChart E.metric E.potential := by
  have hsol : gradientRicciSoliton E.metric (-E.potential) 0 := by
    intro y a b
    let p := E.project y
    have hp : p ∈ E.project.target := E.project.map_source (E.mem_source y)
    let z : E.patch p := ⟨(A.chart p).origin, by
      change (A.chart p).project _ ∈ E.project.target
      rwa [A.center]⟩
    have he : E.liftMap p z = y :=
      (congrArg E.project.symm (A.center p)).trans (E.project.left_inv (E.mem_source y))
    let _ : LocallyCompactSpace (A.chart p).Domain := ChartedSpace.locallyCompactSpace V _
    let _ : LocallyCompactSpace (E.patch p) := ChartedSpace.locallyCompactSpace V _
    let J : E.patch p → (A.chart p).Domain := Subtype.val
    have hJ := isLocalDiffeomorph_subtype_val (I := model) (E.patch p)
    have hF := E.local_liftMap p
    have hpot : (⇑(-(f.lift p)) ∘ J) = ⇑(-E.potential) ∘ E.liftMap p := by
      funext u
      exact congrArg Neg.neg (E.potential_symm u.property).symm
    have hl := gradientRicciSoliton_localPullMetric (hs p).soliton hJ
    revert a b
    rw [← he]
    intro a b
    let D := hF.mfderivToContinuousLinearEquiv (by simp) z
    have ha := D.apply_symm_apply a
    have hb := D.apply_symm_apply b
    have hsrc := hl z (D.symm a) (D.symm b)
    change ricciTensor _ z _ _ + hessFun _ (⇑(-(f.lift p)) ∘ J) z _ _ = _ at hsrc
    rw [← E.metric_liftMap p, hpot, ricciTensor_localPull, hessFun_localPull,
      localPullMetric_inner] at hsrc
    change mfderiv model model (E.liftMap p) z (D.symm a) = a at ha
    change mfderiv model model (E.liftMap p) z (D.symm b) = b at hb
    simpa only [ha, hb] using hsrc
  refine ⟨⟨hsol, ?_⟩, ?_, ?_⟩
  · intro y
    let p := E.project y
    let z := (A.chart p).origin
    let F := E.project.symm ∘ (A.chart p).project
    have hz : (A.chart p).project z ∈ E.project.target := by
      rw [show (A.chart p).project z = p from A.center p]
      exact E.project.map_source (E.mem_source y)
    have hF := E.coordinates p z hz
    have he : F z = y := (congrArg E.project.symm (A.center p)).trans
      (E.project.left_inv (E.mem_source y))
    have hu : E.potential ∘ F =ᶠ[𝓝 z] (f.lift p) := by
      filter_upwards [(A.chart p).continuous_project.continuousAt.preimage_mem_nhds
        (E.project.open_target.mem_nhds hz)] with w hw
      exact E.potential_symm hw
    have hE := normGradSqFun_eq_of_pullback_inner (g.lift p) E.metric F z
      (hF.mdifferentiableAt (by simp)) (E.inner p z hz)
      (hF.mfderivToContinuousLinearEquiv (by simp)).surjective E.potential
      (E.potential.contMDiff.mdifferentiable (by simp) _)
    have hd := hu.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    simp only [normGradSqFun_def, gradFun_def, hd] at hE
    rw [he] at hE
    rw [← E.scalar_project]
    have H := (hs p).hamilton z
    change g.scalar p + _ = 1 at H
    change g.scalar p + _ = 1
    exact (congrArg (fun t => g.scalar p + t) hE.symm).trans H
  · intro y
    rw [← E.potential_project]
    simpa only [SmoothFunction.lift_apply, A.center] using
      (hs (E.project y)).potential_nonneg (A.chart (E.project y)).origin
  · intro y
    rw [← E.scalar_project]
    exact (hs (E.project y)).scalar_pos _

end SmoothExterior
end BryantOrbifold
