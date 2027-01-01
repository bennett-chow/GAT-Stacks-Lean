/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatContact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.CenterBands
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.UnderlyingSegments
import RicciFlow.Geometry.Metric.EuclideanDistance
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # A source with trivial isotropy everywhere is an ordinary smooth source -/
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- When every local group is trivial, the full regular locus is the underlying orbifold space. -/
def Atlas.homeomorphOfAllRegular (A : Atlas X) (h : ∀ p, A.Regular p) : A.regularOpen ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x,h x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

variable [SecondCountableTopology X]

local instance : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _

private theorem regularSourceNontrivial (H : CylindricalModel g f) (h : ∀ p, A.Regular p) :
    ¬ ∃ E : A.regularOpen ≃ₘ⟮model, model⟯ V,
      Diffeomorph.pullbackMetricCross (euclideanMetric (E := V)) E = g.regularMetric := by
  rintro ⟨E,hE⟩
  let T := A.homeomorphOfAllRegular h
  apply H.nontrivial.false
  refine ⟨T.symm.trans E.toHomeomorph,h,fun x y => ?_,fun p => ?_,fun p z v w => ?_⟩
  · rw [← H.length]
    change edist (T.symm x).val (T.symm y).val = edist (E (T.symm x)) (E (T.symm y))
    rw [← g.regularEDist_eq_ambient H.length H.exists_arclength_segment (T.symm x) (T.symm y),
      ← hE, riemannianEDistOf_pullbackMetricCross,
      RicciFlow.Geometry.riemannianEDistOf_euclideanMetric]
  · change IsLocalDiffeomorph model model ∞ (E ∘ A.regularParam (T.symm p))
    exact isLocalDiffeomorph_comp E.isLocalDiffeomorph (A.regularParam_local (T.symm p))
  · let x : A.regularOpen := ⟨p,h p⟩
    let F := A.regularParam x
    change (g.lift p).inner z v w = (euclideanMetric (E := V)).inner (E (F z))
      (mfderiv model model (E ∘ F) z v) (mfderiv model model (E ∘ F) z w)
    have hF := (A.regularParam_local x z).mdifferentiableAt (by simp)
    have hEF := mfderiv_comp z (E.contMDiff.mdifferentiableAt (x := F z) (by simp)) hF
    change mfderiv model model (E ∘ F) z = _ at hEF
    rw [hEF]
    have hh := (g.regularMetric_param x z v w).symm
    rw [← hE,Diffeomorph.pullbackMetricCross_inner] at hh
    exact hh

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Passing to the full regular locus transports the actual kernel and the negatively
pointed tangent, as well as completeness, Euclidean exclusion, and the steady equation. -/
theorem CylindricalModel.smoothModel_of_all_regular (H : CylindricalModel g f)
    (h : ∀ p, A.Regular p) : SmoothCylindricalModel g.regularMetric f.regularPotential := by
  let T := A.homeomorphOfAllRegular h
  refine ⟨T.connectedSpace_iff.2 H.connected,?_,?_,
    RiemannianMetric.steady_regular_of_lifts H.steady,
    regularSourceNontrivial H h,?_⟩
  · let _ := H.noncompact
    exact T.symm.isClosedEmbedding.noncompactSpace
  · constructor
    let _ : RiemannianBundle (fun x : A.regularOpen => TangentSpace model x) :=
      ⟨g.regularMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle V (fun x : A.regularOpen => TangentSpace model x) :=
      ⟨⟨g.regularMetric.inner,g.regularMetric.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
    let Λ : EMetricSpace A.regularOpen := EMetricSpace.ofRiemannianMetric model _
    let _ : PseudoEMetricSpace A.regularOpen := Λ.toPseudoEMetricSpace
    let _ : UniformSpace A.regularOpen := Λ.toUniformSpace
    have hI : Isometry (T : A.regularOpen → X) := fun x y =>
      (g.regularEDist_eq_ambient H.length H.exists_arclength_segment x y).symm
    exact (hI.isUniformInducing.completeSpace_congr T.surjective).2 H.complete
  · have hdist : (fun x y : A.regularOpen => g.lengthEDist (T x) (T y)) =
        riemannianEDistOf g.regularMetric := by
      funext x y
      exact ((H.length _ _).symm).trans
        (g.regularEDist_eq_ambient H.length H.exists_arclength_segment x y).symm
    rw [← hdist]
    apply H.limits.pull_homeomorph T
    · intro φ
      constructor
      · intro hφ
        let u : SmoothFunction A := ⟨φ ∘ T.symm,hφ⟩
        exact u.regularPotential.contMDiff
      · intro hφ p
        exact hφ.comp (A.regularParam_local (T.symm p)).contMDiff
    · intro φ hφ y
      let β : C^∞⟮model,A.regularOpen; ℝ⟯ := ⟨φ,hφ⟩
      let γ : C^∞⟮model, (A.chart y.val).Domain; ℝ⟯ :=
        ⟨β ∘ A.regularParam y,β.contMDiff.comp (A.regularParam_local y).contMDiff⟩
      exact (steadyHeatOperator_eq_weighted (g.lift y.val) (f.lift y.val) γ _).trans
        ((g.weighted_regularParam f y β).trans (steadyHeatOperator_eq_weighted _ _ β y).symm)

end BryantOrbifold
