/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.FieldRestriction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicStrain
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov

/-! # The Lie derivative of an orbifold metric along a global vector field

On each local isometry the metric-dual one-forms agree under pullback. Taking
one covariant derivative and symmetrizing gives a genuine orbifold tensor,
including on the whole domain of any uniformizer at a singular point.
-/

noncomputable section
open Set Filter Manifold Bundle BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.DeTurck
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold model ∞ M]
  [T3Space M] [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N] [T3Space N]

set_option backward.isDefEq.respectTransparency false in
/-- The strain of a vector field intertwines local isometries on open sets on
which their actual differential intertwines the vector fields. -/
theorem vectorStrain_of_local_isometry (g : SmoothRiemannianMetric model M)
    (h : SmoothRiemannianMetric model N) (F : M → N) (O : TopologicalSpace.Opens M)
    (hF : ∀ x ∈ O, IsLocalDiffeomorphAt model model ∞ F x)
    (hg : ∀ x ∈ O, ∀ v w : TangentSpace model x,
      g.inner x v w = h.inner (F x) (mfderiv model model F x v) (mfderiv model model F x w))
    (U : Cₛ^∞⟮model; V, (TangentSpace model : M → Type _)⟯)
    (W : Cₛ^∞⟮model; V, (TangentSpace model : N → Type _)⟯)
    (hUW : ∀ x ∈ O, mfderiv model model F x (U x) = W (F x))
    (x : M) (hx : x ∈ O) (v w : TangentSpace model x) :
    vectorStrainField g U x (vec2 (I := model) v w) =
      vectorStrainField h W (F x) (vec2 (I := model)
        (mfderiv model model F x v) (mfderiv model model F x w)) := by
  let G := F ∘ (Subtype.val : O → M)
  have hG : IsLocalDiffeomorph model model ∞ G := isLocalDiffeomorph_restrict_open O
    (fun z => hF z z.property)
  have hd (z : O) (a : TangentSpace model z) :
      mfderiv model model G z a = mfderiv model model F z.val a := by
    change mfderiv model model (F ∘ Subtype.val) z a = _
    rw [mfderiv_comp z ((hF z.val z.property).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val (I := model) O z).mdifferentiableAt (by simp))]
    change mfderiv model model F z.val (mfderiv model model (Subtype.val : O → M) z a) = _
    exact congrArg (mfderiv model model F z.val) (mfderiv_subtype_val_apply O z a)
  have he : localPullMetric h G hG = g.restrictOpen O := by
    apply SmoothRiemannianMetric.ext_inner
    intro z a b
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner, hd, hd]
    exact (hg z.val z.property a b).symm
  let A := metricDualOneForm g U
  let B := metricDualOneForm h W
  let A' := restrictOpen0S 1 (V := O) A
  have hab (z : O) (vs : Fin 1 → TangentSpace model z) :
      A' z vs = B (G z) (fun i => mfderiv model model G z (vs i)) := by
    have hv : vs = fun _ => vs 0 := funext fun i => congrArg vs (Subsingleton.elim i 0)
    rw [hv]
    change metricDualOneForm g U z.val (fun _ => vs 0) =
      metricDualOneForm h W (G z) (fun _ => mfderiv model model G z (vs 0))
    rw [metricDualOneForm_apply, metricDualOneForm_apply, hd, hg _ z.property, hUW _ z.property]
    rfl
  have hj (a b : TangentSpace model x) :
      metricNabla0S g A x (vec2 (I := model) a b) =
        metricNabla0S h B (F x) (vec2 (I := model)
          (mfderiv model model F x a) (mfderiv model model F x b)) := by
    let z : O := ⟨x, hx⟩
    let s : Fin 2 → TangentSpace model z := vec2 (I := model) a b
    have H := Tensor.iter_cov_localPullMetric h G hG A' B hab 1 z s
    rw [he, Tensor.iter_cov_restrict_open] at H
    apply H.trans
    apply congrArg (metricNabla0S h B (F x))
    funext i
    fin_cases i <;> exact hd z _
  rw [vectorStrainField_realizes, vectorStrainField_realizes,
    lieDerivMetric_eq_symm_metricNabla, lieDerivMetric_eq_symm_metricNabla]
  exact congrArg₂ (· + ·) (hj v w) (hj w v)

variable {X : Type*} [TopologicalSpace X] {A : Atlas X} {g : RiemannianMetric A}
  {f : SmoothFunction A}

/-- The global orbifold strain, obtained by symmetrizing the covariant derivative
of the metric dual on every uniformizer. -/
def VectorField.strain (W : VectorField A) (g : RiemannianMetric A) : TensorField A where
  lift p := vectorStrainField (g.lift p) (W.lift p)
  natural p q u v T z hz a b := vectorStrain_of_local_isometry _ _ T.lift
    ⟨T.lift.source, T.lift.open_source⟩ (fun _ h => T.lift.isLocalDiffeomorphAt model model ∞ h)
    (g.change_inner p q u v T) _ _ (W.natural p q u v T) z hz a b

theorem VectorField.strain_realizes (W : VectorField A) (g : RiemannianMetric A)
    (p : X) (z : (A.chart p).Domain) (a b : TangentSpace model z) :
    (W.strain g).lift p z (vec2 (I := model) a b) =
      lieDerivMetric (g.lift p) (W.lift p) z a b :=
  vectorStrainField_realizes _ _ _ _

/-- The smooth exterior realization of the global strain for any compatible
representative of the original vector field. -/
def SmoothExterior.VectorRepresentative.strain {E : SmoothExterior g f N} {W : VectorField A}
    (Y : E.VectorRepresentative W) : E.TensorRepresentative (W.strain g) where
  field := vectorStrainField E.metric Y.field
  agrees p z hz a b := vectorStrain_of_local_isometry _ _ (E.project.symm ∘ (A.chart p).project)
    ⟨(A.chart p).project ⁻¹' E.project.target, E.project.open_target.preimage
      (A.chart p).continuous_project⟩ (E.coordinates p) (E.inner p) _ _ (Y.agrees p) z hz a b

theorem SmoothExterior.VectorRepresentative.strain_realizes {E : SmoothExterior g f N}
    {W : VectorField A} (Y : E.VectorRepresentative W) (y : N) (a b : TangentSpace model y) :
    Y.strain.field y (vec2 (I := model) a b) = lieDerivMetric E.metric Y.field y a b :=
  vectorStrainField_realizes _ _ _ _

end BryantOrbifold
