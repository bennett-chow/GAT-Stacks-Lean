/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Fields

/-! # Gradients, corrected fields, and their representations on a regular exterior -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold model ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]

/-- Local gradient naturality when the scalar agrees only near the evaluation point. -/
theorem gradient_of_isometric_germ (g : SmoothRiemannianMetric model M)
    (h : SmoothRiemannianMetric model N) (f : C^∞⟮model, M; ℝ⟯) (q : C^∞⟮model, N; ℝ⟯)
    (F : M → N) (x : M) (hF : IsLocalDiffeomorphAt model model ∞ F x)
    (hg : ∀ v w, g.inner x v w = h.inner (F x)
      (mfderiv model model F x v) (mfderiv model model F x w)) (hf : q ∘ F =ᶠ[𝓝 x] f) :
    mfderiv model model F x (gradFun g f x) = gradFun h q (F x) := by
  have hh := mfderiv_gradientFun_eq_of_pullback_inner g h F x (hF.mdifferentiableAt (by simp))
    hg (hF.mfderivToContinuousLinearEquiv (by simp)).surjective q
    (q.contMDiff.mdifferentiable (by simp) _)
  have he := hf.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
  change mfderiv model model F x (gradFun g (q ∘ F) x) = gradFun h q (F x) at hh
  have hd : mfderiv model 𝓘(ℝ, ℝ) (q ∘ F) x = mfderiv model 𝓘(ℝ, ℝ) f x := by
    ext v
    exact DFunLike.congr_fun he v
  simp only [gradFun_def, hd] at hh
  exact hh

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}

def RiemannianMetric.gradient (g : RiemannianMetric A) (f : SmoothFunction A) : VectorField A where
  lift p := smoothGradientField (g.lift p) (f.lift p)
  natural p q u v T z hz := by
    apply gradient_of_isometric_germ _ _ _ _ T.lift z (T.lift.isLocalDiffeomorphAt model model ∞ hz)
      (g.change_inner p q u v T z hz)
    filter_upwards [T.lift.open_source.mem_nhds hz] with y hy
    exact congrArg f (T.over_base y hy)

def VectorField.corrected (W : VectorField A) (g : RiemannianMetric A) (f : SmoothFunction A)
    (a : ℝ) : VectorField A where
  lift p := correctedRotation (g.lift p) (f.lift p) (W.lift p) a
  natural p q u v T z hz := by
    change mfderiv model model T.lift z (W.lift p z + (-a / 2) • (g.gradient f).lift p z) =
      W.lift q (T.lift z) + (-a / 2) • (g.gradient f).lift q (T.lift z)
    rw [map_add, map_smul, W.natural p q u v T z hz, (g.gradient f).natural p q u v T z hz]

namespace SmoothExterior
variable (E : SmoothExterior g f N)

/-- The smooth exterior expression of the same orbifold vector field. -/
structure VectorRepresentative (W : VectorField A) where
  field : Cₛ^∞⟮model; V, (TangentSpace model : N → Type _)⟯
  agrees : ∀ p (z : (A.chart p).Domain), (A.chart p).project z ∈ E.project.target →
    let F := E.project.symm ∘ (A.chart p).project
    mfderiv model model F z (W.lift p z) = field (F z)

/-- The single smooth exterior expression of the same global two-tensor. -/
structure TensorRepresentative (S : TensorField A) where
  field : Tensor0SField (𝕜 := ℝ) (E := V) (H := V) (I := model) (M := N) ∞ 2
  agrees : ∀ p (z : (A.chart p).Domain), (A.chart p).project z ∈ E.project.target →
    ∀ v w : TangentSpace model z,
    let F := E.project.symm ∘ (A.chart p).project
    S.lift p z (vec2 (I := model) v w) = field (F z)
      (vec2 (I := model) (mfderiv model model F z v) (mfderiv model model F z w))

variable {E}

theorem gradient_agrees (E : SmoothExterior g f N) (p : X) (z : (A.chart p).Domain)
    (hz : (A.chart p).project z ∈ E.project.target) :
    let F := E.project.symm ∘ (A.chart p).project
    mfderiv model model F z ((g.gradient f).lift p z) = gradFun E.metric E.potential (F z) := by
  apply gradient_of_isometric_germ _ _ _ _ _ z (E.coordinates p z hz) (E.inner p z hz)
  filter_upwards [(A.chart p).continuous_project.continuousAt.preimage_mem_nhds
    (E.project.open_target.mem_nhds hz)] with y hy
  exact E.potential_symm hy

def VectorRepresentative.corrected {W : VectorField A} (U : E.VectorRepresentative W) (a : ℝ) :
    E.VectorRepresentative (W.corrected g f a) where
  field := correctedRotation E.metric E.potential U.field a
  agrees p z hz := by
    let F := E.project.symm ∘ (A.chart p).project
    change mfderiv model model F z (W.lift p z + (-a / 2) • (g.gradient f).lift p z) =
      U.field (F z) + (-a / 2) • gradFun E.metric E.potential (F z)
    rw [map_add, map_smul, U.agrees p z hz, E.gradient_agrees p z hz]

variable [T2Space N]

def TensorRepresentative.corrected {S : TensorField A} (U : E.TensorRepresentative S) (a : ℝ) :
    E.TensorRepresentative (S.corrected g a) where
  field := correctedStrain E.metric U.field a
  agrees p z hz v w := by
    let F := E.project.symm ∘ (A.chart p).project
    let O : TopologicalSpace.Opens (A.chart p).Domain := ⟨(A.chart p).project ⁻¹' E.project.target,
      E.project.open_target.preimage (A.chart p).continuous_project⟩
    have hRic := ricci_of_local_isometry (g.lift p) E.metric F O (E.coordinates p)
      (E.inner p) z hz v w
    change S.lift p z (vec2 (I := model) v w) - a * (metricRicci (g.lift p) z _) =
      U.field (F z) (vec2 (I := model) _ _) - a * (metricRicci E.metric (F z) _)
    simp only [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor, hRic, U.agrees p z hz]
    rfl

omit [T2Space N] in
theorem TensorRepresentative.trace_norm_project {S : TensorField A} (U : E.TensorRepresentative S)
    (y : N) : S.trace g (E.project y) = metricTracePair0SAt E.metric (U.field y) ∧
      S.normSq g (E.project y) = normSq0S E.metric y 2 (U.field y) := by
  let p := E.project y
  let z := (A.chart p).origin
  let F := E.project.symm ∘ (A.chart p).project
  have hp : p ∈ E.project.target := E.project.map_source (E.mem_source y)
  have hz : (A.chart p).project z ∈ E.project.target := (A.center p).symm ▸ hp
  have he : F z = y :=
    (congrArg E.project.symm (A.center p)).trans (E.project.left_inv (E.mem_source y))
  have h := trace_norm_of_linear_isometry (g.lift p) E.metric
    ((E.coordinates p z hz).mfderivToContinuousLinearEquiv (by simp))
    (E.inner p z hz) (S.lift p z) (U.field (F z)) (U.agrees p z hz)
  change metricTracePair0SAt (g.lift p) (S.lift p z) =
    metricTracePair0SAt E.metric (U.field (F z)) ∧
    normSq0S (g.lift p) z 2 (S.lift p z) = normSq0S E.metric (F z) 2 (U.field (F z)) at h
  rw [he] at h
  exact h

omit [T2Space N] in
theorem VectorRepresentative.action_project {W : VectorField A} (U : E.VectorRepresentative W)
    (y : N) : W.action f (E.project y) = mvfderiv model E.potential y (U.field y) := by
  let p := E.project y
  let z := (A.chart p).origin
  let F := E.project.symm ∘ (A.chart p).project
  have hz : (A.chart p).project z ∈ E.project.target := (A.center p).symm ▸
    (E.project.map_source (E.mem_source y))
  have hu : E.potential ∘ F =ᶠ[𝓝 z] (f.lift p) := by
    filter_upwards [(A.chart p).continuous_project.continuousAt.preimage_mem_nhds
      (E.project.open_target.mem_nhds hz)] with y hy
    exact E.potential_symm hy
  have hd := hu.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp z (E.potential.contMDiff.mdifferentiable (by simp) _)
    ((E.coordinates p z hz).mdifferentiableAt (by simp))] at hd
  have hh := DFunLike.congr_fun hd (W.lift p z)
  change mfderiv model 𝓘(ℝ, ℝ) E.potential (F z) (mfderiv model model F z (W.lift p z)) =
    mfderiv model 𝓘(ℝ, ℝ) (f.lift p) z (W.lift p z) at hh
  have he : F z = y :=
    (congrArg E.project.symm (A.center p)).trans (E.project.left_inv (E.mem_source y))
  rw [U.agrees p z hz] at hh
  change mfderiv model 𝓘(ℝ, ℝ) E.potential (F z) (U.field (F z)) = _ at hh
  rw [he] at hh
  exact hh.symm

end SmoothExterior
end BryantOrbifold
