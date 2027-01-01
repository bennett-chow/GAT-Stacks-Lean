/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.TensorNaturality
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CorrectedField
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner

/-! # Orbifold vector fields, covariant two-tensors, and intrinsic scalar operations
The transition laws apply to all changes, including the elements of chart isotropy.
Scalar actions, tensor traces, and squared norms descend from the full smooth lifts. -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- A smooth scalar descends as soon as its local representatives agree at the two
lifts over every specified change of charts. -/
def SmoothFunction.ofLifts (L : ∀ p, C^∞⟮model, (A.chart p).Domain; ℝ⟯)
    (h : ∀ p q u v, Change (A.chart p) (A.chart q) u v → L p u = L q v) : SmoothFunction A where
  value p := L p (A.chart p).origin
  smooth_lift p := by
    have he (z : (A.chart p).Domain) :
        L ((A.chart p).project z) (A.chart ((A.chart p).project z)).origin = L p z := by
      obtain ⟨T⟩ := A.compatible p _ z _ (A.center ((A.chart p).project z)).symm
      exact (h p _ z _ T).symm
    exact (L p).contMDiff.congr fun z => (he z)

theorem SmoothFunction.ofLifts_project (L : ∀ p, C^∞⟮model, (A.chart p).Domain; ℝ⟯)
    (h : ∀ p q u v, Change (A.chart p) (A.chart q) u v → L p u = L q v)
    (p : X) (z : (A.chart p).Domain) :
    ofLifts L h ((A.chart p).project z) = L p z := by
  obtain ⟨T⟩ := A.compatible p _ z _ (A.center ((A.chart p).project z)).symm
  exact (h p _ z _ T).symm

/-- A smooth orbifold tangent section. -/
structure VectorField (A : Atlas X) where
  lift : ∀ p, Cₛ^∞⟮model; V, (TangentSpace model : (A.chart p).Domain → Type _)⟯
  natural : ∀ p q u v (T : Change (A.chart p) (A.chart q) u v), ∀ z ∈ T.lift.source,
    mfderiv model model T.lift z (lift p z) = lift q (T.lift z)

/-- A smooth orbifold covariant two-tensor, compatible on both arguments. -/
structure TensorField (A : Atlas X) where
  lift : ∀ p, Tensor0SField (𝕜 := ℝ) (E := V) (H := V) (I := model)
    (M := (A.chart p).Domain) ∞ 2
  natural : ∀ p q u v (T : Change (A.chart p) (A.chart q) u v), ∀ z ∈ T.lift.source,
    ∀ a b : TangentSpace model z, lift p z (vec2 (I := model) a b) =
      lift q (T.lift z) (vec2 (I := model) (mfderiv model model T.lift z a)
        (mfderiv model model T.lift z b))

theorem VectorField.action_change (W : VectorField A) (f : SmoothFunction A) (p q : X) (u v)
    (T : Change (A.chart p) (A.chart q) u v) :
    mvfderiv model (f.lift p) u (W.lift p u) = mvfderiv model (f.lift q) v (W.lift q v) := by
  have he : (f.lift q ∘ T.lift) =ᶠ[𝓝 u] f.lift p := by
    filter_upwards [T.lift.open_source.mem_nhds T.source] with z hz
    exact congrArg f (T.over_base z hz)
  have hd := he.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp u ((f.lift q).contMDiff.mdifferentiable (by simp) _)
    (T.lift.mdifferentiableAt (by simp) T.source)] at hd
  have hh := DFunLike.congr_fun hd (W.lift p u)
  change mfderiv model 𝓘(ℝ, ℝ) (f.lift q) (T.lift u)
    (mfderiv model model T.lift u (W.lift p u)) = mfderiv model 𝓘(ℝ, ℝ) (f.lift p) u _ at hh
  rw [W.natural p q u v T u T.source, T.at_base] at hh
  exact hh.symm

/-- The derivative of an orbifold function along a genuine smooth vector field. -/
def VectorField.action (W : VectorField A) (f : SmoothFunction A) : SmoothFunction A :=
  SmoothFunction.ofLifts (fun p => ⟨tangentSectionAction (W.lift p) (f.lift p),
    tangentSectionAction_contMDiff _ (f.lift p).contMDiff⟩) (W.action_change f)

theorem VectorField.action_project (W : VectorField A) (f : SmoothFunction A) (p : X)
    (z : (A.chart p).Domain) : W.action f ((A.chart p).project z) =
      mvfderiv model (f.lift p) z (W.lift p z) :=
  SmoothFunction.ofLifts_project _ _ p z

theorem TensorField.trace_norm_change (S : TensorField A) (g : RiemannianMetric A)
    (p q : X) (u v) (T : Change (A.chart p) (A.chart q) u v) :
    metricTracePair0SAt (g.lift p) (S.lift p u) = metricTracePair0SAt (g.lift q) (S.lift q v) ∧
    normSq0S (g.lift p) u 2 (S.lift p u) = normSq0S (g.lift q) v 2 (S.lift q v) := by
  have hL := T.lift.isLocalDiffeomorphAt model model ∞ T.source
  have h := trace_norm_of_linear_isometry (g.lift p) (g.lift q)
    (hL.mfderivToContinuousLinearEquiv (by simp))
    (g.change_inner p q u v T u T.source) (S.lift p u) (S.lift q (T.lift u))
    (S.natural p q u v T u T.source)
  rwa [T.at_base] at h

/-- The inverse-metric trace of a smooth covariant two-tensor. -/
def TensorField.trace (S : TensorField A) (g : RiemannianMetric A) : SmoothFunction A :=
  SmoothFunction.ofLifts (fun p => tensorTrace (g.lift p) (S.lift p))
    (fun p q u v T => (S.trace_norm_change g p q u v T).1)

/-- The Hilbert–Schmidt norm squared, without any square-root regularity requirement. -/
def TensorField.normSq (S : TensorField A) (g : RiemannianMetric A) : SmoothFunction A :=
  SmoothFunction.ofLifts (fun p => ⟨fun z => normSq0S (g.lift p) z 2 (S.lift p z),
    inner0S_contMDiff _ (S.lift p) (S.lift p)⟩)
    (fun p q u v T => (S.trace_norm_change g p q u v T).2)

theorem TensorField.trace_project (S : TensorField A) (g : RiemannianMetric A) (p : X)
    (z : (A.chart p).Domain) : S.trace g ((A.chart p).project z) =
      metricTracePair0SAt (g.lift p) (S.lift p z) :=
  SmoothFunction.ofLifts_project _ _ p z

theorem TensorField.normSq_project (S : TensorField A) (g : RiemannianMetric A) (p : X)
    (z : (A.chart p).Domain) : S.normSq g ((A.chart p).project z) =
      normSq0S (g.lift p) z 2 (S.lift p z) :=
  SmoothFunction.ofLifts_project _ _ p z

/-- Ricci correction is itself a genuine smooth orbifold tensor. -/
def TensorField.corrected (S : TensorField A) (g : RiemannianMetric A) (a : ℝ) : TensorField A where
  lift p := correctedStrain (g.lift p) (S.lift p) a
  natural p q u v T z hz v₁ v₂ := by
    let U : TopologicalSpace.Opens (A.chart p).Domain := ⟨T.lift.source, T.lift.open_source⟩
    have hRic := ricci_of_local_isometry (g.lift p) (g.lift q) T.lift U
      (fun _ hw => T.lift.isLocalDiffeomorphAt model model ∞ hw) (g.change_inner p q u v T)
      z hz v₁ v₂
    change S.lift p z (vec2 (I := model) v₁ v₂) - a * (metricRicci (g.lift p) z _) =
      S.lift q (T.lift z) (vec2 (I := model) _ _) - a * (metricRicci (g.lift q) (T.lift z) _)
    simp only [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor, hRic,
      S.natural p q u v T z hz]

end BryantOrbifold
