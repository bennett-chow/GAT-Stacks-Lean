/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.InverseDual
import RicciFlow.Geometry.Metric.CotangentTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.MetricGauge
import DifferentialGeometry.Analysis.Calculus.FiniteDimension
import DifferentialGeometry.Tensor.Exterior.Cotangent

/-!
# Uhlenbeck transport and its cotangent equation

The tangent gauge is constructed by the pinned bundle ODE theorem. The
inverse-dual transport has the negative Ricci generator, retains one-sided
endpoint derivatives, and preserves the actual cotangent metric. The arbitrary
interval formulation applies to closed time slabs as well as open intervals.
-/

noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Metric RicciFlow.Analysis.ODE
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A constructed smooth Ricci-flow gauge, together with the evaluated
cotangent ODE and preservation of the cotangent metric. Cotangent transport
is explicitly the inverse dual of the returned tangent gauge. -/
theorem exists_uhlenbeck_gauge_with_cotangent_equation
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (hflow : ∀ r ∈ J, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) J r) :
    ∃ U : ℝ → ∀ x, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      (∀ x, U t₀ x = ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (U p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
        (J ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (U p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
        (J ×ˢ (univ : Set M)) ∧
      (∀ x v, ∀ r ∈ J, HasDerivWithinAt (fun q => U q x v)
        (ricciSharp (g r) x (U r x v)) J r) ∧
      (∀ r ∈ J, ∀ x v w, (g r).inner x (U r x v) (U r x w) =
        (g t₀).inner x v w) ∧
      (∀ r ∈ J, ∀ x (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x),
        HasDerivWithinAt (fun q => α ((U q x).symm v))
          (-α ((U r x).symm (ricciSharp (g r) x v))) J r) ∧
      ∀ r ∈ J, ∀ x (α β : Module.Dual ℝ (TangentSpace I x)),
        (g r).inner x
          (metricSharp (g r) x ((U r x).toLinearEquiv.symm.dualMap α))
          (metricSharp (g r) x ((U r x).toLinearEquiv.symm.dualMap β)) =
        (g t₀).inner x (metricSharp (g t₀) x α) (metricSharp (g t₀) x β) := by
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => (⟨x, ContinuousLinearMap.id ℝ (TangentSpace I x)⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) :=
    contMDiff_id.clm_bundle_id
  obtain ⟨U, hinit, hsmooth, hinv, hode, hiso⟩ :=
    exists_uhlenbeck_isometry_on_interval_of_hasDerivWithinAt hJ ht₀ g hg hflow
      (g t₀).toRiemannianMetric
      (fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) hid
      (fun _ _ _ => rfl)
  refine ⟨U, hinit, hsmooth, hinv, hode, hiso, ?_, ?_⟩
  · intro r hr x α v
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hu : HasDerivWithinAt (fun q => (U q x).toContinuousLinearMap)
        ((ricciSharp (g r) x).comp (U r x).toContinuousLinearMap) J r := by
      apply hasDerivWithinAt_clm_apply.mpr
      exact fun w => hode x w r hr
    exact inverseDual_hasDerivWithinAt_of_linear_evolution (fun q => U q x)
      (ricciSharp (g r) x) hu α v
  · intro r hr x α β
    exact dualMap_symm_cotangent_isometry (g t₀) (g r) (U r x).toLinearEquiv
      (hiso r hr x) α β

section Regularity

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Smooth covector sections stay jointly smooth after inverse-dual transport.
This is a bundle statement; no global frame is assumed. -/
theorem inverseDual_section_contMDiffOn
    {J : Set ℝ} (U : ℝ → ∀ x, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, (U p.1 p.2).symm.toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (J ×ˢ (univ : Set M)))
    (α : ∀ x, TangentSpace I x →L[ℝ] ℝ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (α x))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (α p.2).comp (U p.1 p.2).symm.toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x)))
      (J ×ˢ (univ : Set M)) := by
  intro p hp
  have hproj : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) :=
    contMDiff_snd
  exact ContMDiffWithinAt.clm_bundle_comp (F₃ := ℝ) (V₃ := Bundle.Trivial M ℝ)
    (((hα.comp hproj) p).contMDiffWithinAt) (hinv p hp)

end Regularity

/-- The dual action of the Ricci endomorphism agrees with the cotangent
curvature convention Ric(sharp(alpha),v) used in the one-form heat equation. -/
theorem ricci_covector_action (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    α (ricciSharp g x v) = ricciTensor g x (metricSharp g x α.toLinearMap) v := by
  calc
    _ = g.inner x (metricSharp g x α.toLinearMap) (ricciSharp g x v) :=
      (inner_metricSharp g x α.toLinearMap _).symm
    _ = ricciTensor g x v (metricSharp g x α.toLinearMap) :=
      inner_ricciSharp_right g x v _
    _ = _ := ricciTensor_symm g x v _

end RicciFlow.Geometry.Flow
