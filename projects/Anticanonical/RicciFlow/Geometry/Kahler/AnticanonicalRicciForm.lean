/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalRegularity
import RicciFlow.Geometry.Kahler.AnticanonicalTraceDerivative
import RicciFlow.Geometry.Kahler.AnticanonicalCurvature
import RicciFlow.Geometry.Connection.ScalarFrameCurvature

/-! # Curvature of the actual anticanonical connection

The globally defined first-order operator is evaluated through its genuine smooth
bundle connection form. Its intrinsic curvature equals the determinant action
of tangent curvature and hence minus i times the Ricci form.
-/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M]
attribute [local instance] IsManifold.complexToReal

/-- In a tangent chart, intrinsic line curvature is the actual complex tangent curvature trace. -/
theorem anticanonicalConnection_curvature_eq_trace_smooth
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hJ : IsComplexParallel g) (p : M)
    {X Y : ∀ y, TangentSpace 𝓘(ℝ, E) y} {x : M} (hx : x ∈ (chartAt E p).source)
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y))
    (u : AnticanonicalBundle E M x) :
    letI := anticanonicalConnection_smooth hJ
    riemannOp (anticanonicalConnection g) x (X x) (Y x) u =
      LinearMap.trace ℂ E (complexCurvatureEndomorphism g hJ x (X x) (Y x)) • u := by
  let := anticanonicalConnection_smooth hJ
  let e := anticanonicalTrivialization E M p
  have : e.IsLinear ℝ := by dsimp [e]; infer_instance
  have : e.IsLinear ℂ := by dsimp [e]; infer_instance
  have hb : x ∈ e.baseSet := by simpa [e, anticanonicalTrivialization] using hx
  have ha : ∀ y ∈ e.baseSet, ∀ U v,
      (anticanonicalConnection g).connectionForm e y U v =
        leviCivitaDeterminantForm g p y U • v := by
    intro y hy U v
    exact anticanonicalConnection_form hJ p (by simpa [e, anticanonicalTrivialization] using hy) U v
  let v : AnticanonicalModel E := e.continuousLinearMapAt
    (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) ℝ x u
  have h := RicciFlow.Geometry.Connection.riemannOp_frame_scalar
    (F := AnticanonicalModel E) (V := AnticanonicalBundle E M)
    (anticanonicalConnection g) e (leviCivitaDeterminantForm g p) ha hb hX hY
    (leviCivitaDeterminantForm_mdifferentiableAt g p hx hX)
    (leviCivitaDeterminantForm_mdifferentiableAt g p hx hY)
    v
  dsimp only [v] at h
  rw [e.symmL_continuousLinearMapAt (R := ℝ)
      (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) hb u,
    ← complexCurvatureTrace_eq_derivative g hJ p hx hX hY] at h
  let L : AnticanonicalBundle E M x →L[ℝ] AnticanonicalModel E :=
    e.continuousLinearMapAt (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) ℝ x
  let C : AnticanonicalBundle E M x →L[ℂ] AnticanonicalModel E :=
    e.continuousLinearMapAt (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) ℂ x
  have hr (s : AnticanonicalBundle E M x) : L s = C s := by
    change e.linearMapAt (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) ℝ x s =
      e.linearMapAt (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) ℂ x s
    exact (congrFun (e.coe_linearMapAt_of_mem (R := ℝ)
      (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) hb) s).trans
      (congrFun (e.coe_linearMapAt_of_mem (R := ℂ)
        (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) hb) s).symm
  have hsmul (z : ℂ) : L (z • u) = z • L u :=
    (hr _).trans ((C.map_smul z u).trans (congrArg (fun v => z • v) (hr u).symm))
  have heq := e.coe_continuousLinearEquivAt_eq (R := ℝ)
    (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) hb
  apply (e.continuousLinearEquivAt (F := AnticanonicalModel E)
    (E := AnticanonicalBundle E M) ℝ x hb).injective
  exact (congrFun heq _).trans (h.trans ((hsmul _).symm.trans (congrFun heq _).symm))

/-- Intrinsic curvature of the global anticanonical connection is complex tangent trace. -/
theorem anticanonicalConnection_curvature_eq_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hJ : IsComplexParallel g)
    (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) (u : AnticanonicalBundle E M x) :
    letI := anticanonicalConnection_smooth hJ
    riemannOp (anticanonicalConnection g) x X Y u =
      LinearMap.trace ℂ E (complexCurvatureEndomorphism g hJ x X Y) • u := by
  have h := anticanonicalConnection_curvature_eq_trace_smooth g hJ x (mem_chart_source E x)
    (smoothExtensionTangent_contMDiff x X) (smoothExtensionTangent_contMDiff x Y) u
  simpa only [smoothExtensionTangent_eq] using h

/-- Intrinsic curvature agrees with the insertion-derived determinant representation. -/
theorem anticanonicalConnection_curvature_eq_action
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hJ : IsComplexParallel g)
    (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) (u : AnticanonicalBundle E M x) :
    letI := anticanonicalConnection_smooth hJ
    riemannOp (anticanonicalConnection g) x X Y u = anticanonicalCurvatureAction hJ x X Y u := by
  have h := congrArg
    (fun A : AnticanonicalBundle E M x →L[ℂ] AnticanonicalBundle E M x => A u)
    (anticanonicalCurvatureAction_eq_trace hJ x X Y)
  exact (anticanonicalConnection_curvature_eq_trace g hJ x X Y u).trans h.symm

/-- With the project's curvature and Ricci-form conventions, anticanonical curvature is `-iρ`. -/
theorem anticanonicalConnection_curvature_eq_neg_I_mul_ricciForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsHermitian g) (hJ : IsComplexParallel g)
    (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) (u : AnticanonicalBundle E M x) :
    letI := anticanonicalConnection_smooth hJ
    riemannOp (anticanonicalConnection g) x X Y u =
      (-Complex.I * (ricciForm g x X Y : ℂ)) • u := by
  exact (anticanonicalConnection_curvature_eq_trace g hJ x X Y u).trans
    (congrArg (fun z : ℂ => z • u)
      (complexCurvatureTrace_eq_neg_I_mul_ricciForm hg hJ x X Y))

end RicciFlow.Geometry.Kahler
