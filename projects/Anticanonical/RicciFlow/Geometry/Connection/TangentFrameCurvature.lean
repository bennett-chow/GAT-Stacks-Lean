import DifferentialGeometry.Geometry.Connection.ConnectionForm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

/-! # Intrinsic curvature in a locally constant bundle frame

The curvature of the actual covariant derivative is expanded in a bundle
trivialization on a smooth section whose frame coordinates are locally constant.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold Topology ContDiff
namespace RicciFlow.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ F] in
private theorem mvfderiv_congr {f g : M → F} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] in
private theorem coord_cov_const (cov : CovariantDerivative I F V)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    {Z : ∀ y, V y} {x : M} (hx : x ∈ e.baseSet)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) x)
    {v : F} (hcoord : (fun y => e.continuousLinearMapAt ℝ y (Z y)) =ᶠ[𝓝 x]
      (fun _ => v)) (X : TangentSpace I x) :
    e.continuousLinearMapAt ℝ x (cov Z x X) = cov.connectionForm e x X v := by
  rw [cov.covariant_derivative_coord e hx hZ X, mvfderiv_congr hcoord,
    mvfderiv_const, zero_apply, zero_add, hcoord.eq_of_nhds]

/-- Curvature of the actual connection, in a locally constant frame section.
The derivative terms include derivatives of the vector fields, and the final
bracket term removes these when expanded in a coordinate frame. -/
theorem riemannOp_coord_of_locallyConstant (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    {X Y : ∀ y, TangentSpace I y} {Z : ∀ y, V y} {x : M}
    (hx : x ∈ e.baseSet)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% Z))
    {v : F} (hcoord : (fun y => e.continuousLinearMapAt ℝ y (Z y)) =ᶠ[𝓝 x]
      (fun _ => v)) :
    e.continuousLinearMapAt ℝ x (riemannOp cov x (X x) (Y x) (Z x)) =
      mvfderiv I (fun y => cov.connectionForm e y (Y y) v) x (X x) -
        mvfderiv I (fun y => cov.connectionForm e y (X y) v) x (Y x) +
      cov.connectionForm e x (X x) (cov.connectionForm e x (Y x) v) -
        cov.connectionForm e x (Y x) (cov.connectionForm e x (X x) v) -
      cov.connectionForm e x (VectorField.mlieBracket I X Y x) v := by
  have hcov (W : ∀ y, TangentSpace I y) :
      (fun y => e.continuousLinearMapAt ℝ y (covApply cov W Z y)) =ᶠ[𝓝 x]
        (fun y => cov.connectionForm e y (W y) v) := by
    filter_upwards [e.open_baseSet.mem_nhds hx, hcoord.eventually_nhds] with y hy hc
    exact coord_cov_const cov e hy (hZ.mdifferentiable (by simp) y) hc (W y)
  have hXZ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (covApply cov X Z)) x :=
    covApply_mdifferentiableAt_local (hX.mdifferentiable (by simp) x) (by simpa using hZ)
  have hYZ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (covApply cov Y Z)) x :=
    covApply_mdifferentiableAt_local (hY.mdifferentiable (by simp) x) (by simpa using hZ)
  rw [riemannOp_apply_smooth cov hX hY hZ, riemannSec_def, map_sub, map_sub,
    cov.covariant_derivative_coord e hx hYZ, cov.covariant_derivative_coord e hx hXZ,
    coord_cov_const cov e hx (hZ.mdifferentiable (by simp) x) hcoord,
    mvfderiv_congr (hcov Y), mvfderiv_congr (hcov X),
    (hcov Y).eq_of_nhds, (hcov X).eq_of_nhds]
  abel

/-- The intrinsic curvature formula for an arbitrary fixed coordinate vector.
Smooth localization supplies a genuine global section agreeing with the local frame. -/
theorem riemannOp_frame (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    {X Y : ∀ y, TangentSpace I y} {x : M} (hx : x ∈ e.baseSet)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (v : F) :
    e.continuousLinearMapAt ℝ x
        (riemannOp cov x (X x) (Y x) (e.symmL ℝ x v)) =
      mvfderiv I (fun y => cov.connectionForm e y (Y y) v) x (X x) -
        mvfderiv I (fun y => cov.connectionForm e y (X y) v) x (Y x) +
      cov.connectionForm e x (X x) (cov.connectionForm e x (Y x) v) -
        cov.connectionForm e x (Y x) (cov.connectionForm e x (X x) v) -
      cov.connectionForm e x (VectorField.mlieBracket I X Y x) v := by
  have hs : ∀ _ : Unit, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (T% (fun y => e.symmL ℝ y v)) e.baseSet := by
    intro _ y hy
    apply ContMDiffAt.contMDiffWithinAt
    rw [e.contMDiffAt_section_iff hy]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz]
    exact e.continuousLinearMapAt_symmL hz v
  obtain ⟨Z, hZ⟩ := exists_contMDiffSection_eqOn_nhd hs e.open_baseSet hx
  have hc : (fun y => e.continuousLinearMapAt ℝ y (Z () y)) =ᶠ[𝓝 x] (fun _ => v) := by
    filter_upwards [hZ, e.open_baseSet.mem_nhds hx] with y hy hb
    rw [hy (), e.continuousLinearMapAt_symmL hb]
  have h := riemannOp_coord_of_locallyConstant cov e hx hX hY (Z ()).contMDiff hc
  rw [(hZ.self_of_nhds) ()] at h
  exact h

end RicciFlow.Geometry.Connection
