/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction
import RicciFlow.Geometry.Hodge.FrameFormEnergy
/-!
# Actual ordinary operators as parallel derivatives plus smooth coframe coefficients

Exact coframe reconstruction differentiates to the genuine induced connection.
The difference between ordinary exterior differentiation and its parallel
alternation is the reciprocal-factorial sum of the form coefficients times the
actual exterior derivatives of the fixed metric coframes. The analogous
codifferential difference is the same sum using their actual codifferentials.

Thus both errors are genuinely zeroth order with smooth coefficients, without
assuming a smooth connection or estimating derivatives of torsion. The negative
sign in prime codifferentiation and the ordered-slot factorial are explicit.
No ambient alternating-map norm is changed.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M]

/-- Exact derivative reconstruction in a parallel smooth orthonormal frame. -/
theorem alternating_eq_sum_coefficients_coframe
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    D.alternating k α x = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      (mvfderiv I (formCoefficient X α v) x).smulRight (coefficientRepresenter g X k v x) := by
  let L : DifferentialForm I M k →ₗ[ℝ]
      (TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
    { toFun a := D.alternating k a x
      map_add' a b := (D.alternating k).isCovariantDerivativeOnUniv.add
        a.mdifferentiableAt b.mdifferentiableAt (Set.mem_univ x)
      map_smul' c a := (D.alternating k).isCovariantDerivativeOnUniv.smul_const
        c a.mdifferentiableAt (Set.mem_univ x) }
  have h := congrArg L (sum_coefficients_coframe g X hframe horth α)
  rw [map_smul, _root_.map_sum] at h
  change (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    D.alternating k (scalarMultiply (formCoefficient X α v) (coefficientRepresenter g X k v)) x =
    D.alternating k α x at h
  simp only [alternating_scalarMultiply_coefficientRepresenter g D X hframe horth hD] at h
  exact h.symm

/-- The ordinary exterior-derivative error has actual smooth zeroth-order coefficients. -/
theorem exteriorDerivative_sub_prime_eq_sum_coframes [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    exteriorDerivative α x - uncurryFin (D.alternating k α x) =
      (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
        formCoefficient X α v x • exteriorDerivative (coefficientRepresenter g X k v) x := by
  let L : DifferentialForm I M (k + 1) →ₗ[ℝ]
      TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    { toFun a := a x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h := congrArg (L.comp (exteriorDerivativeLinearMap (IM := I) k))
    (sum_coefficients_coframe g X hframe horth α)
  rw [map_smul, _root_.map_sum] at h
  change (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    exteriorDerivative (scalarMultiply (formCoefficient X α v) (coefficientRepresenter g X k v)) x =
    exteriorDerivative α x at h
  simp only [exteriorDerivative_scalarMultiply, Finset.sum_add_distrib, smul_add] at h
  rw [← h, alternating_eq_sum_coefficients_coframe g D X hframe horth hD]
  change _ - uncurryFinCLM ((k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      (mvfderiv I (formCoefficient X α v) x).smulRight (coefficientRepresenter g X k v x)) = _
  rw [map_smul, _root_.map_sum]
  simp only [covectorWedge]
  exact add_sub_cancel_right _ _

omit [T2Space M] in
/-- Metric contraction of a scalar differential is insertion by its actual gradient. -/
theorem sum_curryLeft_smulRight_eq_gradient
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (a : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (∑ i, (((mvfderiv I f x).smulRight a) (X i x)).curryLeft (X i x)) =
      a.curryLeft (gradFun g f x) := by
  have hv := sum_inner_smul_eq g X hframe horth x (gradFun g f x)
  have hv' : ∑ i, (mvfderiv I f x (X i x) : ℝ) • X i x = gradFun g f x := by
    simp only [inner_gradFun] at hv
    exact hv
  rw [← hv']
  simp only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.smulRight_apply,
    curryLeft_smul, _root_.smul_apply]

/-- The ordinary codifferential error has actual smooth zeroth-order coefficients. -/
theorem codifferential_add_prime_eq_sum_coframes
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    codifferential g α x +
        (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) =
      ((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
        formCoefficient X α v x • codifferential g (coefficientRepresenter g X (k + 1) v) x := by
  let L : DifferentialForm I M k →ₗ[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    { toFun a := a x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h := congrArg (L.comp (codifferentialLinear g k))
    (sum_coefficients_coframe g X hframe horth α)
  rw [map_smul, _root_.map_sum] at h
  change ((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
    codifferential g (scalarMultiply (formCoefficient X α v)
      (coefficientRepresenter g X (k + 1) v)) x = codifferential g α x at h
  simp only [codifferential_scalarMultiply, Finset.sum_sub_distrib, smul_sub] at h
  rw [← h, alternating_eq_sum_coefficients_coframe g D X hframe horth hD]
  have hsum (A : (Fin (k + 1) → ι) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
      (∑ v, A v).curryLeft = ∑ v, (A v).curryLeft := by
    simpa only [LinearIsometry.coe_toLinearMap, curryLeftLI_apply] using _root_.map_sum
      (curryLeftLI (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (n := k)).toLinearMap A Finset.univ
  simp only [_root_.smul_apply, _root_.sum_apply, curryLeft_smul, hsum,
    ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [sum_curryLeft_smulRight_eq_gradient g X hframe horth]
  abel
end DifferentialGeometry.Geometry.Hodge.Frame
