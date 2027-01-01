/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoefficientDerivatives
import RicciFlow.Geometry.Hodge.ScalarMultiplyL2
import RicciFlow.Geometry.Hodge.CovectorWedge
import RicciFlow.Geometry.Hodge.Insertion
/-!
# Actual first derivatives of coefficient-times-form products on completed H1

The ordinary exterior derivative and codifferential of a coefficient times a
fixed smooth form extend to continuous maps on the actual frame H1 completion.
They are constructed from the actual L2 coefficient value and first derivative
jet, smooth fixed-form multiplication, and the geometric product rules. The
codifferential has the negative gradient insertion sign. No connection, torsion
bound, or smoothness of the completed unknown is assumed. Bounds depend on the
fixed smooth geometry; this is not a collapse-uniform derivative estimate.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private def metricCovector (g : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun x : M => TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun x := g.inner x (Y x)
  contMDiff_toFun := g.contMDiff.clm_bundle_apply Y.contMDiff_toFun

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem differential_frame (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderiv I f x = ∑ i, directionalDerivative (X i) f x • g.inner x (X i x) := by
  ext w
  have hw := sum_inner_smul_eq g X hframe horth x w
  conv_lhs => rw [← hw]
  simp only [_root_.map_sum, _root_.map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm x w (X i x)]
  exact mul_comm _ _

omit [FiniteDimensional ℝ E] [DecidableEq ι] [T2Space M] [CompactSpace M]
  [I.Boundaryless] in
private theorem form_sum_apply {l : ℕ} (β : ι → DifferentialForm I M l) (x : M) :
    (∑ i, β i) x = ∑ i, β i x := by
  let L : DifferentialForm I M l →ₗ[ℝ] TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ :=
    { toFun a := a x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact _root_.map_sum L β Finset.univ

omit [T2Space M] [CompactSpace M] in
private theorem exterior_product_frame (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {l : ℕ} (f : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M l) :
    exteriorDerivative (scalarMultiply f β) = scalarMultiply f (exteriorDerivative β) +
      ∑ i, scalarMultiply (directionalDerivative (X i) f)
        (covectorWedgeForm (metricCovector g (X i)) β) := by
  apply ContMDiffSection.ext
  intro x
  rw [exteriorDerivative_scalarMultiply, differential_frame g X hframe horth]
  have hs : (∑ i, directionalDerivative (X i) f x • g.inner x (X i x)).smulRight (β x) =
      ∑ i, directionalDerivative (X i) f x • (g.inner x (X i x)).smulRight (β x) := by
    ext w z
    simp only [ContinuousLinearMap.smulRight_apply, _root_.sum_apply, _root_.smul_apply,
      Finset.sum_smul, smul_smul, smul_eq_mul]
  rw [DifferentialForm.add_apply, form_sum_apply]
  change f x • exteriorDerivative β x + uncurryFin _ =
    f x • exteriorDerivative β x + ∑ i, directionalDerivative (X i) f x •
      uncurryFin ((g.inner x (X i x)).smulRight (β x))
  congr 1
  change uncurryFinCLM _ = _
  rw [hs, _root_.map_sum]
  simp only [map_smul]
  rfl

omit [CompactSpace M] [I.Boundaryless] in
private theorem codifferential_product_frame (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {l : ℕ} (f : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M (l + 1)) :
    codifferential g (scalarMultiply f β) = scalarMultiply f (codifferential g β) -
      ∑ i, scalarMultiply (directionalDerivative (X i) f) (insertion (X i) β) := by
  apply ContMDiffSection.ext
  intro x
  have hv := sum_inner_smul_eq g X hframe horth x (gradFun g f x)
  have hv' : ∑ i, (mvfderiv I f x (X i x) : ℝ) • X i x = gradFun g f x := by
    simp only [inner_gradFun] at hv
    exact hv
  rw [codifferential_scalarMultiply, ← hv']
  rw [DifferentialForm.sub_apply, form_sum_apply]
  change f x • codifferential g β x - (β x).curryLeft _ =
    f x • codifferential g β x + (-1 : ℝ) •
      ∑ i, directionalDerivative (X i) f x • (β x).curryLeft (X i x)
  simp only [_root_.map_sum, _root_.map_smul, neg_one_smul, sub_eq_add_neg]
  rfl

variable (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The actual exterior derivative of a coefficient times a fixed smooth form. -/
def exteriorDerivativeCoefficientProductL2 (k : ℕ) (v : Fin k → ι) {l : ℕ}
    (β : DifferentialForm I M l) : FrameH1 g X k →L[ℝ] FormL2 g (l + 1) :=
  let Q := (zeroFormL2LpEquiv g).symm.toLinearIsometry.toContinuousLinearMap
  (scalarMultiplyL2 g (exteriorDerivative β)).comp
      (Q.comp ((coefficientValueLp g X hframe horth k v).comp (FrameH1.value g X k))) +
    ∑ i, (scalarMultiplyL2 g (covectorWedgeForm (metricCovector g (X i)) β)).comp
      (Q.comp (coefficientDerivativeLp g X k i v))

/-- The actual codifferential of a coefficient times a fixed smooth form. -/
def codifferentialCoefficientProductL2 (k : ℕ) (v : Fin k → ι) {l : ℕ}
    (β : DifferentialForm I M (l + 1)) : FrameH1 g X k →L[ℝ] FormL2 g l :=
  let Q := (zeroFormL2LpEquiv g).symm.toLinearIsometry.toContinuousLinearMap
  (scalarMultiplyL2 g (codifferential g β)).comp
      (Q.comp ((coefficientValueLp g X hframe horth k v).comp (FrameH1.value g X k))) -
    ∑ i, (scalarMultiplyL2 g (insertion (X i) β)).comp
      (Q.comp (coefficientDerivativeLp g X k i v))

private theorem scalarInverse_smooth (f : C^∞⟮I, M; ℝ⟯) :
    (zeroFormL2LpEquiv g).symm (zeroFormLpLinear g (zeroFormLinearEquiv.symm f)) =
      toFormL2 g 0 (zeroFormLinearEquiv.symm f) := by
  rw [← zeroFormL2ToLp_smooth]
  exact (zeroFormL2LpEquiv g).symm_apply_apply _

/-- The bounded product derivative agrees with the ordinary smooth exterior derivative. -/
theorem exteriorDerivativeCoefficientProductL2_smooth {k l : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) (β : DifferentialForm I M l) :
    exteriorDerivativeCoefficientProductL2 g X hframe horth k v β (toFrameH1 g X k α) =
      toFormL2 g (l + 1) (exteriorDerivative (scalarMultiply (formCoefficient X α v) β)) := by
  simp only [exteriorDerivativeCoefficientProductL2, _root_.add_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, FrameH1.value_toFrameH1, coefficientValueLp_smooth,
    coefficientDerivativeLp_smooth]
  change scalarMultiplyL2 g (exteriorDerivative β)
    ((zeroFormL2LpEquiv g).symm (zeroFormLpLinear g
      (zeroFormLinearEquiv.symm (formCoefficient X α v)))) + ∑ i,
      scalarMultiplyL2 g (covectorWedgeForm (metricCovector g (X i)) β)
        ((zeroFormL2LpEquiv g).symm (zeroFormLpLinear g
          (zeroFormLinearEquiv.symm (directionalDerivative (X i) (formCoefficient X α v))))) = _
  simp only [scalarInverse_smooth, scalarMultiplyL2_smooth,
    exterior_product_frame g X hframe horth, map_add, _root_.map_sum]

/-- The bounded product derivative agrees with the ordinary smooth codifferential. -/
theorem codifferentialCoefficientProductL2_smooth {k l : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) (β : DifferentialForm I M (l + 1)) :
    codifferentialCoefficientProductL2 g X hframe horth k v β (toFrameH1 g X k α) =
      toFormL2 g l (codifferential g (scalarMultiply (formCoefficient X α v) β)) := by
  simp only [codifferentialCoefficientProductL2, _root_.sub_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, FrameH1.value_toFrameH1, coefficientValueLp_smooth,
    coefficientDerivativeLp_smooth]
  change scalarMultiplyL2 g (codifferential g β)
    ((zeroFormL2LpEquiv g).symm (zeroFormLpLinear g
      (zeroFormLinearEquiv.symm (formCoefficient X α v)))) - ∑ i,
      scalarMultiplyL2 g (insertion (X i) β)
        ((zeroFormL2LpEquiv g).symm (zeroFormLpLinear g
          (zeroFormLinearEquiv.symm (directionalDerivative (X i) (formCoefficient X α v))))) = _
  simp only [scalarInverse_smooth, scalarMultiplyL2_smooth,
    codifferential_product_frame g X hframe horth, map_sub, _root_.map_sum]
end DifferentialGeometry.Geometry.Hodge.Frame
