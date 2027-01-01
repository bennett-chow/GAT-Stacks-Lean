/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoefficientProduct
import RicciFlow.Geometry.Hodge.FrameZeroOrderOperators
import RicciFlow.Geometry.Hodge.FrameBilinearEnergy
import RicciFlow.Geometry.Hodge.FrameCoercivity
/-!
# The ordinary Hodge bilinear correction is an actual first-order L2 source

The actual codifferential of the exterior coframe error and the exterior
derivative of the codifferential coframe error extend to bounded H1-to-L2 maps
by the proved coefficient product rules. Together with the genuine Hilbert
adjoints of the zeroth-order errors, they give a bounded ordinary-versus-prime
correction. Green adjointness proves the exact integrated bilinear identity
against every smooth form, without derivatives of the test in the source.

The source is constructed, not postulated. Its bounds depend on the fixed
smooth geometry. Derivatives of fixed coframe errors are allowed here; no
collapse-uniform estimate for them or elliptic regularity is claimed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

omit [FiniteDimensional ℝ E] [DecidableEq ι] [T2Space M] [CompactSpace M] in
private theorem exteriorError_apply {k : ℕ} (α : DifferentialForm I M k) :
    coframeExteriorError g X k α = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      scalarMultiply (formCoefficient X α v)
        (exteriorDerivative (coefficientRepresenter g X k v)) := by
  simp only [coframeExteriorError, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]
  rfl

omit [DecidableEq ι] [CompactSpace M] [I.Boundaryless] in
private theorem codifferentialError_apply {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    coframeCodifferentialError g X k α = ((k + 1).factorial : ℝ)⁻¹ •
      ∑ v : Fin (k + 1) → ι, scalarMultiply (formCoefficient X α v)
        (codifferential g (coefficientRepresenter g X (k + 1) v)) := by
  simp only [coframeCodifferentialError, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]
  rfl

/-- The actual codifferential of the exterior coframe error on completed H1. -/
def coframeExteriorErrorCodifferentialL2 (k : ℕ) :
    FrameH1 g X k →L[ℝ] FormL2 g k :=
  (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    codifferentialCoefficientProductL2 g X hframe horth k v
      (exteriorDerivative (coefficientRepresenter g X k v))

/-- The actual exterior derivative of the codifferential coframe error on completed H1. -/
def coframeCodifferentialErrorExteriorL2 (k : ℕ) :
    FrameH1 g X (k + 1) →L[ℝ] FormL2 g (k + 1) :=
  ((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
    exteriorDerivativeCoefficientProductL2 g X hframe horth (k + 1) v
      (codifferential g (coefficientRepresenter g X (k + 1) v))

/-- The completed error derivative preserves its actual smooth codifferential. -/
theorem coframeExteriorErrorCodifferentialL2_smooth {k : ℕ}
    (α : DifferentialForm I M k) :
    coframeExteriorErrorCodifferentialL2 g X hframe horth k (toFrameH1 g X k α) =
      toFormL2 g k (codifferential g (coframeExteriorError g X k α)) := by
  simp only [coframeExteriorErrorCodifferentialL2, _root_.smul_apply, _root_.sum_apply,
    codifferentialCoefficientProductL2_smooth, exteriorError_apply]
  change _ = ((toFormL2 g k).comp (codifferentialLinear g k))
    ((k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      scalarMultiply (formCoefficient X α v)
        (exteriorDerivative (coefficientRepresenter g X k v)))
  rw [map_smul, _root_.map_sum]
  rfl

/-- The completed error derivative preserves its actual smooth exterior derivative. -/
theorem coframeCodifferentialErrorExteriorL2_smooth {k : ℕ}
    (α : DifferentialForm I M (k + 1)) :
    coframeCodifferentialErrorExteriorL2 g X hframe horth k (toFrameH1 g X (k + 1) α) =
      toFormL2 g (k + 1) (exteriorDerivative (coframeCodifferentialError g X k α)) := by
  simp only [coframeCodifferentialErrorExteriorL2, _root_.smul_apply, _root_.sum_apply,
    exteriorDerivativeCoefficientProductL2_smooth, codifferentialError_apply]
  change _ = ((toFormL2 g (k + 1)).comp (exteriorDerivativeLinearMap (IM := I) k))
    (((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
      scalarMultiply (formCoefficient X α v)
        (codifferential g (coefficientRepresenter g X (k + 1) v)))
  rw [map_smul, _root_.map_sum]
  rfl

include hframe horth in
omit [CompactSpace M] in
private theorem eval_error_exterior
    (D : CovariantDerivative I E (TangentSpace I))
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    (exteriorDerivative α - coframeExteriorError g X k α) x =
      uncurryFin (D.alternating k α x) := by
  let L : DifferentialForm I M (k + 1) →ₗ[ℝ]
      TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    { toFun a := a x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have he : coframeExteriorError g X k α x = (k.factorial : ℝ)⁻¹ •
      ∑ v : Fin k → ι, formCoefficient X α v x •
        exteriorDerivative (coefficientRepresenter g X k v) x := by
    rw [exteriorError_apply]
    change L ((k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      scalarMultiply (formCoefficient X α v)
        (exteriorDerivative (coefficientRepresenter g X k v))) = _
    rw [map_smul, _root_.map_sum]
    rfl
  have h := exteriorDerivative_sub_prime_eq_sum_coframes g D X hframe horth hD α x
  rw [← he] at h
  ext v
  have hv := congrArg (fun a => a v) h
  simp only [ContinuousAlternatingMap.sub_apply] at hv
  change exteriorDerivative α x v + (-1 : ℝ) * coframeExteriorError g X k α x v = _
  linarith

include hframe horth in
omit [CompactSpace M] [I.Boundaryless] in
private theorem eval_error_codifferential
    (D : CovariantDerivative I E (TangentSpace I))
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    (codifferential g α - coframeCodifferentialError g X k α) x =
      -(∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) := by
  let L : DifferentialForm I M k →ₗ[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    { toFun a := a x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have he : coframeCodifferentialError g X k α x = ((k + 1).factorial : ℝ)⁻¹ •
      ∑ v : Fin (k + 1) → ι, formCoefficient X α v x •
        codifferential g (coefficientRepresenter g X (k + 1) v) x := by
    rw [codifferentialError_apply]
    change L (((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
      scalarMultiply (formCoefficient X α v)
        (codifferential g (coefficientRepresenter g X (k + 1) v))) = _
    rw [map_smul, _root_.map_sum]
    rfl
  have h := codifferential_add_prime_eq_sum_coframes g D X hframe horth hD α x
  rw [← he] at h
  ext v
  have hv := congrArg (fun a => a v) h
  simp only [ContinuousAlternatingMap.add_apply] at hv
  change codifferential g α x v + (-1 : ℝ) * coframeCodifferentialError g X k α x v =
    -((∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) v)
  linarith

include hframe horth in
private theorem prime_pairing_eq_smooth
    (D : CovariantDerivative I E (TangentSpace I))
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α β : DifferentialForm I M (k + 1)) :
    (∫ x, primeFormPairingDensity g D X α β x ∂riemannianVolumeMeasure I M g) =
      l2Pairing g (k + 2) (exteriorDerivative α - coframeExteriorError g X (k + 1) α)
        (exteriorDerivative β - coframeExteriorError g X (k + 1) β) +
      l2Pairing g k (codifferential g α - coframeCodifferentialError g X k α)
        (codifferential g β - coframeCodifferentialError g X k β) := by
  rw [l2Pairing_apply, l2Pairing_apply, ← integral_add
    (integrable_normalizedMetric_inner g _ _) (integrable_normalizedMetric_inner g _ _)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [eval_error_exterior g X hframe horth D hD,
    eval_error_exterior g X hframe horth D hD,
    eval_error_codifferential g X hframe horth D hD,
    eval_error_codifferential g X hframe horth D hD]
  simp only [primeFormPairingDensity, map_neg, _root_.neg_apply, neg_neg]

variable (D : CovariantDerivative I E (TangentSpace I))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

/-- The constructed first-order L2 source correcting the prime Hodge pairing. -/
def ordinaryPrimeCorrectionL2 (k : ℕ) :
    FrameH1 g X (k + 1) →L[ℝ] FormL2 g (k + 1) :=
  let J := (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1)).toContinuousLinearMap
  let d := (FormH1.d g (k + 1)).comp J
  let δ : FrameH1 g X (k + 1) →L[ℝ] FormL2 g k := (FormH1.delta g (k + 1)).comp J
  let e := coframeExteriorErrorL2 g X hframe horth (k + 1)
  let c := coframeCodifferentialErrorL2 g X hframe horth k
  let V := FrameH1.value g X (k + 1)
  coframeExteriorErrorCodifferentialL2 g X hframe horth (k + 1) +
    coframeCodifferentialErrorExteriorL2 g X hframe horth k +
    e.adjoint.comp (d - e.comp V) + c.adjoint.comp (δ - c.comp V)

/-- Green adjointness gives the actual ordinary-versus-prime bilinear correction. -/
theorem ordinaryPrimeCorrectionL2_smooth_pairing {k : ℕ}
    (α β : DifferentialForm I M (k + 1)) :
    l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative β) +
      l2Pairing g k (codifferential g α) (codifferential g β) =
      (∫ x, primeFormPairingDensity g D X α β x ∂riemannianVolumeMeasure I M g) +
      ⟪ordinaryPrimeCorrectionL2 g X hframe horth D hD ht hT k
        (toFrameH1 g X (k + 1) α), toFormL2 g (k + 1) β⟫_ℝ := by
  rw [prime_pairing_eq_smooth g X hframe horth D hD]
  have hJ : (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1)).toContinuousLinearMap
      (toFrameH1 g X (k + 1) α) = toFormH1 g (k + 1) α :=
    frameH1EquivFormH1_apply_smooth g D X hframe horth hD ht hT α
  simp only [ordinaryPrimeCorrectionL2, _root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.sub_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    coframeExteriorErrorCodifferentialL2_smooth, coframeCodifferentialErrorExteriorL2_smooth,
    hJ, FormH1.d_toFormH1, FormH1.delta_toFormH1,
    FrameH1.value_toFrameH1, coframeExteriorErrorL2_smooth,
    coframeCodifferentialErrorL2_smooth, codifferentialInDegree,
    inner_sub_left, toFormL2_inner]
  have he := l2Pairing_adjoint_pair g (k + 1) β (coframeExteriorError g X (k + 1) α)
  have hc := l2Pairing_adjoint_pair g k (coframeCodifferentialError g X k α) β
  change l2Pairing g (k + 2) (exteriorDerivative β) (coframeExteriorError g X (k + 1) α) =
    l2Pairing g (k + 1) β (codifferential g (coframeExteriorError g X (k + 1) α)) at he
  change l2Pairing g (k + 1) (exteriorDerivative (coframeCodifferentialError g X k α)) β =
    l2Pairing g k (coframeCodifferentialError g X k α) (codifferential g β) at hc
  rw [l2Pairing_symm g (codifferential g (coframeExteriorError g X (k + 1) α)) β, ← he, hc]
  simp only [map_sub, LinearMap.sub_apply]
  rw [l2Pairing_symm g (exteriorDerivative β) (coframeExteriorError g X (k + 1) α)]
  have hδ : (toFormL2 g (k + 1 - 1)) (codifferentialLinear g k α) =
      toFormL2 g k (codifferential g α) := rfl
  rw [hδ, toFormL2_inner]
  ring
end DifferentialGeometry.Geometry.Hodge.Frame
