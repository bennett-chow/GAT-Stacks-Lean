/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameH1
/-!
# Actual L2 coefficients and their integrals in an orthonormal frame

The ordered coefficients, scaled by `1/sqrt(k!)`, give a genuine linear isometry
from the actual form L2 completion into a finite Hilbert sum of scalar L2 spaces.
Integration of a scalar L2 zero-form is the continuous inner product with the
actual constant-one form. Their composition defines coefficient integrals on
L2 values, not on arbitrary representatives or first-order completion data.

The norm squared of the integral vector is `1/k!` times the sum of squared
ordinary coefficient integrals. Its vanishing is exactly the usual coefficient
mean-zero condition on smooth forms. No surjectivity onto unrestricted ordered
coefficient arrays is asserted; alternating constraints are preserved implicitly.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual ordered scalar L2 coefficients with the degree factorial normalization. -/
def coefficientL2Jet (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] PiLp 2 (fun _ : Fin k → ι => FormL2 g 0) :=
  (Real.sqrt (k.factorial : ℝ))⁻¹ •
    ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.pi fun v =>
      (toFormL2 g 0).comp
        (zeroFormLinearEquiv.symm.toLinearMap.comp (formCoefficientLinear X k v))))

/-- The coefficient jet preserves the actual normalized form L2 energy. -/
theorem coefficientL2Jet_norm_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    ‖coefficientL2Jet g X k α‖^2 = l2Pairing g k α α := by
  change ‖(Real.sqrt (k.factorial : ℝ))⁻¹ •
    WithLp.toLp 2 (fun v : Fin k → ι =>
      toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v)))‖^2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp only [toFormL2_zeroForm_norm_sq]
  exact (l2Pairing_self_eq_coefficients g X hframe horth α).symm

/-- The actual L2 coefficient map extends to a linear isometry. -/
def coefficientL2Isometry (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    FormL2 g k →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin k → ι => FormL2 g 0) :=
  (coefficientL2Jet g X k).extendOfIsometry (toFormL2_denseRange g k) (fun α => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [coefficientL2Jet_norm_sq g X hframe horth, toFormL2_norm_sq])

/-- The completed coefficient isometry agrees with actual smooth coefficients. -/
theorem coefficientL2Isometry_apply_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    coefficientL2Isometry g X hframe horth k (toFormL2 g k α) = coefficientL2Jet g X k α := by
  unfold coefficientL2Isometry
  apply LinearMap.extendOfIsometry_eq

/-- Actual Riemannian scalar integration as a bounded functional on the zero-form L2 space. -/
def scalarIntegralL2 (g : SmoothRiemannianMetric I M) : FormL2 g 0 →L[ℝ] ℝ :=
  innerSL ℝ (toFormL2 g 0 (zeroFormLinearEquiv.symm (1 : C^∞⟮I, M; ℝ⟯)))

/-- The bounded functional agrees with actual integration on smooth functions. -/
theorem scalarIntegralL2_apply_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    scalarIntegralL2 g (toFormL2 g 0 (zeroFormLinearEquiv.symm f)) = integralSmooth g f := by
  change ⟪toFormL2 g 0 (zeroFormLinearEquiv.symm (1 : C^∞⟮I, M; ℝ⟯)),
    toFormL2 g 0 (zeroFormLinearEquiv.symm f)⟫_ℝ = _
  rw [toFormL2_inner, l2Pairing_apply]
  simp only [normalizedMetric_inner_zero]
  have he (f : C^∞⟮I, M; ℝ⟯) (x : M) : (zeroFormLinearEquiv.symm f x) 0 = f x :=
    congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply f)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (congrArg₂ (fun a b : ℝ => a * b) (he 1 x) (he f x)).trans (one_mul (f x))

/-- Continuous normalized coefficient integrals, depending only on actual L2 values. -/
def coefficientIntegralsL2 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    FormL2 g k →L[ℝ] PiLp 2 (fun _ : Fin k → ι => ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun v => (scalarIntegralL2 g).comp
      ((PiLp.proj 2 (fun _ : Fin k → ι => FormL2 g 0) v).comp
        (coefficientL2Isometry g X hframe horth k).toContinuousLinearMap))

/-- The completed coefficient integrals agree with actual Riemannian integrals. -/
theorem coefficientIntegralsL2_apply_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) :
    coefficientIntegralsL2 g X hframe horth k (toFormL2 g k α) v =
      (Real.sqrt (k.factorial : ℝ))⁻¹ * integralSmooth g (formCoefficient X α v) := by
  change scalarIntegralL2 g (coefficientL2Isometry g X hframe horth k (toFormL2 g k α) v) = _
  rw [coefficientL2Isometry_apply_smooth]
  change scalarIntegralL2 g ((Real.sqrt (k.factorial : ℝ))⁻¹ •
    toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v))) = _
  rw [map_smul, scalarIntegralL2_apply_smooth, smul_eq_mul]

/-- Exact normalized sum of squared actual coefficient integrals. -/
theorem coefficientIntegralsL2_smooth_norm_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    ‖coefficientIntegralsL2 g X hframe horth k (toFormL2 g k α)‖^2 =
      (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι, (integralSmooth g (formCoefficient X α v))^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [coefficientIntegralsL2_apply_smooth, Real.norm_eq_abs, sq_abs, mul_pow,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.mul_sum]

/-- Vanishing normalized integral vector is exactly coefficientwise mean zero. -/
theorem coefficientIntegralsL2_smooth_eq_zero_iff (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    coefficientIntegralsL2 g X hframe horth k (toFormL2 g k α) = 0 ↔
      ∀ v : Fin k → ι, integralSmooth g (formCoefficient X α v) = 0 := by
  have hn : (Real.sqrt (k.factorial : ℝ))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  constructor
  · intro h v
    have hv := congrArg (fun a : PiLp 2 (fun _ : Fin k → ι => ℝ) => a v) h
    rw [coefficientIntegralsL2_apply_smooth] at hv
    exact (mul_eq_zero.mp hv).resolve_left hn
  · intro h
    ext v
    rw [coefficientIntegralsL2_apply_smooth, h]
    simp

end DifferentialGeometry.Geometry.Hodge.Frame
