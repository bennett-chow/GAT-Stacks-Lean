/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameL2Coefficients
import RicciFlow.Geometry.Hodge.ScalarL2
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.MulLp
import DifferentialGeometry.Geometry.Metric.Evaluation
/-!
# Actual measured coefficient derivatives on the frame H1 completion

The completed normalized coefficient values and derivative jets define their
unnormalized measured scalar L2 classes. Smooth inputs give exactly the actual
coefficients and directional derivatives. Multiplying by the smooth metric
components of an arbitrary vector field gives its continuous directional map.

On a compact boundaryless manifold this map satisfies integration by parts
against every smooth scalar test, with the actual geometric divergence and
actual L2 coefficient value. Thus these are distributional directional
derivatives, not arbitrary completion data. No connection, torsion estimate,
positive dimension, or smoothness of the completed form is assumed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Analysis.Laplacian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual unnormalized scalar L2 value of an ordered form coefficient. -/
def coefficientValueLp (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (k : ℕ) (v : Fin k → ι) : FormL2 g k →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  Real.sqrt (k.factorial : ℝ) • (zeroFormL2ToLp g).toContinuousLinearMap.comp
    ((PiLp.proj 2 (fun _ : Fin k → ι => FormL2 g 0) v).comp
      (coefficientL2Isometry g X hframe horth k).toContinuousLinearMap)

/-- Smooth coefficients have their actual measured scalar L2 class. -/
theorem coefficientValueLp_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) :
    coefficientValueLp g X hframe horth k v (toFormL2 g k α) =
      zeroFormLpLinear g (zeroFormLinearEquiv.symm (formCoefficient X α v)) := by
  change Real.sqrt (k.factorial : ℝ) • zeroFormL2ToLp g
    (coefficientL2Isometry g X hframe horth k (toFormL2 g k α) v) = _
  rw [coefficientL2Isometry_apply_smooth]
  change Real.sqrt (k.factorial : ℝ) • zeroFormL2ToLp g
    ((Real.sqrt (k.factorial : ℝ))⁻¹ •
      toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v))) = _
  rw [map_smul, zeroFormL2ToLp_smooth, smul_smul, mul_inv_cancel₀, one_smul]
  exact ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos k)))

omit [DecidableEq ι] in
/-- The actual unnormalized frame derivative from the completed first-order jet. -/
def coefficientDerivativeLp (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) (i : ι) (v : Fin k → ι) :
    FrameH1 g X k →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  Real.sqrt (k.factorial : ℝ) • (zeroFormL2ToLp g).toContinuousLinearMap.comp
    ((PiLp.proj 2 (fun _ : ι × (Fin k → ι) => FormL2 g 0) (i,v)).comp
      (FrameH1.coefficientDerivative g X k))

omit [DecidableEq ι] in
/-- The completed frame derivative agrees with the actual smooth derivative. -/
theorem coefficientDerivativeLp_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M k) (i : ι) (v : Fin k → ι) :
    coefficientDerivativeLp g X k i v (toFrameH1 g X k α) =
      zeroFormLpLinear g (zeroFormLinearEquiv.symm
        (directionalDerivative (X i) (formCoefficient X α v))) := by
  change Real.sqrt (k.factorial : ℝ) • zeroFormL2ToLp g
    (FrameH1.coefficientDerivative g X k (toFrameH1 g X k α) (i,v)) = _
  rw [FrameH1.coefficientDerivative_toFrameH1]
  change Real.sqrt (k.factorial : ℝ) • zeroFormL2ToLp g
    ((Real.sqrt (k.factorial : ℝ))⁻¹ • toFormL2 g 0 (zeroFormLinearEquiv.symm
      (directionalDerivative (X i) (formCoefficient X α v)))) = _
  rw [map_smul, zeroFormL2ToLp_smooth, smul_smul, mul_inv_cancel₀, one_smul]
  exact ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos k)))

private theorem inner_zeroFormLpLinear (g : SmoothRiemannianMetric I M)
    (f h : C^∞⟮I, M; ℝ⟯) :
    ⟪zeroFormLpLinear g (zeroFormLinearEquiv.symm f),
      zeroFormLpLinear g (zeroFormLinearEquiv.symm h)⟫_ℝ = integralSmooth g (f*h) := by
  rw [← zeroFormL2ToLp_smooth, ← zeroFormL2ToLp_smooth,
    (zeroFormL2ToLp g).inner_map_map, toFormL2_inner, l2Pairing_apply]
  simp only [normalizedMetric_inner_zero]
  have he (f : C^∞⟮I, M; ℝ⟯) (x : M) : (zeroFormLinearEquiv.symm f x) 0 = f x :=
    congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply f)
  simp only [he]
  rfl

private def vectorFrameComponent (g : SmoothRiemannianMetric I M)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => g.inner x (Y x) (Z x), Geometry.Metric.contMDiff_metric_inner g Y Z⟩

private theorem zeroFormLpLinear_ae (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    (zeroFormLpLinear g (zeroFormLinearEquiv.symm f) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure I M g] f := by
  rw [← zeroFormL2ToLp_smooth]
  simpa only [LinearEquiv.apply_symm_apply] using
    zeroFormL2ToLp_smooth_ae g (zeroFormLinearEquiv.symm f)

private theorem smoothMulLp_zeroFormLpLinear (g : SmoothRiemannianMetric I M)
    (f h : C^∞⟮I, M; ℝ⟯) :
    smoothMulLp g f (zeroFormLpLinear g (zeroFormLinearEquiv.symm h)) =
      zeroFormLpLinear g (zeroFormLinearEquiv.symm (f*h)) := by
  apply Lp.ext
  filter_upwards [smoothMulLp_apply_coeFn g f (zeroFormLpLinear g (zeroFormLinearEquiv.symm h)),
    zeroFormLpLinear_ae g h, zeroFormLpLinear_ae g (f*h)] with x hm hh hfh
  rw [hm, hh, hfh]
  rfl

omit [DecidableEq ι] in
/-- Directional differentiation along any smooth vector field as a bounded L2 map. -/
def coefficientVectorDerivativeLp (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) (v : Fin k → ι) :
    FrameH1 g X k →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  ∑ i, (smoothMulLp g (vectorFrameComponent g Y (X i))).comp
    (coefficientDerivativeLp g X k i v)

/-- The arbitrary-field derivative has the actual smooth directional value. -/
theorem coefficientVectorDerivativeLp_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) :
    coefficientVectorDerivativeLp g X Y k v (toFrameH1 g X k α) =
      zeroFormLpLinear g (zeroFormLinearEquiv.symm
        (directionalDerivative Y (formCoefficient X α v))) := by
  simp only [coefficientVectorDerivativeLp, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    coefficientDerivativeLp_smooth, smoothMulLp_zeroFormLpLinear]
  rw [← _root_.map_sum, ← _root_.map_sum]
  congr 2
  ext x
  rw [show (∑ i, vectorFrameComponent g Y (X i) *
      directionalDerivative (X i) (formCoefficient X α v)) x =
      ∑ i, (vectorFrameComponent g Y (X i) *
        directionalDerivative (X i) (formCoefficient X α v)) x from
    _root_.map_sum (ContMDiffMap.evalRingHom x) _ Finset.univ]
  change (∑ i, g.inner x (Y x) (X i x) *
    mvfderiv I (formCoefficient X α v) x (X i x)) =
    mvfderiv I (formCoefficient X α v) x (Y x)
  have h := congrArg (mvfderiv I (formCoefficient X α v) x)
    (sum_inner_smul_eq g X hframe horth x (Y x))
  simpa only [_root_.map_sum, _root_.map_smul, smul_eq_mul] using h

/-- Actual distributional integration by parts against the measured coefficient value. -/
theorem coefficientVectorDerivativeLp_integration_by_parts [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) (f : C^∞⟮I, M; ℝ⟯) :
    ⟪coefficientVectorDerivativeLp g X Y k v u, zeroFormLpLinear g (zeroFormLinearEquiv.symm f)⟫_ℝ =
      -⟪coefficientValueLp g X hframe horth k v (FrameH1.value g X k u),
        zeroFormLpLinear g (zeroFormLinearEquiv.symm
          (directionalDerivative Y f + f * divergence g Y))⟫_ℝ := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [coefficientVectorDerivativeLp_smooth g X hframe horth,
    FrameH1.value_toFrameH1, coefficientValueLp_smooth,
    inner_zeroFormLpLinear, inner_zeroFormLpLinear, integralSmooth_derivative_mul]
  simp only [mul_add, map_add, ← mul_assoc, neg_add, sub_eq_add_neg]
end DifferentialGeometry.Geometry.Hodge.Frame
