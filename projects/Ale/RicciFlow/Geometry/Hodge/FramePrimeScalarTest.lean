/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameFirstOrderRemainder
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction
/-!
# Actual scalar coframe tests of the parallel Hodge bilinear identity

Testing against a smooth scalar times an actual parallel metric coframe extracts
one ordered coefficient. The scalar Dirichlet principal term has no factorial
loss: the normalized metric pairing cancels it exactly. The remaining finite
coefficient sum is a constructed bounded H1-to-scalar-L2 map using the actual
first-order Gaffney remainder. Its smooth value and the integrated scalar-test
identity are proved. This is the prime operator identity; the ordinary operator
correction is supplied separately by `FrameOrdinaryRemainder`.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

include hframe horth in
omit [CompactSpace M] [I.Boundaryless] in
private theorem principal_coframe_test
    (D : CovariantDerivative I E (TangentSpace I)) (hD : ∀ i x, D (X i) x = 0)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι)
    (f : C^∞⟮I, M; ℝ⟯) (i : ι) (x : M) :
    (k.factorial : ℝ)⁻¹ * ∑ w,
      directionalDerivative (X i) (formCoefficient X α w) x *
      directionalDerivative (X i) (formCoefficient X
        (scalarMultiply f (coefficientRepresenter g X k v)) w) x =
      directionalDerivative (X i) (formCoefficient X α v) x * directionalDerivative (X i) f x := by
  have h := normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD
    α (scalarMultiply f (coefficientRepresenter g X k v)) i i x
  rw [alternating_scalarMultiply_coefficientRepresenter g D X hframe horth hD,
    ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
    (normalizedMetric g k).symm x _ (coefficientRepresenter g X k v x),
    normalizedMetric_inner_coefficientRepresenter g X hframe horth,
    alternating_apply_eq_derivative_coefficient D X hD] at h
  exact h.symm.trans (mul_comm _ _)

/-- The actual first-order scalar source for a metric-coframe test. -/
def primeScalarRemainderL2 (k : ℕ) (v : Fin (k + 1) → ι) :
    FrameH1 g X (k + 1) →L[ℝ] FormL2 g 0 :=
  (k.factorial : ℝ)⁻¹ • ∑ w : Fin k → ι, ∑ j,
    (scalarMultiplyL2 g (zeroFormLinearEquiv.symm
      (formCoefficient X (coefficientRepresenter g X (k + 1) v) (Fin.cons j w)))).comp
      (firstOrderRemainderL2 g X k w j)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem scalarMultiply_zero (f h : C^∞⟮I, M; ℝ⟯) :
    scalarMultiply f (zeroFormLinearEquiv.symm h) = zeroFormLinearEquiv.symm (f*h) := by
  apply zeroFormLinearEquiv.injective
  ext x
  rfl

include hframe horth in
/-- The completed scalar source has its exact smooth coefficient formula. -/
theorem primeScalarRemainderL2_smooth {k : ℕ} (α : DifferentialForm I M (k + 1))
    (v : Fin (k + 1) → ι) :
    primeScalarRemainderL2 g X k v (toFrameH1 g X (k + 1) α) =
      toFormL2 g 0 (zeroFormLinearEquiv.symm ((k.factorial : ℝ)⁻¹ •
        ∑ w : Fin k → ι, ∑ j,
          formCoefficient X (coefficientRepresenter g X (k + 1) v) (Fin.cons j w) *
            firstOrderRemainderCoefficient g X
              (fun i => formCoefficient X α (Fin.cons i w)) j)) := by
  simp only [primeScalarRemainderL2, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, firstOrderRemainderL2_smooth g X hframe horth,
    scalarMultiplyL2_smooth, scalarMultiply_zero, map_smul, _root_.map_sum]
  simp only [mul_comm]

omit [I.Boundaryless] in
private theorem scalarL2_inner (f h : C^∞⟮I, M; ℝ⟯) :
    ⟪toFormL2 g 0 (zeroFormLinearEquiv.symm f),
      toFormL2 g 0 (zeroFormLinearEquiv.symm h)⟫_ℝ = integralSmooth g (f*h) := by
  rw [toFormL2_inner, l2Pairing_apply]
  simp only [normalizedMetric_inner_zero]
  have he (h : C^∞⟮I, M; ℝ⟯) (x : M) : (zeroFormLinearEquiv.symm h x) 0 = h x :=
    congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply h)
  simp only [he]
  rfl

include hframe horth in
omit [I.Boundaryless] in
private theorem principal_integral
    (D : CovariantDerivative I E (TangentSpace I)) (hD : ∀ i x, D (X i) x = 0)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι)
    (f : C^∞⟮I, M; ℝ⟯) (i : ι) :
    (k.factorial : ℝ)⁻¹ * ∑ w, integralSmooth g
      (directionalDerivative (X i) (formCoefficient X α w) *
      directionalDerivative (X i) (formCoefficient X
        (scalarMultiply f (coefficientRepresenter g X k v)) w)) =
      integralSmooth g
        (directionalDerivative (X i) (formCoefficient X α v) * directionalDerivative (X i) f) := by
  rw [← _root_.map_sum]
  change (k.factorial : ℝ)⁻¹ • integralSmooth g _ = _
  rw [← map_smul]
  congr 1
  ext x
  have hs (a : (Fin k → ι) → C^∞⟮I, M; ℝ⟯) : (∑ w, a w) x = ∑ w, a w x :=
    _root_.map_sum (ContMDiffMap.evalRingHom x) a Finset.univ
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, hs, ContMDiffMap.coe_mul, Pi.mul_apply,
    smul_eq_mul]
  exact principal_coframe_test g X hframe horth D hD α v f i x

include hframe horth in
theorem integral_primeFormPairingDensity_scalar_test
    (D : CovariantDerivative I E (TangentSpace I)) (hD : ∀ i x, D (X i) x = 0)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (v : Fin (k + 1) → ι)
    (f : C^∞⟮I, M; ℝ⟯) :
    (∫ x, primeFormPairingDensity g D X α
      (scalarMultiply f (coefficientRepresenter g X (k + 1) v)) x
      ∂riemannianVolumeMeasure I M g) =
      (∑ i, integralSmooth g
        (directionalDerivative (X i) (formCoefficient X α v) * directionalDerivative (X i) f)) +
      ⟪primeScalarRemainderL2 g X k v (toFrameH1 g X (k + 1) α),
        toFormL2 g 0 (zeroFormLinearEquiv.symm f)⟫_ℝ := by
  rw [integral_primeFormPairingDensity_eq_firstOrder g D X hframe horth hD,
    primeScalarRemainderL2_smooth g X hframe horth, scalarL2_inner]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => principal_integral g X hframe horth D hD α v f i
  · simp only [formCoefficient_scalarMultiply, smul_mul_assoc, Finset.sum_mul,
      map_smul, _root_.map_sum, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
end DifferentialGeometry.Geometry.Hodge.Frame
