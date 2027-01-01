/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOrdinaryRemainder
import RicciFlow.Geometry.Hodge.FramePrimeScalarTest
import RicciFlow.Geometry.Hodge.FrameSobolevCoefficients
import DifferentialGeometry.Analysis.Elliptic.Operator.VariationalLaplacian
/-!
# Actual weak Hodge coefficients lie in the scalar variational Laplacian domain

The unnormalized ordered coefficient is a genuine scalar H1 element with the
actual measured L2 value. The parallel scalar-test identity and the ordinary
first-order L2 correction give its scalar variational equation on the dense
smooth core, then on the full scalar H1 completion. Adding its actual mass term
identifies it with the existing scalar resolvent for an explicitly constructed
L2 source. Thus the pinned scalar Laplacian-domain and nonsmooth chart regularity
APIs apply to actual weak Hodge solutions, without assuming a chart equation or
smoothness of the unknown. The initial equation uses the actual completed joint
d/delta operators and arbitrary geometric L2 forcing.

This is a positive-form-degree statement, with no positive-dimension assumption.
Its lower-order bounds depend on the fixed smooth geometry. It does not assert
higher Sobolev bootstrapping, smoothness, or collapse-uniform elliptic estimates.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem Geometry.Operator
  Analysis.Laplacian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The actual unnormalized ordered coefficient as a scalar H1 element. -/
def coefficientH1 (k : ℕ) (v : Fin k → ι) : FrameH1 g X k →L[ℝ] H1Compl g :=
  Real.sqrt (k.factorial : ℝ) •
    (PiLp.proj 2 (fun _ : Fin k → ι => H1Compl g) v).comp
      (coefficientH1Isometry g X hframe horth k).toContinuousLinearMap

/-- The scalar Sobolev coefficient preserves the actual smooth coefficient. -/
theorem coefficientH1_smooth {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) :
    coefficientH1 g X hframe horth k v (toFrameH1 g X k α) =
      smoothToH1Compl g (zeroFormSmoothScalarEquiv g
        (zeroFormLinearEquiv.symm (formCoefficient X α v))) := by
  change Real.sqrt (k.factorial : ℝ) •
    coefficientH1Isometry g X hframe horth k (toFrameH1 g X k α) v = _
  rw [coefficientH1Isometry_smooth]
  change Real.sqrt (k.factorial : ℝ) • ((Real.sqrt (k.factorial : ℝ))⁻¹ •
    smoothToH1Compl g (zeroFormSmoothScalarEquiv g
      (zeroFormLinearEquiv.symm (formCoefficient X α v)))) = _
  rw [smul_smul, mul_inv_cancel₀, one_smul]
  exact ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos k)))

/-- The scalar Sobolev coefficient has the actual measured L2 coefficient value. -/
theorem coefficientH1_value {k : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) :
    H1ComplToLp g (coefficientH1 g X hframe horth k v u) =
      coefficientValueLp g X hframe horth k v (FrameH1.value g X k u) := by
  change H1ComplToLp g (Real.sqrt (k.factorial : ℝ) •
    coefficientH1Isometry g X hframe horth k u v) = _
  rw [map_smul, coefficientH1Isometry_value]
  rfl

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
private theorem scalarH1_inner_frame (f h : C^∞⟮I, M; ℝ⟯) :
    ⟪smoothToH1Compl g (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm f)),
      smoothToH1Compl g (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm h))⟫_ℝ =
    ⟪toFormL2 g 0 (zeroFormLinearEquiv.symm f),
      toFormL2 g 0 (zeroFormLinearEquiv.symm h)⟫_ℝ +
    ∑ i, integralSmooth g (directionalDerivative (X i) f * directionalDerivative (X i) h) := by
  rw [inner_smoothToH1Compl_smoothToH1Compl, scalarL2_inner]
  change integralSmooth g (f*h) +
    (∫ x, g.inner x (gradFun g f x) (gradFun g h x) ∂riemannianVolumeMeasure I M g) = _
  congr 1
  have hp (x : M) : g.inner x (gradFun g f x) (gradFun g h x) =
      ∑ i, directionalDerivative (X i) f x * directionalDerivative (X i) h x := by
    have hv := sum_inner_smul_eq g X hframe horth x (gradFun g f x)
    have hv' : ∑ i, (mvfderiv I f x (X i x) : ℝ) • X i x = gradFun g f x := by
      simp only [inner_gradFun] at hv
      exact hv
    calc
      _ = g.inner x (∑ i, (mvfderiv I f x (X i x) : ℝ) • X i x) (gradFun g h x) := by
        rw [hv']
      _ = ∑ i, (mvfderiv I f x (X i x) : ℝ) * g.inner x (X i x) (gradFun g h x) := by
        simp only [_root_.map_sum, _root_.sum_apply, _root_.map_smul,
          _root_.smul_apply, smul_eq_mul]
      _ = _ := by simp only [inner_gradFun_right]; rfl
  simp_rw [hp]
  exact integral_finsetSum Finset.univ fun i _ =>
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((directionalDerivative (X i) f).contMDiff.continuous.mul
        (directionalDerivative (X i) h).contMDiff.continuous) (HasCompactSupport.of_compactSpace _)

variable (D : CovariantDerivative I E (TangentSpace I))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

private def scalarCorrectionL2 (k : ℕ) (v : Fin (k + 1) → ι) :
    FrameH1 g X (k + 1) →L[ℝ] FormL2 g 0 :=
  (zeroFormL2LpEquiv g).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((H1ComplToLp g).comp (coefficientH1 g X hframe horth (k + 1) v)) -
    primeScalarRemainderL2 g X k v -
    (scalarMultiplyL2 g (coefficientRepresenter g X (k + 1) v)).adjoint.comp
      (ordinaryPrimeCorrectionL2 g X hframe horth D hD ht hT k)

private theorem coefficientH1_scalar_test {k : ℕ} (u : FrameH1 g X (k + 1))
    (v : Fin (k + 1) → ι) (f : C^∞⟮I, M; ℝ⟯) :
    ⟪coefficientH1 g X hframe horth (k + 1) v u,
      smoothToH1Compl g (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm f))⟫_ℝ =
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1)
            (scalarMultiply f (coefficientRepresenter g X (k + 1) v)))⟫_ℝ +
      ⟪scalarCorrectionL2 g X hframe horth D hD ht hT k v u,
        toFormL2 g 0 (zeroFormLinearEquiv.symm f)⟫_ℝ := by
  refine (toFrameH1_denseRange g X (k + 1)).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  let β := scalarMultiply f (coefficientRepresenter g X (k + 1) v)
  have hb : ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
      (toFrameH1 g X (k + 1) α),
      FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) β)⟫_ℝ =
      l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative β) +
        l2Pairing g k (codifferential g α) (codifferential g β) := by
    rw [WithLp.prod_inner_apply]
    change ⟪FormH1.d g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) α)),
      FormH1.d g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) β))⟫_ℝ +
      ⟪FormH1.delta g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) α)),
      FormH1.delta g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) β))⟫_ℝ = _
    rw [frameH1EquivFormH1_apply_smooth, frameH1EquivFormH1_apply_smooth,
      FormH1.d_toFormH1, FormH1.d_toFormH1]
    change ⟪toFormL2 g (k + 2) (exteriorDerivative α),
      toFormL2 g (k + 2) (exteriorDerivative β)⟫_ℝ +
      ⟪toFormL2 g k (codifferential g α), toFormL2 g k (codifferential g β)⟫_ℝ = _
    rw [toFormL2_inner, toFormL2_inner]
  rw [ordinaryPrimeCorrectionL2_smooth_pairing g X hframe horth D hD ht hT] at hb
  rw [show β = scalarMultiply f (coefficientRepresenter g X (k + 1) v) from rfl,
    integral_primeFormPairingDensity_scalar_test g X hframe horth D hD] at hb
  have hm : (zeroFormL2LpEquiv g).symm
      (H1ComplToLp g (coefficientH1 g X hframe horth (k + 1) v
        (toFrameH1 g X (k + 1) α))) =
      toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v)) := by
    rw [coefficientH1_value, FrameH1.value_toFrameH1, coefficientValueLp_smooth,
      ← zeroFormL2ToLp_smooth]
    exact (zeroFormL2LpEquiv g).symm_apply_apply _
  rw [coefficientH1_smooth, scalarH1_inner_frame g X hframe horth]
  simp only [scalarCorrectionL2, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, ContinuousLinearMap.adjoint_inner_left, scalarMultiplyL2_smooth]
  change _ = _ + (⟪(zeroFormL2LpEquiv g).symm _, _⟫_ℝ - _ - _)
  rw [hm]
  linarith

/-- The explicit measured L2 forcing obtained from the weak Hodge equation. -/
def hodgeScalarResolventSource {k : ℕ} (v : Fin (k + 1) → ι)
    (F : FormL2 g (k + 1)) (u : FrameH1 g X (k + 1)) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  zeroFormL2ToLp g (scalarCorrectionL2 g X hframe horth D hD ht hT k v u +
    (scalarMultiplyL2 g (coefficientRepresenter g X (k + 1) v)).adjoint F)

/-- An actual weak Hodge coefficient equals the scalar resolvent of its constructed source. -/
theorem coefficientH1_eq_resolvent_of_hodge_weak {k : ℕ}
    (F : FormL2 g (k + 1)) (u : FrameH1 g X (k + 1))
    (hu : ∀ β : DifferentialForm I M (k + 1),
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) β)⟫_ℝ = ⟪F, toFormL2 g (k + 1) β⟫_ℝ)
    (v : Fin (k + 1) → ι) :
    coefficientH1 g X hframe horth (k + 1) v u =
      resolvent g (hodgeScalarResolventSource g X hframe horth D hD ht hT v F u) := by
  apply ext_inner_right ℝ
  intro z
  refine (denseRange_smoothToH1Compl g).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) z
  rintro _ ⟨f, rfl⟩
  obtain ⟨φ, rfl⟩ := (zeroFormSmoothScalarEquiv g).surjective f
  obtain ⟨f, rfl⟩ := zeroFormLinearEquiv.symm.surjective φ
  rw [coefficientH1_scalar_test g X hframe horth D hD ht hT, hu,
    resolvent_inner_eq_lpFunctional, H1ComplToLp_smoothToH1Compl]
  have hz : smoothToLp g (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm f)) =
      zeroFormL2ToLp g (toFormL2 g 0 (zeroFormLinearEquiv.symm f)) :=
    (zeroFormL2ToLp_smooth g _).symm
  rw [hz]
  change _ = ⟪zeroFormL2ToLp g _, zeroFormL2ToLp g _⟫_ℝ
  rw [(zeroFormL2ToLp g).inner_map_map, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, scalarMultiplyL2_smooth]
  rw [real_inner_comm (toFormL2 g 0 _) _, real_inner_comm (toFormL2 g (k + 1) _) F]
  ring

/-- Every actual positive-degree weak Hodge coefficient lies in the scalar operator domain. -/
theorem coefficientH1_mem_laplacianDomain_of_hodge_weak {k : ℕ}
    (F : FormL2 g (k + 1)) (u : FrameH1 g X (k + 1))
    (hu : ∀ β : DifferentialForm I M (k + 1),
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) β)⟫_ℝ = ⟪F, toFormL2 g (k + 1) β⟫_ℝ)
    (v : Fin (k + 1) → ι) :
    coefficientH1 g X hframe horth (k + 1) v u ∈ laplacianDomain g := by
  apply (laplacianDomain_mem_iff g).2
  exact ⟨_, coefficientH1_eq_resolvent_of_hodge_weak g X hframe horth D hD ht hT F u hu v⟩
end DifferentialGeometry.Geometry.Hodge.Frame
