/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.L2Multiplier
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.CoreMultiplier
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.LocalizedH10
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CoefficientConnection
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.CotangentCovariantDerivative

/-! The actual cotangent connection energy and the original localized H¹ completion. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [SigmaCompactSpace M] in
/-- The native covariant derivative of the rank-(0,1) tensor is the actual cotangent derivative. -/
theorem nativeCovector_covDeriv (h : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor h 0 1) (x : M) (v : TangentSpace I x) :
    nativeCovector x (tensorCovDerivAt h 0 1 S x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) =
      (cotangentCov (LeviCivita h)).toFun (nativeCoreCovector h S) x v := by
  ext w
  have hθ : MDiffAtCotangent (ccTensorOneForm h S) x :=
    ((smooth_nativeCoreCovector h S) x).mdifferentiableAt (by simp)
  have hUz : TensorSectionMDiffAt (I := I) 1 (unitEvalSection h 1 S) x :=
    ((contMDiff_unitEvalSection h 1 S) x).mdifferentiableAt (by simp)
  exact (cotangentCov_eq_tensorCovDerivAt_ccTensor01 h S hθ hUz v w).symm

omit [SigmaCompactSpace M] in
/-- The physical connection energy is exactly the native tensor Hilbert--Schmidt integrand. -/
theorem nativeCovDerivInner_covectorGradient (h : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor h 0 1) (x : M) :
    tensorCovDerivPointwiseInner h 0 1 S T x =
      covectorGradient h (nativeCoreCovector h S) (nativeCoreCovector h T) x := by
  classical
  let frame := (smoothOrthoFrameBasis h x).map
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).toLinearEquiv
  have hf (i : Fin (Module.finrank ℝ E)) : frame i =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame h x i x) := by
    rw [Module.Basis.map_apply, smoothOrthoFrameBasis_apply]
    rfl
  have ho : ∀ i j, modelInnerAt h x (frame i) (frame j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    rw [hf i, hf j, modelInnerAt_apply,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact smoothOrthoFrame_orthonormal_at_center h x i j
  rw [tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum h 0 1 S T x frame ho]
  unfold covectorGradient
  apply Finset.sum_congr rfl
  intro i _
  rw [hf i, nativeTensorInner_covPair, nativeCovector_covDeriv, nativeCovector_covDeriv]

/-- The physical connection pairing of native compact cores is integrable. -/
theorem nativeCore_covectorGradient_integrable (h : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor h 0 1) :
    Integrable (covectorGradient h (nativeCoreCovector h S) (nativeCoreCovector h T))
      (riemannianVolumeMeasure I M h) := by
  apply (SmoothCcTensor.integrable_inner_cross (covGrad h 0 1 S) (covGrad h 0 1 T)).congr
  filter_upwards [] with x
  change tensorInnerPointwise h 0 2 x
    (TensorRSSpace.toModel ((covGrad h 0 1 S).toSection x))
    (TensorRSSpace.toModel ((covGrad h 0 1 T).toSection x)) = _
  rw [← tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad,
    nativeCovDerivInner_covectorGradient]

/-- The native H¹ norm has its literal physical mass plus connection-energy formula. -/
theorem nativeH1_core_norm_sq (h : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 h 0 1) :
    ‖smoothToTensorH1Compl h 0 1 S‖ ^ 2 =
      (∫ x, covPair h x (nativeCoreCovector h S.toCcTensor x)
        (nativeCoreCovector h S.toCcTensor x) ∂riemannianVolumeMeasure I M h) +
      ∫ x, covectorGradient h (nativeCoreCovector h S.toCcTensor)
        (nativeCoreCovector h S.toCcTensor) x ∂riemannianVolumeMeasure I M h := by
  rw [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    SmoothCcTensorH1.norm_sq_eq_inner_self, tensorH1Inner_def]
  congr 1
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => nativeTensorInner_covPair h x _ _
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => nativeCovDerivInner_covectorGradient h _ _ x

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The native tensor support uses the original section topology. -/
theorem nativeCore_tsupport (h : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor h r s) :
    tsupport S.toFun = closure {x | S.toSection x ≠ 0} := by
  unfold tsupport
  congr 1
  ext x
  change TensorRSSpace.toModel (S.toSection x) ≠ 0 ↔ S.toSection x ≠ 0
  exact not_congr (by
    constructor
    · intro hz
      apply TensorRSSpace.toModel_injective (I := I)
      simpa only [TensorRSSpace.toModel_zero] using hz
    · intro hz
      rw [hz, TensorRSSpace.toModel_zero])

omit [SigmaCompactSpace M] in
/-- The physical derivative energy vanishes off the genuine compact core support. -/
theorem nativeCore_gradient_zero (h : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor h 0 1) {x : M}
    (hx : x ∉ closure {x | S.toSection x ≠ 0}) :
    covectorGradient h (nativeCoreCovector h S) (nativeCoreCovector h S) x = 0 := by
  rw [← nativeCovDerivInner_covectorGradient]
  apply image_eq_zero_of_notMem_tsupport
  intro hx'
  exact hx (by rw [← nativeCore_tsupport]; exact
    tensorCovDerivPointwiseInner_tsupport_subset_left h 0 1 S S hx')

/-- Compact first-order coefficient control bounds the actual physical H¹ core. -/
theorem coreMultiply_H1_bound (ref h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (hΩ : IsCompact (closure Ω)) :
    ∃ C : ℝ, ∀ u : interiorH1Core ref Ω 0 1,
      ‖interiorH1Map ref Ω 0 1 (interiorH1Multiplier ref h g Ω u)‖ ≤
        C * ‖interiorH1Map ref Ω 0 1 u‖ := by
  obtain ⟨C0, hC0, hB⟩ := compact_physical_covector_bound ref hΩ (covCoefficientCLM h g)
    (covCoefficientCLM_smooth h g).continuous.continuousOn
  obtain ⟨C1, hC1, hD⟩ := fixed_compact_first_order_bound ref h g (closure Ω) hΩ
  let C := Real.sqrt (C0 ^ 2 + C1 ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = C0 ^ 2 + C1 ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨C, ?_⟩
  intro u
  let S := u.val.toCcTensor
  let T := coreMultiply ref h g S
  let μ := riemannianVolumeMeasure I M ref
  let m := fun x => covPair ref x (nativeCoreCovector ref S x) (nativeCoreCovector ref S x)
  let e := covectorGradient ref (nativeCoreCovector ref S) (nativeCoreCovector ref S)
  let e' := covectorGradient ref (nativeCoreCovector ref T) (nativeCoreCovector ref T)
  have hm : Integrable m μ := nativeCore_covPair_integrable ref S S
  have he : Integrable e μ := nativeCore_covectorGradient_integrable ref S S
  have he' : Integrable e' μ := nativeCore_covectorGradient_integrable ref T T
  have hen : ∀ x, 0 ≤ e x := fun x => Finset.sum_nonneg fun i _ => covPair_nonneg ref x _
  have hb : ∀ x, e' x ≤ C1 ^ 2 * (m x + e x) := by
    intro x
    by_cases hx : x ∈ closure Ω
    · have ht : nativeCoreCovector ref T = covAction h g (nativeCoreCovector ref S) := by
        funext y
        exact coreMultiply_apply ref h g S y
      dsimp [e']
      rw [ht]
      exact hD _ (smooth_nativeCoreCovector ref S) x hx
    · have hz : x ∉ closure {x | T.toSection x ≠ 0} := by
        rw [coreMultiply_support]
        exact fun hn => hx (subset_closure (u.property hn))
      have hz' : e' x = 0 := nativeCore_gradient_zero ref T hz
      rw [hz']
      exact mul_nonneg (sq_nonneg C1) (add_nonneg (covPair_nonneg ref x _) (hen x))
  have hd := integral_mono he' ((hm.add he).const_mul (C1 ^ 2)) hb
  rw [integral_const_mul] at hd
  simp only [Pi.add_apply] at hd
  rw [integral_add hm he] at hd
  have hmass := coreMultiply_L2_bound ref h g Ω C0 hC0 hB ⟨S, u.property⟩
  have hmass2 := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg hC0 (norm_nonneg _))).mpr hmass
  rw [mul_pow] at hmass2
  change ‖(T : TensorL2 0 1 ref)‖ ^ 2 ≤ C0 ^ 2 * ‖(S : TensorL2 0 1 ref)‖ ^ 2 at hmass2
  change ‖smoothToTensorH1Compl ref 0 1 ⟨T⟩‖ ≤ C * ‖smoothToTensorH1Compl ref 0 1 u.val‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, hCsq, nativeH1_core_norm_sq, nativeH1_core_norm_sq]
  rw [nativeCore_norm_sq, nativeCore_norm_sq] at hmass2
  have heint : 0 ≤ ∫ x, e x ∂μ := integral_nonneg hen
  change (∫ x, covPair ref x (nativeCoreCovector ref T x)
    (nativeCoreCovector ref T x) ∂μ) + (∫ x, e' x ∂μ) ≤
    (C0 ^ 2 + C1 ^ 2) * ((∫ x, m x ∂μ) + ∫ x, e x ∂μ)
  nlinarith [mul_nonneg (sq_nonneg C0) heint]

/-- The genuine interior H¹ core maps into its original closed native space. -/
def nativeInteriorH1Map (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    interiorH1Core h Ω 0 1 →ₗ[ℝ] nativeH10 h Ω 0 1 :=
  (interiorH1Map h Ω 0 1).codRestrict _ fun u => by
    rw [nativeH10_eq_closedCoreRange]
    exact (interiorH1Map h Ω 0 1).range.le_topologicalClosure ⟨u, rfl⟩

/-- Density here is in the actual zero-trace completion, not a larger Sobolev space. -/
theorem nativeInteriorH1Map_dense (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    DenseRange (nativeInteriorH1Map h Ω) := by
  intro x
  rw [closure_subtype]
  have he : Subtype.val '' Set.range (nativeInteriorH1Map h Ω) =
      Set.range (interiorH1Map h Ω 0 1) := by
    ext w
    constructor
    · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨nativeInteriorH1Map h Ω c, ⟨c, rfl⟩, rfl⟩
  rw [he]
  exact (nativeH10_eq_closedCoreRange h Ω 0 1).le x.property

private local instance nativeH10Complete (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    CompleteSpace (nativeH10 h Ω 0 1) := by
  rw [nativeH10_eq_closedCoreRange]
  infer_instance

/-- Native inclusion has its original physical core value. -/
theorem nativeInclusion_core (h : SmoothRiemannianMetric I M) (Ω : Set M)
    (ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1)
    (hι : IsNativeInclusion h Ω ι) (u : interiorH1Core h Ω 0 1) :
    ι (nativeInteriorH1Map h Ω u) = nativeInteriorL2Map h Ω ⟨u.val.toCcTensor, u.property⟩ := by
  apply Subtype.ext
  rw [hι.1]
  exact TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe h 0 1 u.val

/-- The full H¹₀ multiplier is produced from compact geometric bounds and the genuine
core, with both inclusions and inverse inclusions proved by density. -/
theorem h10Multiplier : H10MultiplierContract (I := I) (M := M) := by
  intro h g Ω _ hΩ ι hι
  let : CompleteSpace (nativeDomainL2 h Ω 0 1) := by
    rw [nativeDomainL2_eq_closedCoreRange]
    infer_instance
  obtain ⟨C, hC, hforward, hinverse⟩ := fixed_compact_covCoefficient_bounds h g (closure Ω) hΩ
  have hCnn : 0 ≤ C := zero_le_one.trans hC
  have hf : ∃ K : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 (interiorMultiplier h h g Ω u)‖ ≤
        K * ‖interiorL2Map h Ω 0 1 u‖ :=
    ⟨C, coreMultiply_L2_bound h h g Ω C hCnn hforward⟩
  have hi : ∃ K : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 ((interiorMultiplier h h g Ω).symm u)‖ ≤
        K * ‖interiorL2Map h Ω 0 1 u‖ :=
    ⟨C, coreMultiply_L2_bound h g h Ω C hCnn hinverse⟩
  have hf1 := coreMultiply_H1_bound h h g Ω hΩ
  have hi1 : ∃ K : ℝ, ∀ u : interiorH1Core h Ω 0 1,
      ‖interiorH1Map h Ω 0 1 ((interiorH1Multiplier h h g Ω).symm u)‖ ≤
        K * ‖interiorH1Map h Ω 0 1 u‖ := coreMultiply_H1_bound h g h Ω hΩ
  let A := nativeL2Multiplier h g Ω hf hi
  let B := interiorH1Multiplier h h g Ω
  let e := nativeInteriorH1Map h Ω
  let A1 := extendCoreEquiv B e (nativeInteriorH1Map_dense h Ω) hf1 hi1
  refine ⟨A, A1, (nativeL2Multiplier_actions h g Ω hf hi).1,
    (nativeL2Multiplier_actions h g Ω hf hi).2, ?_, ?_⟩
  · apply intertwine_of_actual_core e (nativeInteriorH1Map_dense h Ω) ι A A1 B.toLinearMap
    · exact extendCoreEquiv_core B e (nativeInteriorH1Map_dense h Ω) hf1 hi1
    · intro u
      rw [nativeInclusion_core h Ω ι hι, nativeInclusion_core h Ω ι hι]
      exact extendCoreEquiv_core (interiorMultiplier h h g Ω) (nativeInteriorL2Map h Ω)
        (nativeInteriorL2Map_dense h Ω) hf hi ⟨u.val.toCcTensor, u.property⟩
  · apply intertwine_of_actual_core e (nativeInteriorH1Map_dense h Ω) ι
      A.symm A1.symm B.symm.toLinearMap
    · exact extendCoreEquiv_inverse_core B e (nativeInteriorH1Map_dense h Ω) hf1 hi1
    · intro u
      rw [nativeInclusion_core h Ω ι hι, nativeInclusion_core h Ω ι hι]
      exact extendCoreEquiv_inverse_core (interiorMultiplier h h g Ω) (nativeInteriorL2Map h Ω)
        (nativeInteriorL2Map_dense h Ω) hf hi ⟨u.val.toCcTensor, u.property⟩
end Pro.MovingMass
