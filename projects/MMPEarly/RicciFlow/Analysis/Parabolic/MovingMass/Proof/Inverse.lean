/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.OperatorDerivative

/-! Actual forward and inverse realizations on the same physical completions. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance nativeDomainComplete (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    CompleteSpace (nativeDomainL2 h Ω 0 1) := by
  rw [nativeDomainL2_eq_closedCoreRange]
  infer_instance


/-- The literal physical action determines the forward core image uniquely. -/
theorem l2Action_core (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h g Ω A) (u : interiorCore h Ω 0 1) :
    A (nativeInteriorL2Map h Ω u) =
      nativeInteriorL2Map h Ω (interiorMultiplier h h g Ω u) := by
  obtain ⟨v, _, hv, ha⟩ := hA u.val u.property (nativeInteriorL2Map h Ω u) rfl
  have he : v = coreMultiply h h g u.val := by
    apply nativeCoreCovector_injective h
    funext x
    rw [hv, coreMultiply_apply]
  apply Subtype.ext
  rw [he] at ha
  exact ha

/-- The literal inverse action determines its core image in the same fixed space. -/
theorem l2InverseAction_core (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2InverseAction h g Ω A) (u : interiorCore h Ω 0 1) :
    A.symm (nativeInteriorL2Map h Ω u) =
      nativeInteriorL2Map h Ω ((interiorMultiplier h h g Ω).symm u) := by
  obtain ⟨v, _, hv, ha⟩ := hA u.val u.property (nativeInteriorL2Map h Ω u) rfl
  have he : v = coreMultiply h g h u.val := by
    apply nativeCoreCovector_injective h
    funext x
    rw [hv, coreMultiply_apply]
  apply Subtype.ext
  rw [he] at ha
  exact ha

/-- Native inclusion is injective, so the physical L² action fixes the H¹ core action. -/
theorem h10Action_core [I.Boundaryless] (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1)
    (hι : IsNativeInclusion h Ω ι)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (A1 : nativeH10 h Ω 0 1 ≃L[ℝ] nativeH10 h Ω 0 1)
    (hA : L2Action h g Ω A) (hi : ∀ v, ι (A1 v) = A (ι v))
    (u : interiorH1Core h Ω 0 1) :
    A1 (nativeInteriorH1Map h Ω u) =
      nativeInteriorH1Map h Ω (interiorH1Multiplier h h g Ω u) := by
  apply hι.2.1
  rw [hi, nativeInclusion_core h Ω ι hι, nativeInclusion_core h Ω ι hι]
  exact l2Action_core h g Ω A hA ⟨u.val.toCcTensor, u.property⟩

/-- The inverse H¹ core value is forced by the original inclusion and inverse mass action. -/
theorem h10InverseAction_core [I.Boundaryless] (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1)
    (hι : IsNativeInclusion h Ω ι)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (A1 : nativeH10 h Ω 0 1 ≃L[ℝ] nativeH10 h Ω 0 1)
    (hA : L2InverseAction h g Ω A) (hi : ∀ v, ι (A1.symm v) = A.symm (ι v))
    (u : interiorH1Core h Ω 0 1) :
    A1.symm (nativeInteriorH1Map h Ω u) =
      nativeInteriorH1Map h Ω ((interiorH1Multiplier h h g Ω).symm u) := by
  apply hι.2.1
  rw [hi, nativeInclusion_core h Ω ι hι, nativeInclusion_core h Ω ι hι]
  exact l2InverseAction_core h g Ω A hA ⟨u.val.toCcTensor, u.property⟩

/-- Every realization of the literal core action equals the actual coefficient extension. -/
theorem l2Action_eq_coefficient (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (hΩ : IsCompact (closure Ω))
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h g Ω A) :
    A.toContinuousLinearMap =
      nativeCoefficient h (covCoefficientCLM h g) (covCoefficientCLM_smooth h g) Ω := by
  apply ContinuousLinearMap.ext
  intro w
  refine (nativeInteriorL2Map_dense h Ω).induction_on w
    (isClosed_eq A.continuous (ContinuousLinearMap.continuous _)) ?_
  intro u
  change A (nativeInteriorL2Map h Ω u) =
    nativeCoefficient h (covCoefficientCLM h g) (covCoefficientCLM_smooth h g) Ω
      (nativeInteriorL2Map h Ω u)
  rw [l2Action_core h g Ω A hA, nativeCoefficient_core h _ _ Ω hΩ]
  congr 1

/-- Uniform physical zeroth and first-order bounds give an explicit uniform H¹ core bound. -/
theorem coreMultiply_H1_uniform [I.Boundaryless]
    (ref h g : SmoothRiemannianMetric I M) (Ω : Set M)
    {C0 C1 : ℝ} (hC0 : 0 ≤ C0)
    (hB : CovBound ref (covCoefficient h g) (closure Ω) C0)
    (hD : ∀ u : CovectorField I M, CompactSmoothCovector u → ∀ x ∈ closure Ω,
      covectorGradient ref (covAction h g u) (covAction h g u) x ≤
        C1 ^ 2 * (covPair ref x (u x) (u x) + covectorGradient ref u u x))
    (u : interiorH1Core ref Ω 0 1) :
    ‖interiorH1Map ref Ω 0 1 (interiorH1Multiplier ref h g Ω u)‖ ≤
      Real.sqrt (C0 ^ 2 + C1 ^ 2) * ‖interiorH1Map ref Ω 0 1 u‖ := by
  let C := Real.sqrt (C0 ^ 2 + C1 ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = C0 ^ 2 + C1 ^ 2 := Real.sq_sqrt (by positivity)
  change ‖interiorH1Map ref Ω 0 1 (interiorH1Multiplier ref h g Ω u)‖ ≤
    C * ‖interiorH1Map ref Ω 0 1 u‖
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
      apply hD _ ⟨smooth_nativeCoreCovector ref S, ?_⟩ x hx
      refine ⟨covectorSupport (nativeCoreCovector ref S), ?_, ?_⟩
      · rw [nativeCovector_support]
        exact S.hasCompactSupport
      · intro y hy
        by_contra hn
        exact hy (subset_closure hn)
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

/-- The forward physical L² bound extends to the entire original completion. -/
theorem l2Action_norm (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h g Ω A) {C : ℝ} (hC : 0 ≤ C)
    (hb : CovBound h (covCoefficient h g) (closure Ω) C) :
    ‖A.toContinuousLinearMap‖ ≤ C := by
  apply opNorm_le_of_core (nativeInteriorL2Map h Ω) (nativeInteriorL2Map_dense h Ω) _ C hC
  intro u
  change ‖A (nativeInteriorL2Map h Ω u)‖ ≤ C * ‖nativeInteriorL2Map h Ω u‖
  rw [l2Action_core h g Ω A hA]
  exact coreMultiply_L2_bound h h g Ω C hC hb u

/-- The inverse physical L² bound holds in the same fixed completion. -/
theorem l2InverseAction_norm (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2InverseAction h g Ω A) {C : ℝ} (hC : 0 ≤ C)
    (hb : CovBound h (covCoefficient g h) (closure Ω) C) :
    ‖A.symm.toContinuousLinearMap‖ ≤ C := by
  apply opNorm_le_of_core (nativeInteriorL2Map h Ω) (nativeInteriorL2Map_dense h Ω) _ C hC
  intro u
  change ‖A.symm (nativeInteriorL2Map h Ω u)‖ ≤ C * ‖nativeInteriorL2Map h Ω u‖
  rw [l2InverseAction_core h g Ω A hA]
  exact coreMultiply_L2_bound h g h Ω C hC hb u

/-- Uniform physical core energy control gives the full forward H¹ operator bound. -/
theorem h10Action_norm [I.Boundaryless] (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1)
    (hι : IsNativeInclusion h Ω ι)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (A1 : nativeH10 h Ω 0 1 ≃L[ℝ] nativeH10 h Ω 0 1)
    (hA : L2Action h g Ω A) (hi : ∀ v, ι (A1 v) = A (ι v))
    {C : ℝ} (hC : 0 ≤ C) (hb : CovBound h (covCoefficient h g) (closure Ω) C)
    (hd : CovFirstOrderBound h g (closure Ω) C) :
    ‖A1.toContinuousLinearMap‖ ≤ Real.sqrt (C ^ 2 + C ^ 2) := by
  apply opNorm_le_of_core (nativeInteriorH1Map h Ω) (nativeInteriorH1Map_dense h Ω)
    _ _ (Real.sqrt_nonneg _)
  intro u
  change ‖A1 (nativeInteriorH1Map h Ω u)‖ ≤ _
  rw [h10Action_core h g Ω ι hι A A1 hA hi]
  exact coreMultiply_H1_uniform h h g Ω hC hb hd u

/-- Uniform inverse first-order control gives the full inverse H¹ operator bound. -/
theorem h10InverseAction_norm [I.Boundaryless] (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1)
    (hι : IsNativeInclusion h Ω ι)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (A1 : nativeH10 h Ω 0 1 ≃L[ℝ] nativeH10 h Ω 0 1)
    (hA : L2InverseAction h g Ω A) (hi : ∀ v, ι (A1.symm v) = A.symm (ι v))
    {C : ℝ} (hC : 0 ≤ C) (hb : CovBound h (covCoefficient g h) (closure Ω) C)
    (hd : ∀ u : CovectorField I M, CompactSmoothCovector u → ∀ x ∈ closure Ω,
      covectorGradient h (covAction g h u) (covAction g h u) x ≤
        C ^ 2 * (covPair h x (u x) (u x) + covectorGradient h u u x)) :
    ‖A1.symm.toContinuousLinearMap‖ ≤ Real.sqrt (C ^ 2 + C ^ 2) := by
  apply opNorm_le_of_core (nativeInteriorH1Map h Ω) (nativeInteriorH1Map_dense h Ω)
    _ _ (Real.sqrt_nonneg _)
  intro u
  change ‖A1.symm (nativeInteriorH1Map h Ω u)‖ ≤ _
  rw [h10InverseAction_core h g Ω ι hι A A1 hA hi]
  exact coreMultiply_H1_uniform h g h Ω hC hb hd u

end Pro.MovingMass
