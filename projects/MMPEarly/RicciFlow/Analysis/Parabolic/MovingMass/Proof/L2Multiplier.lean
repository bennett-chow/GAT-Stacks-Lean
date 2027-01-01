/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.LocalizedCompletion
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.PhysicalPairing
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.CompactCoefficient

/-! The physical interior core and its exact action in the original native L² space. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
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

/-- The genuine localized core, with its original physical completion as codomain. -/
def nativeInteriorL2Map (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    interiorCore h Ω 0 1 →ₗ[ℝ] nativeDomainL2 h Ω 0 1 :=
  (interiorL2Map h Ω 0 1).codRestrict _ fun u => by
    rw [nativeDomainL2_eq_closedCoreRange]
    exact (interiorL2Map h Ω 0 1).range.le_topologicalClosure ⟨u, rfl⟩

/-- The original localized closed space is precisely the closure of this physical core. -/
theorem nativeInteriorL2Map_dense (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    DenseRange (nativeInteriorL2Map h Ω) := by
  intro x
  rw [closure_subtype]
  have he : Subtype.val '' Set.range (nativeInteriorL2Map h Ω) =
      Set.range (interiorL2Map h Ω 0 1) := by
    ext w
    constructor
    · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨nativeInteriorL2Map h Ω c, ⟨c, rfl⟩, rfl⟩
  rw [he]
  exact (nativeDomainL2_eq_closedCoreRange h Ω 0 1).le x.property

private local instance nativeDomainComplete (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    CompleteSpace (nativeDomainL2 h Ω 0 1) := by
  rw [nativeDomainL2_eq_closedCoreRange]
  infer_instance

/-- Extension of the actual coefficient to the same physical L² space. The two core
bounds are discharged by the geometric estimates in the full multiplier producer. -/
def nativeL2Multiplier (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (hf : ∃ C : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 (interiorMultiplier h h g Ω u)‖ ≤
        C * ‖interiorL2Map h Ω 0 1 u‖)
    (hi : ∃ C : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 ((interiorMultiplier h h g Ω).symm u)‖ ≤
        C * ‖interiorL2Map h Ω 0 1 u‖) :
    nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1 :=
  extendCoreEquiv (interiorMultiplier h h g Ω) (nativeInteriorL2Map h Ω)
    (nativeInteriorL2Map_dense h Ω) hf hi

/-- The extension and its inverse satisfy both literal physical core predicates. -/
theorem nativeL2Multiplier_actions (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (hf : ∃ C : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 (interiorMultiplier h h g Ω u)‖ ≤
        C * ‖interiorL2Map h Ω 0 1 u‖)
    (hi : ∃ C : ℝ, ∀ u : interiorCore h Ω 0 1,
      ‖interiorL2Map h Ω 0 1 ((interiorMultiplier h h g Ω).symm u)‖ ≤
        C * ‖interiorL2Map h Ω 0 1 u‖) :
    L2Action h g Ω (nativeL2Multiplier h g Ω hf hi) ∧
      L2InverseAction h g Ω (nativeL2Multiplier h g Ω hf hi) := by
  constructor
  · intro u hu f hfval
    have hfe : f = nativeInteriorL2Map h Ω ⟨u, hu⟩ := Subtype.ext hfval
    refine ⟨coreMultiply h h g u, ?_, ?_, ?_⟩
    · rw [coreMultiply_support]
      exact hu
    · intro x
      exact coreMultiply_apply h h g u x
    · rw [hfe]
      exact congrArg Subtype.val (extendCoreEquiv_core
        (interiorMultiplier h h g Ω) (nativeInteriorL2Map h Ω)
        (nativeInteriorL2Map_dense h Ω) hf hi ⟨u, hu⟩)
  · intro u hu f hfval
    have hfe : f = nativeInteriorL2Map h Ω ⟨u, hu⟩ := Subtype.ext hfval
    refine ⟨coreMultiply h g h u, ?_, ?_, ?_⟩
    · rw [coreMultiply_support]
      exact hu
    · intro x
      exact coreMultiply_apply h g h u x
    · rw [hfe]
      exact congrArg Subtype.val (extendCoreEquiv_inverse_core
        (interiorMultiplier h h g Ω) (nativeInteriorL2Map h Ω)
        (nativeInteriorL2Map_dense h Ω) hf hi ⟨u, hu⟩)
omit [T2Space M] [SigmaCompactSpace M] in
/-- The native rank-(0,1) fiber pairing is the original physical cometric pairing. -/
theorem nativeTensorInner_covPair (h : SmoothRiemannianMetric I M) (x : M)
    (S T : TensorRSSpace 0 1 I x) :
    tensorInnerPointwise h 0 1 x (TensorRSSpace.toModel S) (TensorRSSpace.toModel T) =
      covPair h x (nativeCovector x S) (nativeCovector x T) := by
  rw [tensorInnerPointwise_eq_inner0S]
  rfl

/-- Integrability is proved in the original Borel physical measure. -/
theorem nativeCore_covPair_integrable (h : SmoothRiemannianMetric I M)
    (u v : SmoothCcTensor h 0 1) :
    Integrable (fun x => covPair h x (nativeCoreCovector h u x) (nativeCoreCovector h v x))
      (riemannianVolumeMeasure I M h) := by
  apply (SmoothCcTensor.integrable_inner_cross u v).congr
  exact Filter.Eventually.of_forall fun x => nativeTensorInner_covPair h x _ _

/-- The native physical core norm is exactly the integral used by the mass multiplier. -/
theorem nativeCore_norm_sq (h : SmoothRiemannianMetric I M) (u : SmoothCcTensor h 0 1) :
    ‖(u : TensorL2 0 1 h)‖ ^ 2 =
      ∫ x, covPair h x (nativeCoreCovector h u x) (nativeCoreCovector h u x)
        ∂riemannianVolumeMeasure I M h := by
  rw [← real_inner_self_eq_norm_sq, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => nativeTensorInner_covPair h x _ _

/-- A physical pointwise bound on the compact domain controls the actual native L² core. -/
theorem coreMultiply_L2_bound (ref h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (C : ℝ) (hC : 0 ≤ C) (hB : CovBound ref (covCoefficient h g) (closure Ω) C)
    (u : interiorCore ref Ω 0 1) :
    ‖interiorL2Map ref Ω 0 1 (interiorMultiplier ref h g Ω u)‖ ≤
      C * ‖interiorL2Map ref Ω 0 1 u‖ := by
  have hb : ∀ x, covPair ref x (nativeCoreCovector ref (coreMultiply ref h g u.val) x)
      (nativeCoreCovector ref (coreMultiply ref h g u.val) x) ≤
      C ^ 2 * covPair ref x (nativeCoreCovector ref u.val x) (nativeCoreCovector ref u.val x) := by
    intro x
    rw [coreMultiply_apply]
    by_cases hx : x ∈ closure Ω
    · have hd := hB x hx (nativeCoreCovector ref u.val x)
      have hn := covPair_nonneg ref x (nativeCoreCovector ref u.val x)
      have hn' := covPair_nonneg ref x (covCoefficient h g x (nativeCoreCovector ref u.val x))
      have hs := mul_self_le_mul_self (show 0 ≤ covNorm ref x
        (covCoefficient h g x (nativeCoreCovector ref u.val x)) from Real.sqrt_nonneg _) hd
      dsimp [covNorm] at hs
      rw [Real.mul_self_sqrt hn', mul_mul_mul_comm, Real.mul_self_sqrt hn] at hs
      rw [← sq] at hs
      exact hs
    · have hz : u.val.toSection x = 0 := by
        by_contra hn
        exact hx (subset_closure (u.property (subset_closure hn)))
      have hcov : nativeCoreCovector ref u.val x = 0 := by
        change nativeCovector x (u.val.toSection x) = 0
        rw [hz]
        rfl
      rw [hcov]
      simp [covCoefficient, covPair_eq_sharp, metricSharp]
  have hint := integral_mono (nativeCore_covPair_integrable ref _ _)
    ((nativeCore_covPair_integrable ref u.val u.val).const_mul (C ^ 2)) hb
  rw [integral_const_mul, ← nativeCore_norm_sq, ← nativeCore_norm_sq] at hint
  change ‖(coreMultiply ref h g u.val : TensorL2 0 1 ref)‖ ≤
    C * ‖(u.val : TensorL2 0 1 ref)‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hint
/-- The full native L² multiplier and its inverse are produced from the actual metrics.
The required compact coefficient constants were derived above; none are hypotheses. -/
theorem l2Multiplier : L2MultiplierContract (I := I) (M := M) := by
  intro h g Ω _ hΩ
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
  exact ⟨nativeL2Multiplier h g Ω hf hi, nativeL2Multiplier_actions h g Ω hf hi⟩
end Pro.MovingMass
