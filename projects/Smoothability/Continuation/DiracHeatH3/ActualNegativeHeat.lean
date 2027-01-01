import Continuation.DiracHeatH3.HeatRegularityLift
import Continuation.DiracH3Evaluation.ActualNegativeEvaluation
import Continuation.DiracHeat.Semigroup

/-! Heat evolution into the unchanged native negative H3 space. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
  energyResolventCompatibility_positive_norm energyResolventCompatibility_positive_inner
  energyResolventCompatibility_positive_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH3EvaluationBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

private local instance negativeFiberComplete (x : M) : CompleteSpace (V₋ x) := by
  let : FiniteDimensional ℂ (V₋ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
  exact FiniteDimensional.complete ℂ (V₋ x)

private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

private local instance negativeEvaluationNorm (x : M) : Norm (W₋ →L[ℂ] V₋ x) := by
  let : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  exact ContinuousLinearMap.hasOpNorm


local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric

private theorem negativeResolvent_basis_rate (j : negativeDiracEnergyMode s ρ a b ha hb) :
    negativeDiracEnergyResolvent s ρ a b ha hb
      (negativeDiracEnergyEigenbasis s ρ a b ha hb j) =
    ((negativeDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ •
      negativeDiracEnergyEigenbasis s ρ a b ha hb j :=
  (negativeDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
    (congrArg (fun z : ℂ => z • negativeDiracEnergyEigenbasis s ρ a b ha hb j)
      (negativeDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm)

/-- Positive-time evolution into the original negative H3 completion, using
exactly the original squared-resolvent lift and spectral multiplier. -/
def negativeDiracHeatH3 (t : ℝ) (ht : 0 < t) : L₋ →L[ℂ] W₋ :=
  (negativeDiracEnergyResolventSqH3 s ρ a b ha hb).comp
    ((negativeDiracEnergyEigenbasis s ρ a b ha hb).shiftedHeat
      (negativeDiracEnergyRate s ρ a b ha hb)
      (negativeDiracEnergyRate_nonneg s ρ a b ha hb) 2 t ht)

/-- Projection to the original L2 space is the actual named heat operator. -/
theorem negativeDiracHeatH3_inclusion (t : ℝ) (ht : 0 < t) :
    (HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb).comp (negativeDiracHeatH3 s ρ a b ha hb t ht) =
      negativeDiracHeat s ρ a b ha hb t.toNNReal := by
  have hfactor := HilbertBasis.resolvent_pow_comp_shiftedHeat
    (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
    (negativeDiracEnergyResolvent s ρ a b ha hb)
    (negativeResolvent_basis_rate s ρ a b ha hb) 2 t ht
  apply ContinuousLinearMap.ext
  intro f
  exact (DFunLike.congr_fun (negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
    ((negativeDiracEnergyEigenbasis s ρ a b ha hb).shiftedHeat
      (negativeDiracEnergyRate s ρ a b ha hb)
      (negativeDiracEnergyRate_nonneg s ρ a b ha hb) 2 t ht f)).trans
    (DFunLike.congr_fun hfactor f)

/-- Faithfulness fixes the H3 representative uniquely. -/
theorem negativeDiracHeatH3_unique (t : ℝ) (ht : 0 < t) (Q : L₋ →L[ℂ] W₋)
    (hQ : (HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb).comp Q = negativeDiracHeat s ρ a b ha hb t.toNNReal) :
    Q = negativeDiracHeatH3 s ρ a b ha hb t ht := by
  apply ContinuousLinearMap.ext
  intro f
  apply negativeDonorH3Inclusion_injective s ρ a b ha hb
  exact (DFunLike.congr_fun hQ f).trans
    (DFunLike.congr_fun (negativeDiracHeatH3_inclusion s ρ a b ha hb t ht) f).symm

/-- The original H3 norm of heat evolution has a uniform t^(-2) bound. -/
theorem negativeDiracHeatH3_smallTime_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ f : L₋,
      ‖negativeDiracHeatH3 s ρ a b ha hb t ht f‖ ≤ (C / t ^ 2) * ‖f‖ := by
  let : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  let Q := negativeDiracEnergyResolventSqH3 s ρ a b ha hb
  refine Q.bound.elim ?_
  intro B hB
  let c : ℝ := Real.exp 1 * (Nat.factorial 2 : ℝ) * (2 : ℝ) ^ 2
  refine ⟨B * c, mul_nonneg hB.1.le (by dsimp [c]; positivity), ?_⟩
  intro t ht ht1 f
  have h := ((negativeDiracEnergyEigenbasis s ρ a b ha hb).shiftedHeat
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) 2 t ht).le_of_opNorm_le
      (HilbertBasis.shiftedHeat_smallTime_norm_le
        (negativeDiracEnergyEigenbasis s ρ a b ha hb)
        (negativeDiracEnergyRate s ρ a b ha hb)
        (negativeDiracEnergyRate_nonneg s ρ a b ha hb) 2 t ht ht1) f
  exact (hB.2 _).trans ((mul_le_mul_of_nonneg_left h hB.1.le).trans_eq
    (by dsimp [c]; ring))

/-- The t^(-2) estimate holds uniformly in the actual base point. -/
theorem negativeDiracHeatH3_evaluation_smallTime_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ (x : M) (f : L₋),
      ‖negativeNativeH3Evaluation s ρ a b ha hb x
        (negativeDiracHeatH3 s ρ a b ha hb t ht f)‖ ≤ (C / t ^ 2) * ‖f‖ := by
  refine (negativeNativeH3Evaluation_bound s ρ a b ha hb).elim ?_
  intro A hA
  refine (negativeDiracHeatH3_smallTime_bound s ρ a b ha hb).elim ?_
  intro B hB
  refine ⟨A * B, mul_nonneg hA.1 hB.1, ?_⟩
  intro t ht ht1 x f
  exact (hA.2 x _).trans ((mul_le_mul_of_nonneg_left (hB.2 t ht ht1 f) hA.1).trans_eq
    (by ring))

/-- On an original squared-resolvent input, heat can be applied before its H3 lift. -/
theorem negativeDiracHeatH3_resolvent_sq (t : ℝ) (ht : 0 < t) (f : L₋) :
    negativeDiracHeatH3 s ρ a b ha hb t ht
      (negativeDiracEnergyResolvent s ρ a b ha hb
        (negativeDiracEnergyResolvent s ρ a b ha hb f)) =
    negativeDiracEnergyResolventSqH3 s ρ a b ha hb
      (negativeDiracHeat s ρ a b ha hb t.toNNReal f) := by
  apply negativeDonorH3Inclusion_injective s ρ a b ha hb
  have hc := DFunLike.congr_fun
    ((negativeDiracHeat_commute_resolvent s ρ a b ha hb t.toNNReal).pow_left 2).eq f
  exact (DFunLike.congr_fun (negativeDiracHeatH3_inclusion s ρ a b ha hb t ht)
    (negativeDiracEnergyResolvent s ρ a b ha hb
      (negativeDiracEnergyResolvent s ρ a b ha hb f))).trans
    (hc.symm.trans (DFunLike.congr_fun
      (negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
      (negativeDiracHeat s ρ a b ha hb t.toNNReal f)).symm)

/-- Original squared-resolvent inputs have a time-independent fiber bound. -/
theorem negativeDiracHeatH3_evaluation_resolvent_sq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t) (x : M) (f : L₋),
      ‖negativeNativeH3Evaluation s ρ a b ha hb x
        (negativeDiracHeatH3 s ρ a b ha hb t ht
          (negativeDiracEnergyResolvent s ρ a b ha hb
            (negativeDiracEnergyResolvent s ρ a b ha hb f)))‖ ≤ C * ‖f‖ := by
  let : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  refine (negativeNativeH3Evaluation_bound s ρ a b ha hb).elim ?_
  intro A hA
  let Q := negativeDiracEnergyResolventSqH3 s ρ a b ha hb
  refine Q.bound.elim ?_
  intro B hB
  refine ⟨A * B, mul_nonneg hA.1 hB.1.le, ?_⟩
  intro t ht x f
  have heq := congrArg (fun w : W₋ => ‖negativeNativeH3Evaluation s ρ a b ha hb x w‖)
    (negativeDiracHeatH3_resolvent_sq s ρ a b ha hb t ht f)
  refine heq.le.trans ?_
  have hheat := (negativeDiracHeat s ρ a b ha hb t.toNNReal).le_of_opNorm_le
    (negativeDiracHeat_norm_le s ρ a b ha hb t.toNNReal) f
  simp only [one_mul] at hheat
  calc
    _ ≤ A * ‖Q (negativeDiracHeat s ρ a b ha hb t.toNNReal f)‖ := hA.2 x _
    _ ≤ A * (B * ‖negativeDiracHeat s ρ a b ha hb t.toNNReal f‖) :=
      mul_le_mul_of_nonneg_left (hB.2 _) hA.1
    _ ≤ A * (B * ‖f‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hheat hB.1.le) hA.1
    _ = _ := by ring

end Smoothability.SpinSpinCCompatibility
