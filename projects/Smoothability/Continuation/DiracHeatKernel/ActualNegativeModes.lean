import Continuation.DiracHeatKernel.RegularityModes
import Continuation.DiracHeatSummability.ActualNegativeSummability

/-! Original negative energy modes in the completed H3 space and actual fibers. -/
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

local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric

private theorem negativeResolvent_basis_rate (j : negativeDiracEnergyMode s ρ a b ha hb) :
    negativeDiracEnergyResolvent s ρ a b ha hb
      (negativeDiracEnergyEigenbasis s ρ a b ha hb j) =
    ((negativeDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ •
      negativeDiracEnergyEigenbasis s ρ a b ha hb j :=
  (negativeDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
    (congrArg (fun z : ℂ => z • negativeDiracEnergyEigenbasis s ρ a b ha hb j)
      (negativeDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm)

private theorem negativeSqLift_power :
    (HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb).comp (negativeDiracEnergyResolventSqH3 s ρ a b ha hb) =
    negativeDiracEnergyResolvent s ρ a b ha hb ^ 2 := by
  simpa only [pow_two, ContinuousLinearMap.mul_def] using
    negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb

/-- The canonical representative of the actual energy mode in original H3. -/
def negativeDiracEnergyModeH3 (j : negativeDiracEnergyMode s ρ a b ha hb) : W₋ :=
  negativeDiracEnergyResolventSqH3 s ρ a b ha hb
    ((((negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
      negativeDiracEnergyEigenbasis s ρ a b ha hb j)

/-- The representative projects to the unchanged original L2 basis vector. -/
theorem negativeDiracEnergyModeH3_inclusion (j : negativeDiracEnergyMode s ρ a b ha hb) :
    HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (negativeDiracEnergyModeH3 s ρ a b ha hb j) =
    negativeDiracEnergyEigenbasis s ρ a b ha hb j :=
  by
    have hf := HilbertBasis.resolventPower_scaled_mode
      (negativeDiracEnergyEigenbasis s ρ a b ha hb)
      (negativeDiracEnergyRate s ρ a b ha hb)
      (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
      (negativeDiracEnergyResolvent s ρ a b ha hb)
      (negativeResolvent_basis_rate s ρ a b ha hb) 2 j
    exact (DFunLike.congr_fun (negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
      ((((negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
        negativeDiracEnergyEigenbasis s ρ a b ha hb j)).trans hf

/-- Values in the actual dependent spinor fibers; no smoothness is asserted. -/
def negativeDiracEnergyModeSection (j : negativeDiracEnergyMode s ρ a b ha hb) (x : M) : V₋ x :=
  negativeNativeH3Evaluation s ρ a b ha hb x (negativeDiracEnergyModeH3 s ρ a b ha hb j)

/-- One polynomial bound holds for every actual spectral mode and base point. -/
theorem negativeDiracEnergyModeSection_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : negativeDiracEnergyMode s ρ a b ha hb) (x : M),
      ‖negativeDiracEnergyModeSection s ρ a b ha hb j x‖ ≤
        C * (negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
  let : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  refine (negativeNativeH3Evaluation_bound s ρ a b ha hb).elim ?_
  intro A hA
  refine (negativeDiracEnergyResolventSqH3 s ρ a b ha hb).bound.elim ?_
  intro B hB
  refine ⟨A * B, mul_nonneg hA.1 hB.1.le, ?_⟩
  intro j x
  have hp : 0 ≤ (negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := sq_nonneg _
  have hm : ‖negativeDiracEnergyModeH3 s ρ a b ha hb j‖ ≤
      (negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 * B := by
    have hbnd := hB.2
      ((((negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
        negativeDiracEnergyEigenbasis s ρ a b ha hb j)
    have hn : ‖(((negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
        negativeDiracEnergyEigenbasis s ρ a b ha hb j‖ =
        (negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
        (negativeDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, mul_one]
    exact hbnd.trans_eq ((congrArg (fun z : ℝ => B * z) hn).trans (mul_comm _ _))
  exact (hA.2 x _).trans ((mul_le_mul_of_nonneg_left hm hA.1).trans_eq (by ring))

/-- Each original mode section has integrable squared norm and original L2 norm one. -/
theorem negativeDiracEnergyModeSection_integral_norm
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    Integrable (fun x => ‖negativeDiracEnergyModeSection s ρ a b ha hb j x‖ ^ 2)
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ x, ‖negativeDiracEnergyModeSection s ρ a b ha hb j x‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) = 1 := by
  have h := negativeNativeH3Evaluation_integral_norm s ρ a b ha hb
    (negativeDiracEnergyModeH3 s ρ a b ha hb j)
  have he := congrArg (fun z : L₋ => ‖z‖ ^ 2)
    (negativeDiracEnergyModeH3_inclusion s ρ a b ha hb j)
  refine ⟨h.1, h.2.trans (he.trans ?_)⟩
  rw [(negativeDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, one_pow]

end Smoothability.SpinSpinCCompatibility
