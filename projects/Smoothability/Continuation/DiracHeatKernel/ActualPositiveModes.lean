import Continuation.DiracHeatKernel.RegularityModes
import Continuation.DiracHeatSummability.ActualPositiveSummability

/-! Original positive energy modes in the completed H3 space and actual fibers. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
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
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance positiveFiberComplete (x : M) : CompleteSpace (V₊ x) := by
  let : FiniteDimensional ℂ (V₊ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
  exact FiniteDimensional.complete ℂ (V₊ x)

private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric

private theorem positiveResolvent_basis_rate (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracEnergyResolvent s ρ a b ha hb
      (positiveDiracEnergyEigenbasis s ρ a b ha hb j) =
    ((positiveDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  (positiveDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
    (congrArg (fun z : ℂ => z • positiveDiracEnergyEigenbasis s ρ a b ha hb j)
      (positiveDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm)

private theorem positiveSqLift_power :
    (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb).comp (positiveDiracEnergyResolventSqH3 s ρ a b ha hb) =
    positiveDiracEnergyResolvent s ρ a b ha hb ^ 2 := by
  simpa only [pow_two, ContinuousLinearMap.mul_def] using
    positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb

/-- The canonical representative of the actual energy mode in original H3. -/
def positiveDiracEnergyModeH3 (j : positiveDiracEnergyMode s ρ a b ha hb) : W₊ :=
  positiveDiracEnergyResolventSqH3 s ρ a b ha hb
    ((((positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j)

/-- The representative projects to the unchanged original L2 basis vector. -/
theorem positiveDiracEnergyModeH3_inclusion (j : positiveDiracEnergyMode s ρ a b ha hb) :
    HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (positiveDiracEnergyModeH3 s ρ a b ha hb j) =
    positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  by
    have hf := HilbertBasis.resolventPower_scaled_mode
      (positiveDiracEnergyEigenbasis s ρ a b ha hb)
      (positiveDiracEnergyRate s ρ a b ha hb)
      (positiveDiracEnergyRate_nonneg s ρ a b ha hb)
      (positiveDiracEnergyResolvent s ρ a b ha hb)
      (positiveResolvent_basis_rate s ρ a b ha hb) 2 j
    exact (DFunLike.congr_fun (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
      ((((positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
        positiveDiracEnergyEigenbasis s ρ a b ha hb j)).trans hf

/-- Values in the actual dependent spinor fibers; no smoothness is asserted. -/
def positiveDiracEnergyModeSection (j : positiveDiracEnergyMode s ρ a b ha hb) (x : M) : V₊ x :=
  positiveNativeH3Evaluation s ρ a b ha hb x (positiveDiracEnergyModeH3 s ρ a b ha hb j)

/-- One polynomial bound holds for every actual spectral mode and base point. -/
theorem positiveDiracEnergyModeSection_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : positiveDiracEnergyMode s ρ a b ha hb) (x : M),
      ‖positiveDiracEnergyModeSection s ρ a b ha hb j x‖ ≤
        C * (positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
  let : NormedSpace ℂ W₊ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
  refine (positiveNativeH3Evaluation_bound s ρ a b ha hb).elim ?_
  intro A hA
  refine (positiveDiracEnergyResolventSqH3 s ρ a b ha hb).bound.elim ?_
  intro B hB
  refine ⟨A * B, mul_nonneg hA.1 hB.1.le, ?_⟩
  intro j x
  have hp : 0 ≤ (positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := sq_nonneg _
  have hm : ‖positiveDiracEnergyModeH3 s ρ a b ha hb j‖ ≤
      (positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 * B := by
    have hbnd := hB.2
      ((((positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
        positiveDiracEnergyEigenbasis s ρ a b ha hb j)
    have hn : ‖(((positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
        positiveDiracEnergyEigenbasis s ρ a b ha hb j‖ =
        (positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
        (positiveDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, mul_one]
    exact hbnd.trans_eq ((congrArg (fun z : ℝ => B * z) hn).trans (mul_comm _ _))
  exact (hA.2 x _).trans ((mul_le_mul_of_nonneg_left hm hA.1).trans_eq (by ring))

/-- Each original mode section has integrable squared norm and original L2 norm one. -/
theorem positiveDiracEnergyModeSection_integral_norm
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    Integrable (fun x => ‖positiveDiracEnergyModeSection s ρ a b ha hb j x‖ ^ 2)
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ x, ‖positiveDiracEnergyModeSection s ρ a b ha hb j x‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) = 1 := by
  have h := positiveNativeH3Evaluation_integral_norm s ρ a b ha hb
    (positiveDiracEnergyModeH3 s ρ a b ha hb j)
  have he := congrArg (fun z : L₊ => ‖z‖ ^ 2)
    (positiveDiracEnergyModeH3_inclusion s ρ a b ha hb j)
  refine ⟨h.1, h.2.trans (he.trans ?_)⟩
  rw [(positiveDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, one_pow]

end Smoothability.SpinSpinCCompatibility
