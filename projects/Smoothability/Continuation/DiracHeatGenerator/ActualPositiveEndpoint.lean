import Continuation.DiracHeatGenerator.ActualPositiveEvolution
import Continuation.DiracHeatH3.ActualPositiveHeat

/-! Heat evolution into the unchanged native positive H3 space. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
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

private local instance positiveEvaluationNorm (x : M) : Norm (W₊ →L[ℂ] V₊ x) := by
  let : NormedSpace ℂ W₊ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
  exact ContinuousLinearMap.hasOpNorm


local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric

/-- At time zero, a convergent original squared-resolvent graph input
converges in the unchanged original H3 norm to its canonical lift. -/
theorem positiveDiracHeatH3_tendsto_zero_of_graph_input
    {α : Type*} {l : Filter α} (t : α → ℝ) (ht : ∀ z, 0 < t z)
    (ht0 : Tendsto t l (𝓝 0)) (u w : α → L₊) (w₀ : L₊)
    (hw : ∀ z, (positiveDiracEnergyResolvent s ρ a b ha hb ^ 2) (w z) = u z)
    (hw0 : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun z => positiveDiracHeatH3 s ρ a b ha hb (t z) (ht z) (u z))
      l (𝓝 (positiveDiracEnergyResolventSqH3 s ρ a b ha hb w₀)) := by
  have ht' : Tendsto (fun z => (t z).toNNReal) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.toNNReal_zero] using
      (continuous_real_toNNReal.tendsto 0).comp ht0
  have hh := ((positiveDiracHeat_continuous_uncurry s ρ a b ha hb).tendsto (0, w₀)).comp
    (ht'.prodMk_nhds hw0)
  have hh' : Tendsto (fun z => positiveDiracHeat s ρ a b ha hb (t z).toNNReal (w z))
      l (𝓝 w₀) := by
    simpa only [Function.comp_def, positiveDiracHeat_zero, ContinuousLinearMap.id_apply] using hh
  have hq := (positiveDiracEnergyResolventSqH3 s ρ a b ha hb).continuous.continuousAt.tendsto.comp
    hh'
  apply hq.congr'
  exact Filter.Eventually.of_forall (fun z =>
    ((congrArg (positiveDiracHeatH3 s ρ a b ha hb (t z) (ht z)) (hw z).symm).trans
      (positiveDiracHeatH3_resolvent_sq s ρ a b ha hb (t z) (ht z) (w z))).symm)

end Smoothability.SpinSpinCCompatibility
