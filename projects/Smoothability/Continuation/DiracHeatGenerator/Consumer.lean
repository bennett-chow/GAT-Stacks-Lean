import Continuation.DiracHeatGenerator.All

/-! Original smooth inputs recover their actual H3 section at time zero. -/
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

local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "S₊" => Spin4.PositiveSmoothL2 Cₛ s.metric
local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric

/-- Actual positive-time heat recovers a literal smooth input in its original H3 norm. -/
example {α : Type*} {l : Filter α} (t : α → ℝ) (ht : ∀ z, 0 < t z)
    (ht0 : Tendsto t l (𝓝 0)) (ψ : S₊) :
    Tendsto (fun z => positiveDiracHeatH3 s ρ a b ha hb (t z) (ht z) (e₊ ψ))
      l (𝓝 (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb ψ)) := by
  let w₀ : L₊ := e₊ (((1 + positiveSmoothDiracSquare s : S₊ →ₗ[ℂ] S₊) ^ 2) ψ)
  have hh := positiveDiracHeatH3_tendsto_zero_of_graph_input s ρ a b ha hb t ht ht0
    (fun _ => e₊ ψ) (fun _ => w₀) w₀
    (fun _ => positiveDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ)
    tendsto_const_nhds
  have hq : positiveDiracEnergyResolventSqH3 s ρ a b ha hb w₀ =
      HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb ψ := by
    apply positiveDonorH3Inclusion_injective s ρ a b ha hb
    exact (DFunLike.congr_fun (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
      w₀).trans ((positiveDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ).trans
        (HermitianSectionH3.inclusion_smoothEmbedding (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb ψ).symm)
  exact (congrArg (fun z : W₊ => Tendsto
    (fun z => positiveDiracHeatH3 s ρ a b ha hb (t z) (ht z) (e₊ ψ)) l (𝓝 z)) hq).mp hh

/-- Actual positive-time heat recovers a literal smooth input in its original H3 norm. -/
example {α : Type*} {l : Filter α} (t : α → ℝ) (ht : ∀ z, 0 < t z)
    (ht0 : Tendsto t l (𝓝 0)) (ψ : S₋) :
    Tendsto (fun z => negativeDiracHeatH3 s ρ a b ha hb (t z) (ht z) (e₋ ψ))
      l (𝓝 (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb ψ)) := by
  let w₀ : L₋ := e₋ (((1 + negativeSmoothDiracSquare s : S₋ →ₗ[ℂ] S₋) ^ 2) ψ)
  have hh := negativeDiracHeatH3_tendsto_zero_of_graph_input s ρ a b ha hb t ht ht0
    (fun _ => e₋ ψ) (fun _ => w₀) w₀
    (fun _ => negativeDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ)
    tendsto_const_nhds
  have hq : negativeDiracEnergyResolventSqH3 s ρ a b ha hb w₀ =
      HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb ψ := by
    apply negativeDonorH3Inclusion_injective s ρ a b ha hb
    exact (DFunLike.congr_fun (negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb)
      w₀).trans ((negativeDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ).trans
        (HermitianSectionH3.inclusion_smoothEmbedding (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb ψ).symm)
  exact (congrArg (fun z : W₋ => Tendsto
    (fun z => negativeDiracHeatH3 s ρ a b ha hb (t z) (ht z) (e₋ ψ)) l (𝓝 z)) hq).mp hh

end Smoothability.SpinSpinCCompatibility
