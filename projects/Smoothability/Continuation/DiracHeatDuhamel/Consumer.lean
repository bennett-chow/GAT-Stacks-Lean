import Continuation.DiracHeatDuhamel.All

/-! Literal smooth-input derivatives after original H3 point evaluation. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
private theorem continuousLinearMap_derivative_tvs
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] (L : E →L[ℝ] F) (f : ℝ → E) (f' : E) (τ : ℝ)
    (hf : HasDerivAt f f' τ) : HasDerivAt (fun r => L (f r)) (L f') τ := by
  apply HasFDerivAt.of_isLittleOTVS
  have h := L.isBigOTVS_comp.trans_isLittleOTVS hf.hasFDerivAt.isLittleOTVS
  refine h.congr_left fun r => ?_
  change L (f r - f τ - (r - τ) • f') = L (f r) - L (f τ) - (r - τ) • L f'
  exact (L.map_sub (f r - f τ) ((r - τ) • f')).trans
    (congrArg₂ (fun x y : F => x - y) (L.map_sub (f r) (f τ)) (L.map_smul (r - τ) f'))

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

private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric

local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

private local instance positiveH3ComplexNormedSpace : NormedSpace ℂ W₊ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb

private local instance positiveH3RealNormedSpace : NormedSpace ℝ W₊ :=
  NormedSpace.restrictScalars ℝ ℂ W₊

private local instance positiveH3RealModule : Module ℝ W₊ :=
  (positiveH3RealNormedSpace s ρ a b ha hb).toModule

private local instance positiveH3ComplexModule : Module ℂ W₊ :=
  (positiveH3ComplexNormedSpace s ρ a b ha hb).toModule

private local instance positiveH3RealSMul : SMul ℝ W₊ :=
  (positiveH3RealModule s ρ a b ha hb).toSMul

private local instance positiveH3ComplexSMul : SMul ℂ W₊ :=
  (positiveH3ComplexModule s ρ a b ha hb).toSMul

private local instance positiveH3CompatibleSMul : LinearMap.CompatibleSMul L₊ W₊ ℝ ℂ := by
  constructor
  intro f c x
  change f ((c : ℂ) • x) = (c : ℂ) • f x
  exact f.map_smul (c : ℂ) x

private local instance positiveH3ComplexContinuousSMul : ContinuousSMul ℂ W₊ :=
  IsBoundedSMul.continuousSMul

private local instance positiveH3RealContinuousSMul : ContinuousSMul ℝ W₊ := by
  constructor
  change Continuous (fun z : ℝ × W₊ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

local notation "S₊" => Spin4.PositiveSmoothL2 Cₛ s.metric
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric

private local instance positiveEvaluationCompatibleSMul (x : M) :
    LinearMap.CompatibleSMul W₊ (V₊ x) ℝ ℂ := by
  constructor
  intro f c z
  change f ((c : ℂ) • z) = (c : ℂ) • f z
  exact f.map_smul (c : ℂ) z

/-- A literal smooth section gives a backward-heat derivative in the original point fiber. -/
example (x : M) (ψ : S₊) {τ T : ℝ} (hτ : τ ∈ Ioo 0 T) :
    HasDerivAt
      (fun r => positiveNativeH3Evaluation s ρ a b ha hb x
        (positiveDiracBackwardHeatH3 s ρ a b ha hb T (fun _ => e₊ ψ) r))
      (positiveNativeH3Evaluation s ρ a b ha hb x
        (positiveDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2)
          (e₊ (positiveSmoothDiracSquare s ψ)))) τ := by
  let z : Z₊ := HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ
  have hu : HasDerivAt (fun _ : ℝ => j₂ z)
      (e₊ (positiveSmoothDiracSquare s ψ) - positiveNativeH2DiracSquare s ρ a b ha hb z) τ := by
    simpa only [z, positiveNativeH2DiracSquare_smooth, sub_self] using
      (hasDerivAt_const τ (j₂ z))
  have hh := positiveDiracBackwardHeatH3_hasDerivAt s ρ a b ha hb
    (fun _ => z) (e₊ (positiveSmoothDiracSquare s ψ)) hτ hu
  have hcurve : HasDerivAt
      (positiveDiracBackwardHeatH3 s ρ a b ha hb T (fun _ => e₊ ψ))
      (positiveDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2)
        (e₊ (positiveSmoothDiracSquare s ψ))) τ := by
    exact hh
  exact continuousLinearMap_derivative_tvs
    ((positiveNativeH3Evaluation s ρ a b ha hb x).restrictScalars ℝ) _ _ τ hcurve


section Negative
private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric

local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance negativeH3ComplexNormedSpace : NormedSpace ℂ W₋ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb

private local instance negativeH3RealNormedSpace : NormedSpace ℝ W₋ :=
  NormedSpace.restrictScalars ℝ ℂ W₋

private local instance negativeH3RealModule : Module ℝ W₋ :=
  (negativeH3RealNormedSpace s ρ a b ha hb).toModule

private local instance negativeH3ComplexModule : Module ℂ W₋ :=
  (negativeH3ComplexNormedSpace s ρ a b ha hb).toModule

private local instance negativeH3RealSMul : SMul ℝ W₋ :=
  (negativeH3RealModule s ρ a b ha hb).toSMul

private local instance negativeH3ComplexSMul : SMul ℂ W₋ :=
  (negativeH3ComplexModule s ρ a b ha hb).toSMul

private local instance negativeH3CompatibleSMul : LinearMap.CompatibleSMul L₋ W₋ ℝ ℂ := by
  constructor
  intro f c x
  change f ((c : ℂ) • x) = (c : ℂ) • f x
  exact f.map_smul (c : ℂ) x

private local instance negativeH3ComplexContinuousSMul : ContinuousSMul ℂ W₋ :=
  IsBoundedSMul.continuousSMul

private local instance negativeH3RealContinuousSMul : ContinuousSMul ℝ W₋ := by
  constructor
  change Continuous (fun z : ℝ × W₋ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric

private local instance negativeEvaluationCompatibleSMul (x : M) :
    LinearMap.CompatibleSMul W₋ (V₋ x) ℝ ℂ := by
  constructor
  intro f c z
  change f ((c : ℂ) • z) = (c : ℂ) • f z
  exact f.map_smul (c : ℂ) z

/-- A literal smooth section gives a backward-heat derivative in the original point fiber. -/
example (x : M) (ψ : S₋) {τ T : ℝ} (hτ : τ ∈ Ioo 0 T) :
    HasDerivAt
      (fun r => negativeNativeH3Evaluation s ρ a b ha hb x
        (negativeDiracBackwardHeatH3 s ρ a b ha hb T (fun _ => e₋ ψ) r))
      (negativeNativeH3Evaluation s ρ a b ha hb x
        (negativeDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2)
          (e₋ (negativeSmoothDiracSquare s ψ)))) τ := by
  let z : Z₋ := HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ
  have hu : HasDerivAt (fun _ : ℝ => j₂ z)
      (e₋ (negativeSmoothDiracSquare s ψ) - negativeNativeH2DiracSquare s ρ a b ha hb z) τ := by
    simpa only [z, negativeNativeH2DiracSquare_smooth, sub_self] using
      (hasDerivAt_const τ (j₂ z))
  have hh := negativeDiracBackwardHeatH3_hasDerivAt s ρ a b ha hb
    (fun _ => z) (e₋ (negativeSmoothDiracSquare s ψ)) hτ hu
  have hcurve : HasDerivAt
      (negativeDiracBackwardHeatH3 s ρ a b ha hb T (fun _ => e₋ ψ))
      (negativeDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2)
        (e₋ (negativeSmoothDiracSquare s ψ))) τ := by
    exact hh
  exact continuousLinearMap_derivative_tvs
    ((negativeNativeH3Evaluation s ρ a b ha hb x).restrictScalars ℝ) _ _ τ hcurve


end Negative
end Smoothability.SpinSpinCCompatibility
