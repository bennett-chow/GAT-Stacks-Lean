import Continuation.DiracChiralForcing.ActualPositiveForcing
import Continuation.DiracResidualHeat.ActualPositiveForcing

/-! Identify the upper endpoint of original backward heat with its actual smooth H3 input. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology NNReal IndexTheory.Index.ComplexSmoothSections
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

local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "S₊" => Spin4.PositiveSmoothL2 Cₛ s.metric

private theorem positiveL2_backward_tendsto
    (ψ : ℝ → s.SmoothSpinorL2) (T : ℝ) (hψ : ContinuousAt ψ T) :
    Tendsto (fun t => positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
      (positiveNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[<] T)
      (𝓝 (positiveNativeSmoothL2ToChiralL2 s (ψ T))) := by
  have ht : Tendsto (fun t : ℝ => (T - t).toNNReal) (𝓝[<] T) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (T - t).toNNReal) :=
      continuous_real_toNNReal.comp ((continuous_const (y := T)).sub continuous_id)
    have h := hc.continuousAt (x := T)
    simpa only [Function.comp_def, sub_self, Real.toNNReal_zero] using
      h.continuousWithinAt.tendsto (s := Iio T)
  have hp : Tendsto (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t))
      (𝓝[<] T) (𝓝 (positiveNativeSmoothL2ToChiralL2 s (ψ T))) :=
    ((positiveNativeSmoothL2ToChiralL2 s).continuous.continuousAt.comp
      hψ).continuousWithinAt.tendsto
  have hh := ((positiveDiracHeat_continuous_uncurry s ρ a b ha hb).tendsto
    (0, positiveNativeSmoothL2ToChiralL2 s (ψ T))).comp (ht.prodMk_nhds hp)
  have hh' : Tendsto (fun t => positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
      (positiveNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[<] T)
      (𝓝 (positiveNativeSmoothL2ToChiralL2 s (ψ T))) := by
    simpa only [Function.comp_def, positiveDiracHeat_zero, ContinuousLinearMap.id_apply] using hh
  exact hh'

private theorem positivebackward_inclusion (ψ : ℝ → s.SmoothSpinorL2)
    (T t : ℝ) (ht : t ∈ Ioo 0 T) :
    j₃ (positiveDiracBackwardHeatH3 s ρ a b ha hb T
      (fun u => positiveNativeSmoothL2ToChiralL2 s (ψ u)) t) =
      positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
        (positiveNativeSmoothL2ToChiralL2 s (ψ t)) := by
  have he := congrArg (fun v : W₊ => j₃ v)
    (positiveDiracBackwardHeatH3_eq s ρ a b ha hb T
      (fun u => positiveNativeSmoothL2ToChiralL2 s (ψ u)) t ht)
  exact he.trans (DFunLike.congr_fun (positiveDiracHeatH3_inclusion s ρ a b ha hb
    (T - t) (sub_pos.mpr ht.2)) _)

/-- Any existing original H3 upper limit of backward heat is the genuine smooth H3
embedding of the prescribed input at the upper time. Only original L2 continuity is needed. -/
theorem positiveDiracBackwardHeatH3_upper_limit
    (ψ : ℝ → s.SmoothSpinorL2) {T : ℝ} (hT : 0 < T)
    (hψ : ContinuousAt ψ T) (w : W₊)
    (hw : Tendsto (positiveDiracBackwardHeatH3 s ρ a b ha hb T
      (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[<] T) (𝓝 w)) :
    w = HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb
      (positiveNativeSmoothL2Projection s (ψ T)) := by
  have hi := (j₃).continuous.continuousAt.tendsto.comp hw
  have he : (fun t => j₃ (positiveDiracBackwardHeatH3 s ρ a b ha hb T
      (fun u => positiveNativeSmoothL2ToChiralL2 s (ψ u)) t)) =ᶠ[𝓝[<] T]
      (fun t => positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
        (positiveNativeSmoothL2ToChiralL2 s (ψ t))) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact positivebackward_inclusion s ρ a b ha hb ψ T t ht
  apply positiveDonorH3Inclusion_injective s ρ a b ha hb (a₁ := w)
    (a₂ := HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (positiveNativeSmoothL2Projection s (ψ T)))
  exact tendsto_nhds_unique (hi.congr' he) (positiveL2_backward_tendsto s ρ a b ha hb ψ T hψ)

end Smoothability.SpinSpinCCompatibility
