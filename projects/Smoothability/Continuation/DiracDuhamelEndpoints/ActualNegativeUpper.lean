import Continuation.DiracChiralForcing.ActualNegativeForcing
import Continuation.DiracResidualHeat.ActualNegativeForcing

/-! Identify the upper endpoint of original backward heat with its actual smooth H3 input. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology NNReal IndexTheory.Index.ComplexSmoothSections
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

local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric

private theorem negativeL2_backward_tendsto
    (ψ : ℝ → s.SmoothSpinorL2) (T : ℝ) (hψ : ContinuousAt ψ T) :
    Tendsto (fun t => negativeDiracHeat s ρ a b ha hb (T - t).toNNReal
      (negativeNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[<] T)
      (𝓝 (negativeNativeSmoothL2ToChiralL2 s (ψ T))) := by
  have ht : Tendsto (fun t : ℝ => (T - t).toNNReal) (𝓝[<] T) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (T - t).toNNReal) :=
      continuous_real_toNNReal.comp ((continuous_const (y := T)).sub continuous_id)
    have h := hc.continuousAt (x := T)
    simpa only [Function.comp_def, sub_self, Real.toNNReal_zero] using
      h.continuousWithinAt.tendsto (s := Iio T)
  have hp : Tendsto (fun t => negativeNativeSmoothL2ToChiralL2 s (ψ t))
      (𝓝[<] T) (𝓝 (negativeNativeSmoothL2ToChiralL2 s (ψ T))) :=
    ((negativeNativeSmoothL2ToChiralL2 s).continuous.continuousAt.comp
      hψ).continuousWithinAt.tendsto
  have hh := ((negativeDiracHeat_continuous_uncurry s ρ a b ha hb).tendsto
    (0, negativeNativeSmoothL2ToChiralL2 s (ψ T))).comp (ht.prodMk_nhds hp)
  have hh' : Tendsto (fun t => negativeDiracHeat s ρ a b ha hb (T - t).toNNReal
      (negativeNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[<] T)
      (𝓝 (negativeNativeSmoothL2ToChiralL2 s (ψ T))) := by
    simpa only [Function.comp_def, negativeDiracHeat_zero, ContinuousLinearMap.id_apply] using hh
  exact hh'

private theorem negativebackward_inclusion (ψ : ℝ → s.SmoothSpinorL2)
    (T t : ℝ) (ht : t ∈ Ioo 0 T) :
    j₃ (negativeDiracBackwardHeatH3 s ρ a b ha hb T
      (fun u => negativeNativeSmoothL2ToChiralL2 s (ψ u)) t) =
      negativeDiracHeat s ρ a b ha hb (T - t).toNNReal
        (negativeNativeSmoothL2ToChiralL2 s (ψ t)) := by
  have he := congrArg (fun v : W₋ => j₃ v)
    (negativeDiracBackwardHeatH3_eq s ρ a b ha hb T
      (fun u => negativeNativeSmoothL2ToChiralL2 s (ψ u)) t ht)
  exact he.trans (DFunLike.congr_fun (negativeDiracHeatH3_inclusion s ρ a b ha hb
    (T - t) (sub_pos.mpr ht.2)) _)

/-- Any existing original H3 upper limit of backward heat is the genuine smooth H3
embedding of the prescribed input at the upper time. Only original L2 continuity is needed. -/
theorem negativeDiracBackwardHeatH3_upper_limit
    (ψ : ℝ → s.SmoothSpinorL2) {T : ℝ} (hT : 0 < T)
    (hψ : ContinuousAt ψ T) (w : W₋)
    (hw : Tendsto (negativeDiracBackwardHeatH3 s ρ a b ha hb T
      (fun t => negativeNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[<] T) (𝓝 w)) :
    w = HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb
      (negativeNativeSmoothL2Projection s (ψ T)) := by
  have hi := (j₃).continuous.continuousAt.tendsto.comp hw
  have he : (fun t => j₃ (negativeDiracBackwardHeatH3 s ρ a b ha hb T
      (fun u => negativeNativeSmoothL2ToChiralL2 s (ψ u)) t)) =ᶠ[𝓝[<] T]
      (fun t => negativeDiracHeat s ρ a b ha hb (T - t).toNNReal
        (negativeNativeSmoothL2ToChiralL2 s (ψ t))) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact negativebackward_inclusion s ρ a b ha hb ψ T t ht
  apply negativeDonorH3Inclusion_injective s ρ a b ha hb (a₁ := w)
    (a₂ := HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (negativeNativeSmoothL2Projection s (ψ T)))
  exact tendsto_nhds_unique (hi.congr' he) (negativeL2_backward_tendsto s ρ a b ha hb ψ T hψ)

end Smoothability.SpinSpinCCompatibility
