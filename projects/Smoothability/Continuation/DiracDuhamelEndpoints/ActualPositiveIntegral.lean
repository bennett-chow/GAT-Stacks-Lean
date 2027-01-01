import Continuation.DiracDuhamelEndpoints.ActualPositiveUpper
import Continuation.DiracDuhamelEndpoints.BoundedDerivative
import Continuation.DiracResidualHeat.ActualPositiveForcing

/-! Original H3 Duhamel endpoint control and integration from genuine graph forcing. -/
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

private local instance positiveH3Complete :
    @CompleteSpace W₊
      (positiveH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace := by
  let : CompleteSpace Spin4.positiveSpinors := FiniteDimensional.complete ℂ Spin4.positiveSpinors
  exact HermitianSectionH3.h3Complete (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb

private local instance positiveH3ENormedAddMonoid : ENormedAddMonoid W₊ :=
  @NormedAddGroup.toENormedAddMonoid W₊
    (positiveH3NormedAddCommGroup s ρ a b ha hb).toNormedAddGroup

private theorem positiveforcing_continuous (T : ℝ) (Φ : ℝ → s.SmoothSpinorL2)
    (hΦ : ContinuousOn Φ (Ioo 0 T)) :
    ContinuousOn (fun t => positiveDiracEnergyResolventSqH3 s ρ a b ha hb
      (positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
        (positiveNativeSmoothL2ToChiralL2 s (Φ t)))) (Ioo 0 T) := by
  have hc : Continuous (fun t : ℝ => (T - t).toNNReal) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  simpa only [Function.comp_def] using!
    (continuous_positiveDiracEnergyResolventSqH3_heat s ρ a b ha hb).comp_continuousOn
      (hc.continuousOn.prodMk hΦ)

private theorem positiveforcing_derivative
    (ψ : ℝ → s.SmoothSpinorL2) (ψ' r Φ : s.SmoothSpinorL2)
    {t T : ℝ} (ht : t ∈ Ioo 0 T) (hd : HasDerivAt ψ ψ' t)
    (hr : ∀ y, s.toSpinorSection r y = s.toSpinorSection ψ' y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (ψ t)) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection (ψ t) y)))
    (hg : ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection Φ y = s.toSpinorSection r y -
        (2 : ℝ) • L (s.toSpinorSection r) y + L (L (s.toSpinorSection r)) y) :
    HasDerivAt (positiveDiracBackwardHeatH3 s ρ a b ha hb T
      (fun u => positiveNativeSmoothL2ToChiralL2 s (ψ u)))
      (positiveDiracEnergyResolventSqH3 s ρ a b ha hb
        (positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
          (positiveNativeSmoothL2ToChiralL2 s Φ))) t := by
  have hf := positiveDiracBackwardHeatH3_hasDerivAt_of_fullSpinor s ρ a b ha hb
    ψ ψ' r ht hd hr
  have he := positiveDiracHeatH3_graph_forcing s ρ a b ha hb
    (T - t) (sub_pos.mpr ht.2) r Φ hg
  exact (congrArg (fun v : W₊ => HasDerivAt
    (positiveDiracBackwardHeatH3 s ρ a b ha hb T
      (fun u => positiveNativeSmoothL2ToChiralL2 s (ψ u))) v t) he).mp hf

private theorem positivederivative_repack (U : ℝ → W₊) (D : W₊) (t : ℝ)
    (hd : HasDerivAt U D t) :
    @HasDerivAt ℝ _ W₊
      (positiveH3NormedAddCommGroup s ρ a b ha hb).toAddCommGroup
      (positiveH3RealNormedSpace s ρ a b ha hb).toModule
      (positiveH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace.toTopologicalSpace
      (positiveH3RealContinuousSMul s ρ a b ha hb) U D t := by
  exact hd

private theorem positiveendpoint_only (U D : ℝ → W₊) {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt U (D t) t)
    (hn : ∀ t ∈ Ioo 0 T, ‖D t‖ ≤ C) :
    ∃ v0 vT : W₊, Tendsto U (𝓝[>] 0) (𝓝 v0) ∧ Tendsto U (𝓝[<] T) (𝓝 vT) := by
  exact @IndexTheory.SpinCIndex.exists_endpoint_limits_of_bounded_derivative W₊
    (positiveH3NormedAddCommGroup s ρ a b ha hb)
    (positiveH3RealNormedSpace s ρ a b ha hb)
    (positiveH3RealContinuousSMul s ρ a b ha hb)
    (positiveH3Complete s ρ a b ha hb) U D 0 T C hT hC
    (fun t ht => positivederivative_repack s ρ a b ha hb U (D t) t (hd t ht)) hn

private theorem positiveintegrable (D : ℝ → W₊) {T C : ℝ} (hT : 0 < T)
    (hc : ContinuousOn D (Ioo 0 T)) (hn : ∀ t ∈ Ioo 0 T, ‖D t‖ ≤ C) :
    IntervalIntegrable D volume 0 T := by
  let : SecondCountableTopologyEither ℝ W₊ := secondCountableTopologyEither_of_left ℝ W₊
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  exact (integrableOn_const (C := C) (s := Ioo 0 T) measure_Ioo_lt_top.ne).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hn t ht)

private theorem positiveintegral_norm (D : ℝ → W₊) {T C : ℝ} (hT : 0 < T)
    (hn : ∀ t ∈ Ioo 0 T, ‖D t‖ ≤ C) : ‖∫ t in (0 : ℝ)..T, D t‖ ≤ C * T := by
  have hbnd : ∀ᵐ t : ℝ, t ∈ uIoc 0 T → ‖D t‖ ≤ C := by
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := T)] with t ht
    intro hmem
    exact hn t (ht.mpr (by simpa only [uIoc_of_le hT.le] using hmem))
  simpa only [sub_zero, abs_of_pos hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hbnd

private theorem positiveintegral_eq (U D : ℝ → W₊) {T : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt U (D t) t) (hi : IntervalIntegrable D volume 0 T)
    {v0 vT : W₊} (h0 : Tendsto U (𝓝[>] 0) (𝓝 v0))
    (hTlim : Tendsto U (𝓝[<] T) (𝓝 vT)) :
    (∫ t in (0 : ℝ)..T, D t) = vT - v0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
    (fun t ht => positivederivative_repack s ρ a b ha hb U (D t) t (hd t ht)) hi h0 hTlim

private theorem positiveendpoint_integral (U D : ℝ → W₊) {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt U (D t) t)
    (hc : ContinuousOn D (Ioo 0 T)) (hn : ∀ t ∈ Ioo 0 T, ‖D t‖ ≤ C) :
    ∃ v0 vT : W₊, Tendsto U (𝓝[>] 0) (𝓝 v0) ∧ Tendsto U (𝓝[<] T) (𝓝 vT) ∧
      IntervalIntegrable D volume 0 T ∧
      (∫ t in (0 : ℝ)..T, D t) = vT - v0 ∧ ‖vT - v0‖ ≤ C * T := by
  have endpoints := positiveendpoint_only s ρ a b ha hb U D hT hC hd hn
  obtain ⟨v0, vT, h0, hTlim⟩ := endpoints
  have hi := positiveintegrable s ρ a b ha hb D hT hc hn
  have he : (∫ t in (0 : ℝ)..T, D t) = vT - v0 :=
    positiveintegral_eq s ρ a b ha hb U D hT hd hi (v0 := v0) (vT := vT) h0 hTlim
  refine ⟨v0, vT, h0, hTlim, hi, he, ?_⟩
  exact (congrArg (fun w : W₊ => ‖w‖) he).symm.le.trans
    (positiveintegral_norm s ρ a b ha hb D hT hn)



/-- Uniform original graph forcing yields the actual lower H3 endpoint, the genuine
smooth upper endpoint, and the original Duhamel integral with a geometry-only norm bound. -/
theorem exists_positiveDiracBackwardHeatH3_endpoint_integral_bound :
    ∃ K ≥ 0, ∀ (T : ℝ), 0 < T → ∀ (A : ℝ), 0 ≤ A →
      ∀ (ψ ψ' r Φ : ℝ → s.SmoothSpinorL2),
      (∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t) → ContinuousAt ψ T →
      (∀ t ∈ Ioo 0 T, ∀ y, s.toSpinorSection (r t) y = s.toSpinorSection (ψ' t) y -
        (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (ψ t)) y -
          s.spinCurvatureEndomorphism y (s.toSpinorSection (ψ t) y))) →
      (∀ t ∈ Ioo 0 T, ∀ y,
        let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
          s.spinCurvatureEndomorphism z (σ z)
        s.toSpinorSection (Φ t) y = s.toSpinorSection (r t) y -
          (2 : ℝ) • L (s.toSpinorSection (r t)) y + L (L (s.toSpinorSection (r t))) y) →
      ContinuousOn Φ (Ioo 0 T) →
      (∀ t ∈ Ioo 0 T, ‖s.spinorL2Embedding (Φ t)‖ ≤ A) →
      let U : ℝ → W₊ := positiveDiracBackwardHeatH3 s ρ a b ha hb T
        (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t))
      let D : ℝ → W₊ := fun t => positiveDiracEnergyResolventSqH3 s ρ a b ha hb
        (positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
          (positiveNativeSmoothL2ToChiralL2 s (Φ t)))
      let vT : W₊ := HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb
        (positiveNativeSmoothL2Projection s (ψ T))
      ∃ v0 : W₊, Tendsto U (𝓝[>] 0) (𝓝 v0) ∧ Tendsto U (𝓝[<] T) (𝓝 vT) ∧
        IntervalIntegrable D volume 0 T ∧
        (∫ t in (0 : ℝ)..T, D t) = vT - v0 ∧ ‖vT - v0‖ ≤ K * A * T := by
  have bound := exists_positiveDiracEnergyResolventSqH3_heat_bound s ρ a b ha hb
  obtain ⟨K, hK, hKn⟩ := bound
  refine ⟨K, hK, ?_⟩
  intro T hT A hA ψ ψ' r Φ hd hψT hr hg hΦ hAΦ
  let U : ℝ → W₊ := positiveDiracBackwardHeatH3 s ρ a b ha hb T
    (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t))
  let D : ℝ → W₊ := fun t => positiveDiracEnergyResolventSqH3 s ρ a b ha hb
    (positiveDiracHeat s ρ a b ha hb (T - t).toNNReal
      (positiveNativeSmoothL2ToChiralL2 s (Φ t)))
  have hD : ContinuousOn D (Ioo 0 T) :=
    positiveforcing_continuous s ρ a b ha hb T Φ hΦ
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt U (D t) t :=
    positiveforcing_derivative s ρ a b ha hb ψ (ψ' t) (r t) (Φ t)
      ht (hd t ht) (hr t ht) (hg t ht)
  have hn (t : ℝ) (ht : t ∈ Ioo 0 T) : ‖D t‖ ≤ K * A :=
    (hKn (T - t).toNNReal (Φ t)).trans (mul_le_mul_of_nonneg_left (hAΦ t ht) hK)
  have result := positiveendpoint_integral s ρ a b ha hb U D
    hT (mul_nonneg hK hA) hderiv hD hn
  obtain ⟨v0, vT, hv0, hvT, hint, heq, hnorm⟩ := result
  have hend := positiveDiracBackwardHeatH3_upper_limit s ρ a b ha hb ψ hT hψT vT hvT
  refine ⟨v0, hv0, ?_, hint, ?_, ?_⟩
  · exact (congrArg (fun w : W₊ => Tendsto U (𝓝[<] T) (𝓝 w)) hend).mp hvT
  · exact heq.trans (congrArg (fun w : W₊ => w - v0) hend)
  · exact (congrArg (fun w : W₊ => ‖w - v0‖) hend).symm.le.trans hnorm

end Smoothability.SpinSpinCCompatibility
