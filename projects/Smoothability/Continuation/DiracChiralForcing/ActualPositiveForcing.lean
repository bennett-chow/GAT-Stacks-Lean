import Continuation.DiracChiralForcing.SmoothResidual
import Continuation.DiracResidualContinuity.ChiralContinuity
import Continuation.DiracHeatDuhamel.ActualPositiveLifted

/-! The literal full-spinor residual gives the original positive H2 forcing and H3 derivative. -/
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

private theorem positiveL2_residual (ψ ψ' r : s.SmoothSpinorL2)
    (hr : ∀ x, s.toSpinorSection r x = s.toSpinorSection ψ' x -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection ψ) x -
        s.spinCurvatureEndomorphism x (s.toSpinorSection ψ x))) :
    positiveNativeSmoothL2ToChiralL2 s r -
      e₊ (positiveSmoothDiracSquare s (positiveNativeSmoothL2Projection s ψ)) =
        positiveNativeSmoothL2ToChiralL2 s ψ' := by
  have he := congrArg (fun v : S₊ => e₊ v)
    (positiveNativeSmoothL2Projection_residual s ψ ψ' r hr)
  have h : positiveNativeSmoothL2ToChiralL2 s r =
      positiveNativeSmoothL2ToChiralL2 s ψ' +
        e₊ (positiveSmoothDiracSquare s (positiveNativeSmoothL2Projection s ψ)) :=
    he.trans (map_add e₊ _ _)
  exact sub_eq_of_eq_add h

/-- The actual smooth H2 lift satisfies the original chiral forcing equation,
with the literal residual and the original H2 Dirac square. -/
theorem positiveNativeH2_forcing_of_fullSpinor
    (ψ : ℝ → s.SmoothSpinorL2) (ψ' r : s.SmoothSpinorL2) (τ : ℝ)
    (hψ : HasDerivAt ψ ψ' τ)
    (hr : ∀ x, s.toSpinorSection r x = s.toSpinorSection ψ' x -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (ψ τ)) x -
        s.spinCurvatureEndomorphism x (s.toSpinorSection (ψ τ) x))) :
    let u := fun t => HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb
      (positiveNativeSmoothL2Projection s (ψ t))
    HasDerivAt (fun t => j₂ (u t))
      (positiveNativeSmoothL2ToChiralL2 s r -
        positiveNativeH2DiracSquare s ρ a b ha hb (u τ)) τ := by
  dsimp only
  have hd := ((positiveNativeSmoothL2ToChiralL2 s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    τ hψ
  have he := (congrArg (fun v : L₊ => positiveNativeSmoothL2ToChiralL2 s r - v)
    (positiveNativeH2DiracSquare_smooth s ρ a b ha hb
      (positiveNativeSmoothL2Projection s (ψ τ)))).trans
    (positiveL2_residual s (ψ τ) ψ' r hr)
  change HasDerivAt (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t)) _ τ
  exact (congrArg (fun v : L₊ =>
    HasDerivAt (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t)) v τ) he).mpr hd

/-- The original H3 backward-heat curve differentiates to the actual heat lift of
 the literal residual, starting from the full-spinor time derivative. -/
theorem positiveDiracBackwardHeatH3_hasDerivAt_of_fullSpinor
    (ψ : ℝ → s.SmoothSpinorL2) (ψ' r : s.SmoothSpinorL2)
    {τ T : ℝ} (hτ : τ ∈ Ioo 0 T) (hψ : HasDerivAt ψ ψ' τ)
    (hr : ∀ x, s.toSpinorSection r x = s.toSpinorSection ψ' x -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (ψ τ)) x -
        s.spinCurvatureEndomorphism x (s.toSpinorSection (ψ τ) x))) :
    HasDerivAt (positiveDiracBackwardHeatH3 s ρ a b ha hb T
      (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t)))
      (positiveDiracHeatH3 s ρ a b ha hb (T - τ) (sub_pos.mpr hτ.2)
        (positiveNativeSmoothL2ToChiralL2 s r)) τ := by
  exact positiveDiracBackwardHeatH3_hasDerivAt s ρ a b ha hb
    (fun t => HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb
      (positiveNativeSmoothL2Projection s (ψ t)))
    (positiveNativeSmoothL2ToChiralL2 s r) hτ
    (positiveNativeH2_forcing_of_fullSpinor s ρ a b ha hb ψ ψ' r τ hψ hr)

end Smoothability.SpinSpinCCompatibility
