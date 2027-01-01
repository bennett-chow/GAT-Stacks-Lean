import Continuation.DiracSmoothWeakDomain.All
import Continuation.DiracH2Resolvent.All

/-! The actual L2 energy resolvents satisfy the original smooth weak equations. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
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
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance weakH2Borel : MeasurableSpace M := borel M
private local instance weakH2BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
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
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ
  ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ
  ρ a b ha hb
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "j₊" => HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "j₋" => HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

local notation "t₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "t₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric

example (f : L₊) :
    ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      inner ℂ (e₊ (t₋ ψ)) (positiveDiracEnergyResolvent s ρ a b ha hb f) =
        inner ℂ (e₋ ψ) (i₋ (positiveNativeH2Dirac s ρ a b ha hb
          (positiveDiracEnergyResolventH2 s ρ a b ha hb f))) :=
  (positiveNativeH2_smooth_weak_domain_iff s ρ a b ha hb
    (positiveDiracEnergyResolvent s ρ a b ha hb f)
    (positiveNativeH2Dirac s ρ a b ha hb
      (positiveDiracEnergyResolventH2 s ρ a b ha hb f))).mpr
        ⟨positiveDiracEnergyResolventH2 s ρ a b ha hb f,
          DFunLike.congr_fun (positiveDiracEnergyResolventH2_inclusion s ρ a b ha hb) f, rfl⟩

example (f : L₋) :
    ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      inner ℂ (e₋ (t₊ ψ)) (negativeDiracEnergyResolvent s ρ a b ha hb f) =
        inner ℂ (e₊ ψ) (i₊ (negativeNativeH2Dirac s ρ a b ha hb
          (negativeDiracEnergyResolventH2 s ρ a b ha hb f))) :=
  (negativeNativeH2_smooth_weak_domain_iff s ρ a b ha hb
    (negativeDiracEnergyResolvent s ρ a b ha hb f)
    (negativeNativeH2Dirac s ρ a b ha hb
      (negativeDiracEnergyResolventH2 s ρ a b ha hb f))).mpr
        ⟨negativeDiracEnergyResolventH2 s ρ a b ha hb f,
          DFunLike.congr_fun (negativeDiracEnergyResolventH2_inclusion s ρ a b ha hb) f, rfl⟩

end Smoothability.SpinSpinCCompatibility
