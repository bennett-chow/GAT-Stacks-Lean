import Continuation.DiracSmoothWeakDomain.ActualSmoothTests
import Continuation.DiracLocalGraph.ActualH2WeakDomain

/-! Genuine H2 regularity from smooth-only weak tests with original H1 forcing. -/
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

/-- The original H2 domain is already characterized by original smooth weak tests
when the forcing lies in the original opposite H1. -/
theorem positiveNativeH2_smooth_weak_domain_iff (x : L₊) (f : H₋) :
    (∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      inner ℂ (e₊ (t₋ ψ)) x = inner ℂ (e₋ ψ) (i₋ f)) ↔
      ∃ z : Z₊, j₊ z = x ∧ positiveNativeH2Dirac s ρ a b ha hb z = f :=
  (positiveNative_smooth_weak_iff_H1 s ρ a b ha hb x (i₋ f)).trans
    (positiveNativeH2_weak_domain_iff s ρ a b ha hb x f)

/-- Faithfulness makes the original H2 representative of a smooth-test weak solution unique. -/
theorem existsUnique_positiveNativeH2_of_smooth_weak_Dirac (x : L₊) (f : H₋)
    (hweak : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      inner ℂ (e₊ (t₋ ψ)) x = inner ℂ (e₋ ψ) (i₋ f)) :
    ∃! z : Z₊, j₊ z = x ∧ positiveNativeH2Dirac s ρ a b ha hb z = f :=
  existsUnique_positiveNativeH2_of_weak_Dirac s ρ a b ha hb x f
    ((positiveNative_smooth_weak_iff_H1 s ρ a b ha hb x (i₋ f)).mp hweak)

/-- The original H2 domain is already characterized by original smooth weak tests
when the forcing lies in the original opposite H1. -/
theorem negativeNativeH2_smooth_weak_domain_iff (x : L₋) (f : H₊) :
    (∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      inner ℂ (e₋ (t₊ ψ)) x = inner ℂ (e₊ ψ) (i₊ f)) ↔
      ∃ z : Z₋, j₋ z = x ∧ negativeNativeH2Dirac s ρ a b ha hb z = f :=
  (negativeNative_smooth_weak_iff_H1 s ρ a b ha hb x (i₊ f)).trans
    (negativeNativeH2_weak_domain_iff s ρ a b ha hb x f)

/-- Faithfulness makes the original H2 representative of a smooth-test weak solution unique. -/
theorem existsUnique_negativeNativeH2_of_smooth_weak_Dirac (x : L₋) (f : H₊)
    (hweak : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      inner ℂ (e₋ (t₊ ψ)) x = inner ℂ (e₊ ψ) (i₊ f)) :
    ∃! z : Z₋, j₋ z = x ∧ negativeNativeH2Dirac s ρ a b ha hb z = f :=
  existsUnique_negativeNativeH2_of_weak_Dirac s ρ a b ha hb x f
    ((negativeNative_smooth_weak_iff_H1 s ρ a b ha hb x (i₊ f)).mp hweak)

end Smoothability.SpinSpinCCompatibility
