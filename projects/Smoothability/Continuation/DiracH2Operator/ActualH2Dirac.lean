import Continuation.DiracH2Operator.ChiralExtension
import Continuation.DiracH2Upper.ActualDiracH2H1Bound

/-! Receiving choices of the genuine original smooth Dirac extension from literal H2 to H1.
The bounds are proved for the induced Spin geometry. No donor-choice equality is claimed. -/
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
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH2Borel : MeasurableSpace M := borel M
private local instance nativeH2BorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ



/-- The proved actual smooth estimate produces an H2-to-H1 extension and its L2 square. -/
theorem exists_positiveNativeH2Dirac :
    ∃ D₂ : HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb →L[ℂ]
        H1 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb,
      (∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
          smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)) ∧
      (∀ u, inclusion I s.metric ρ a b ha hb (D₂ u) =
        Spin4.H1Dirac4.positiveH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb
          (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u)) := by
  exact (exists_positiveSmoothDirac_H2_H1_bound s ρ a b ha hb).elim fun K hK =>
    (Spin4.H2DiracExtension4.exists_unique_positive_H2Dirac_of_bound_pointwise
      Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb hK.1 hK.2).exists.imp
        (fun _ hD => ⟨hD.1, hD.2.1⟩)

/-- The receiving choice of the original smooth Dirac's H2-to-H1 extension. -/
def positiveNativeH2Dirac : HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb →L[ℂ]
    H1 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb :=
  (exists_positiveNativeH2Dirac s ρ a b ha hb).choose

/-- The receiving completed operator restricts to the original smooth Dirac. -/
@[simp] theorem positiveNativeH2Dirac_smooth (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH2Dirac s ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ) :=
  (exists_positiveNativeH2Dirac s ρ a b ha hb).choose_spec.1 ψ

/-- The H1-to-L2 square agrees with the unchanged original named H1 Dirac. -/
theorem positiveNativeH2Dirac_inclusion
    (u : HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb) :
    inclusion I s.metric ρ a b ha hb (positiveNativeH2Dirac s ρ a b ha hb u) =
      Spin4.H1Dirac4.positiveH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u) :=
  (exists_positiveNativeH2Dirac s ρ a b ha hb).choose_spec.2 u

/-- Density identifies every continuous extension of the original smooth Dirac. -/
theorem positiveNativeH2Dirac_unique
    (D₂ : HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb →L[ℂ]
      H1 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb)
    (hD : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      D₂ (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)) :
    D₂ = positiveNativeH2Dirac s ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (HermitianSectionH2.denseRange_smoothEmbeddingH2
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (isClosed_eq D₂.continuous (positiveNativeH2Dirac s ρ a b ha hb).continuous)
  intro ψ
  exact (hD ψ).trans (positiveNativeH2Dirac_smooth s ρ a b ha hb ψ).symm

/-- Equality of the actual continuous linear maps around the H2/H1/L2 square. -/
theorem positiveNativeH2Dirac_commuting_square :
    (inclusion I s.metric ρ a b ha hb).comp (positiveNativeH2Dirac s ρ a b ha hb) =
      (Spin4.H1Dirac4.positiveH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb).comp
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb) := by
  ext u
  exact positiveNativeH2Dirac_inclusion s ρ a b ha hb u

/-- The proved actual smooth estimate produces an H2-to-H1 extension and its L2 square. -/
theorem exists_negativeNativeH2Dirac :
    ∃ D₂ : HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb →L[ℂ]
        H1 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb,
      (∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
          smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)) ∧
      (∀ u, inclusion I s.metric ρ a b ha hb (D₂ u) =
        Spin4.H1Dirac4.negativeH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb
          (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u)) := by
  exact (exists_negativeSmoothDirac_H2_H1_bound s ρ a b ha hb).elim fun K hK =>
    (Spin4.H2DiracExtension4.exists_unique_negative_H2Dirac_of_bound_pointwise
      Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb hK.1 hK.2).exists.imp
        (fun _ hD => ⟨hD.1, hD.2.1⟩)

/-- The receiving choice of the original smooth Dirac's H2-to-H1 extension. -/
def negativeNativeH2Dirac : HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb →L[ℂ]
    H1 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb :=
  (exists_negativeNativeH2Dirac s ρ a b ha hb).choose

/-- The receiving completed operator restricts to the original smooth Dirac. -/
@[simp] theorem negativeNativeH2Dirac_smooth (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH2Dirac s ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ) :=
  (exists_negativeNativeH2Dirac s ρ a b ha hb).choose_spec.1 ψ

/-- The H1-to-L2 square agrees with the unchanged original named H1 Dirac. -/
theorem negativeNativeH2Dirac_inclusion
    (u : HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb) :
    inclusion I s.metric ρ a b ha hb (negativeNativeH2Dirac s ρ a b ha hb u) =
      Spin4.H1Dirac4.negativeH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u) :=
  (exists_negativeNativeH2Dirac s ρ a b ha hb).choose_spec.2 u

/-- Density identifies every continuous extension of the original smooth Dirac. -/
theorem negativeNativeH2Dirac_unique
    (D₂ : HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb →L[ℂ]
      H1 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb)
    (hD : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      D₂ (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)) :
    D₂ = negativeNativeH2Dirac s ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (HermitianSectionH2.denseRange_smoothEmbeddingH2
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (isClosed_eq D₂.continuous (negativeNativeH2Dirac s ρ a b ha hb).continuous)
  intro ψ
  exact (hD ψ).trans (negativeNativeH2Dirac_smooth s ρ a b ha hb ψ).symm

/-- Equality of the actual continuous linear maps around the H2/H1/L2 square. -/
theorem negativeNativeH2Dirac_commuting_square :
    (inclusion I s.metric ρ a b ha hb).comp (negativeNativeH2Dirac s ρ a b ha hb) =
      (Spin4.H1Dirac4.negativeH1Dirac Cₛ Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb).comp
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb) := by
  ext u
  exact negativeNativeH2Dirac_inclusion s ρ a b ha hb u

end Smoothability.SpinSpinCCompatibility
