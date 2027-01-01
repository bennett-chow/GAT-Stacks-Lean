import Continuation.DiracH3Operator.HermitianExtension
import Continuation.DiracH2Operator.ActualH2Dirac
import Continuation.DiracH3Upper.ActualDiracH3H2Bound

/-! Completed actual native chiral H3-to-H2 Dirac operators. The extension uses
only the proved original smooth H3-to-H2 bounds and original H3 smooth density. -/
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
private local instance nativeH3Borel : MeasurableSpace M := borel M
private local instance nativeH3BorelSpace : BorelSpace M := ⟨rfl⟩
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

local notation "H2₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H2₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "H3₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H3₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance positiveH2Complete : CompleteSpace H2₊ :=
  HermitianSectionH2.h2Complete (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
private local instance negativeH2Complete : CompleteSpace H2₋ :=
  HermitianSectionH2.h2Complete (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
private local instance positiveH2BoundedSMul : IsBoundedSMul ℂ H2₊ := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance
private local instance negativeH2BoundedSMul : IsBoundedSMul ℂ H2₋ := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance

private def positiveH3SmoothOutput : Spin4.PositiveSmoothL2 Cₛ s.metric →ₗ[ℂ] H2₋ :=
  (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb).comp D₊

/-- The actual native positive smooth Dirac extends to original H3-to-H2,
with its literal native H2 square and a uniform original-norm bound. -/
theorem exists_positiveNativeH3Dirac :
    ∃ D₃ : H3₊ →L[ℂ] H2₋,
      (∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
        D₃ (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb ψ) =
        HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb (D₊ ψ)) ∧
      (∀ u, HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb (D₃ u) =
        positiveNativeH2Dirac s ρ a b ha hb
          (HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊)
            I s.metric ρ a b ha hb u)) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖D₃ u‖ ≤ K * ‖u‖) := by
  refine (exists_positiveSmoothDirac_H3_H2_bound s ρ a b ha hb).elim ?_
  intro K hK
  have hcomm (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
      HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb (positiveH3SmoothOutput s ρ a b ha hb ψ) =
      ((positiveNativeH2Dirac s ρ a b ha hb).comp
        (HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb))
        (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb ψ) :=
    (positiveNativeH2Dirac_smooth s ρ a b ha hb ψ).symm
  have hex := HermitianSectionH3.exists_unique_operator_extension_with_square
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
    (positiveH3SmoothOutput s ρ a b ha hb)
    (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    ((positiveNativeH2Dirac s ρ a b ha hb).comp
      (HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb))
    hcomm hK.2
  exact hex.exists.imp (fun _ hD => ⟨hD.1, hD.2.1, K, hK.1, hD.2.2⟩)

/-- The actual native positive Dirac on the unchanged original H3 and H2 spaces. -/
def positiveNativeH3Dirac : H3₊ →L[ℂ] H2₋ :=
  (exists_positiveNativeH3Dirac s ρ a b ha hb).choose

/-- Restriction to original smooth sections is the actual smooth native Dirac. -/
@[simp] theorem positiveNativeH3Dirac_smooth (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH3Dirac s ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb (D₊ ψ) :=
  (exists_positiveNativeH3Dirac s ρ a b ha hb).choose_spec.1 ψ

/-- The literal H2-to-H1 projection recovers the actual native H2 Dirac square. -/
theorem positiveNativeH3Dirac_toH1 (u : H3₊) :
    HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (positiveNativeH3Dirac s ρ a b ha hb u) =
    positiveNativeH2Dirac s ρ a b ha hb
      (HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb u) :=
  (exists_positiveNativeH3Dirac s ρ a b ha hb).choose_spec.2.1 u

/-- A single nonnegative constant bounds the completed map in the original norms. -/
theorem positiveNativeH3Dirac_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : H3₊, ‖positiveNativeH3Dirac s ρ a b ha hb u‖ ≤ K * ‖u‖ :=
  by
    refine (exists_positiveSmoothDirac_H3_H2_bound s ρ a b ha hb).elim ?_
    intro K hK
    refine ⟨K, hK.1, ?_⟩
    exact HermitianSectionH3.operator_bound_of_smooth_output
      (F := Spin4.positiveSpinors) (V := V₊) (Y := H2₋) I s.metric ρ a b ha hb
      (positiveNativeH3Dirac s ρ a b ha hb) (positiveH3SmoothOutput s ρ a b ha hb)
      (positiveNativeH3Dirac_smooth s ρ a b ha hb) hK.2

/-- Density gives uniqueness among all continuous linear extensions of the
actual smooth operator, without any additional regularity assumption. -/
theorem positiveNativeH3Dirac_unique (D₃ : H3₊ →L[ℂ] H2₋)
    (hD : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      D₃ (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb (D₊ ψ)) :
    D₃ = positiveNativeH3Dirac s ρ a b ha hb := by
  exact HermitianSectionH3.operator_eq_of_smooth_output
    (F := Spin4.positiveSpinors) (V := V₊) (Y := H2₋)
    I s.metric ρ a b ha hb D₃ (positiveNativeH3Dirac s ρ a b ha hb)
    (positiveH3SmoothOutput s ρ a b ha hb) hD
    (positiveNativeH3Dirac_smooth s ρ a b ha hb)

/-- Equality of actual continuous linear maps around the original H3/H2/H1 square. -/
theorem positiveNativeH3Dirac_commuting_square :
    (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb).comp (positiveNativeH3Dirac s ρ a b ha hb) =
    (positiveNativeH2Dirac s ρ a b ha hb).comp
      (HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb) := by
  apply ContinuousLinearMap.ext
  intro u
  exact positiveNativeH3Dirac_toH1 s ρ a b ha hb u

private def negativeH3SmoothOutput : Spin4.NegativeSmoothL2 Cₛ s.metric →ₗ[ℂ] H2₊ :=
  (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb).comp D₋

/-- The actual native negative smooth Dirac extends to original H3-to-H2,
with its literal native H2 square and a uniform original-norm bound. -/
theorem exists_negativeNativeH3Dirac :
    ∃ D₃ : H3₋ →L[ℂ] H2₊,
      (∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
        D₃ (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb ψ) =
        HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb (D₋ ψ)) ∧
      (∀ u, HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb (D₃ u) =
        negativeNativeH2Dirac s ρ a b ha hb
          (HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋)
            I s.metric ρ a b ha hb u)) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖D₃ u‖ ≤ K * ‖u‖) := by
  refine (exists_negativeSmoothDirac_H3_H2_bound s ρ a b ha hb).elim ?_
  intro K hK
  have hcomm (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
      HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb (negativeH3SmoothOutput s ρ a b ha hb ψ) =
      ((negativeNativeH2Dirac s ρ a b ha hb).comp
        (HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb))
        (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb ψ) :=
    (negativeNativeH2Dirac_smooth s ρ a b ha hb ψ).symm
  have hex := HermitianSectionH3.exists_unique_operator_extension_with_square
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
    (negativeH3SmoothOutput s ρ a b ha hb)
    (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    ((negativeNativeH2Dirac s ρ a b ha hb).comp
      (HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb))
    hcomm hK.2
  exact hex.exists.imp (fun _ hD => ⟨hD.1, hD.2.1, K, hK.1, hD.2.2⟩)

/-- The actual native negative Dirac on the unchanged original H3 and H2 spaces. -/
def negativeNativeH3Dirac : H3₋ →L[ℂ] H2₊ :=
  (exists_negativeNativeH3Dirac s ρ a b ha hb).choose

/-- Restriction to original smooth sections is the actual smooth native Dirac. -/
@[simp] theorem negativeNativeH3Dirac_smooth (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH3Dirac s ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb (D₋ ψ) :=
  (exists_negativeNativeH3Dirac s ρ a b ha hb).choose_spec.1 ψ

/-- The literal H2-to-H1 projection recovers the actual native H2 Dirac square. -/
theorem negativeNativeH3Dirac_toH1 (u : H3₋) :
    HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (negativeNativeH3Dirac s ρ a b ha hb u) =
    negativeNativeH2Dirac s ρ a b ha hb
      (HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb u) :=
  (exists_negativeNativeH3Dirac s ρ a b ha hb).choose_spec.2.1 u

/-- A single nonnegative constant bounds the completed map in the original norms. -/
theorem negativeNativeH3Dirac_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : H3₋, ‖negativeNativeH3Dirac s ρ a b ha hb u‖ ≤ K * ‖u‖ :=
  by
    refine (exists_negativeSmoothDirac_H3_H2_bound s ρ a b ha hb).elim ?_
    intro K hK
    refine ⟨K, hK.1, ?_⟩
    exact HermitianSectionH3.operator_bound_of_smooth_output
      (F := Spin4.negativeSpinors) (V := V₋) (Y := H2₊) I s.metric ρ a b ha hb
      (negativeNativeH3Dirac s ρ a b ha hb) (negativeH3SmoothOutput s ρ a b ha hb)
      (negativeNativeH3Dirac_smooth s ρ a b ha hb) hK.2

/-- Density gives uniqueness among all continuous linear extensions of the
actual smooth operator, without any additional regularity assumption. -/
theorem negativeNativeH3Dirac_unique (D₃ : H3₋ →L[ℂ] H2₊)
    (hD : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      D₃ (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb (D₋ ψ)) :
    D₃ = negativeNativeH3Dirac s ρ a b ha hb := by
  exact HermitianSectionH3.operator_eq_of_smooth_output
    (F := Spin4.negativeSpinors) (V := V₋) (Y := H2₊)
    I s.metric ρ a b ha hb D₃ (negativeNativeH3Dirac s ρ a b ha hb)
    (negativeH3SmoothOutput s ρ a b ha hb) hD
    (negativeNativeH3Dirac_smooth s ρ a b ha hb)

/-- Equality of actual continuous linear maps around the original H3/H2/H1 square. -/
theorem negativeNativeH3Dirac_commuting_square :
    (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb).comp (negativeNativeH3Dirac s ρ a b ha hb) =
    (negativeNativeH2Dirac s ρ a b ha hb).comp
      (HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb) := by
  apply ContinuousLinearMap.ext
  intro u
  exact negativeNativeH3Dirac_toH1 s ρ a b ha hb u

end Smoothability.SpinSpinCCompatibility
