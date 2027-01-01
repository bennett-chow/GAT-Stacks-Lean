import Continuation.DiracNegativeFirstJetImage.NegativeSupportedExpression
import Continuation.DiracFirstJetImage.CompactCutoffImage
import Continuation.DiracFirstJet.Donor.FirstJetImageBound

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section
namespace IndexTheory.Index.Spin4.FirstJetImage4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open FirstJetLift WeakChartTranspose4 ChartGraphReconstruction4
open WeakDirac4 ChartTestReconstruction
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open FirstOrderJetEstimate
variable (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
  (ha : tsupport χ ⊆ (chartAt H a).source)
  (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
  {K : Set EuStd} (hK : IsCompact K)
  (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
  (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ ⊆ K)
local notation "P" => firstOrder
  (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
  (extendedNegativeCoefficient A g q a b hK hKΩ none)
  (fun j => EuclideanSpace.single j 1)

include hχK in
/-- This controls the actual reconstructed Dirac image by the genuine compact
coefficient commutator. The derivative of P applied to the cutoff section is
retained explicitly; no elliptic estimate or cutoff correction is assumed. -/
theorem exists_negative_firstJet_chart_norm_bound (v : EuStd) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖negativeTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v)‖ ≤
        B * ((eLpNorm (chartCoordinatesLinear I a b χ (toSection I _ s)) 2 volume).toReal +
          (eLpNorm (fun y => fderiv ℝ
            (P (chartCoordinatesLinear I a b χ (toSection I _ s))) y v) 2 volume).toReal +
          ∑ j, (eLpNorm (fun y => fderiv ℝ
            (chartCoordinatesLinear I a b χ (toSection I _ s)) y
              (EuclideanSpace.single j 1)) 2 volume).toReal) := by
  obtain ⟨L, hL, hrec⟩ := DiracChartEstimate4.exists_smooth_norm_le_pushed_sectionCoordinates
    (F := positiveSpinors) (V := C.positiveCore.Fiber) g a b
    (isClosed_tsupport χ).isCompact ha hb
  obtain ⟨B, hB, hbound⟩ := exists_firstJet_image_bound
    (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
    (extendedNegativeCoefficient A g q a b hK hKΩ none)
    (fun j => EuclideanSpace.single j 1) v
    (fun j => (extendedNegativeCoefficient_properties A g q R a b hK hKΩ (some j)).1)
    (fun j => (extendedNegativeCoefficient_properties A g q R a b hK hKΩ (some j)).2.1)
    (extendedNegativeCoefficient_properties A g q R a b hK hKΩ none).1
    (extendedNegativeCoefficient_properties A g q R a b hK hKΩ none).2.1
  refine ⟨L * B, mul_nonneg hL.le hB, ?_⟩
  intro s
  let t := negativeTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v)
  have h := hrec t (negative_firstJet_dirac_tsupport A g q hm R a b hχ ha hb s v)
  have hunit : pushed I a (DiracChartEstimate4.sectionCoordinates b (toSection I _ t)) =
      chartCoordinatesLinear I a b (fun _ => 1) (toSection I _ t) := by
    change pushed I a _ = pushed I a _
    apply congrArg (pushed I a)
    funext x
    exact (one_smul ℝ _).symm
  have hid := negative_firstJet_extended_coordinates A g q hm R a b hχ ha hb
    hK hKΩ hχK (fun _ => 1) (fun _ _ => rfl) s v
  rw [hunit, hid] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (hbound (chartCoordinatesLinear I a b χ (toSection I _ s))
      (chartCoordinates_contDiff I a b hχ ha hb (toSection I _ s))
      (chartCoordinates_hasCompactSupport I a b ha (toSection I _ s))) hL.le).trans_eq
        (mul_assoc L B _).symm)
end IndexTheory.Index.Spin4.FirstJetImage4
