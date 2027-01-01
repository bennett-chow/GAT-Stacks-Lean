import Continuation.DiracFirstJetImage.ActualFirstJetH1Bound
import Continuation.DiracNegativeFirstJetImage.ActualNegativeFirstJetH1Bound
import Continuation.DiracSecondCoordinate.Donor.ChartTestLift
import Mathlib.Tactic.Ring

/-! Original supported smooth-section graph norm estimates at the unchanged SpinC interface. -/
noncomputable section
namespace IndexTheory.Index.Spin4.SupportedCoordinateBound4
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart WeakDirac4 WeakChartTranspose4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open DiracChartEstimate4 ChartTestReconstruction HermitianSectionH1
open scoped IndexTheory.Index.ComplexSmoothSections
local notation "D₊" => WeakDirac4.positiveTestOperator A g q hm R
local notation "D₋" => WeakDirac4.negativeTestOperator A g q hm R
variable (c d : M) (η : C^∞⟮I, M; ℝ⟯)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))

/-- One constant controls every original smooth section supported where the fixed outer cutoff
is one. The coordinates and first derivatives are the original H1 chart producers. -/
theorem exists_positiveSupportedSmooth_Dirac_coordinate_bound :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ψ : Spin4.PositiveSmoothL2 C g,
      (∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), η x = 1) →
      (‖D₊ ψ‖ + ‖ψ‖) ≤
        C₁ * (‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
              (toSection I _ ψ)‖) := by
  obtain ⟨B, hB, hdirac⟩ := exists_norm_positiveTestOperator_cutoff_le
    A g q hm R c d η hηc hηd
  obtain ⟨L, hL, hvalue⟩ := exists_smooth_norm_le_pushed_sectionCoordinates
    (F := Spin4.positiveSpinors) (V := (Spin4.SpinCCocycle4.positiveCore C).Fiber)
    g c d (isClosed_tsupport (η : M → ℝ)).isCompact hηc hηd
  refine ⟨B + L, add_nonneg hB hL.le, ?_⟩
  intro ψ hηone
  have hsupp : tsupport (fun x => ‖toSection I _ ψ x‖) ⊆ tsupport (η : M → ℝ) := by
    intro x hx
    exact subset_tsupport (η : M → ℝ) (by
      change η x ≠ 0
      rw [hηone x hx]
      exact one_ne_zero)
  have hcut : positiveCutoffSection g η ψ = ψ := by
    apply ContMDiffSection.ext
    intro x
    change η x • toSection I _ ψ x = toSection I _ ψ x
    by_cases hx : x ∈ tsupport (fun y => ‖toSection I _ ψ y‖)
    · rw [hηone x hx, one_smul]
    · have hz : toSection I _ ψ x = 0 :=
        norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport
          (f := fun y => ‖toSection I _ ψ y‖) hx)
      rw [hz, smul_zero]
  have hcoords : pushed I c (sectionCoordinates d (toSection I _ ψ)) =
      chartCoordinatesLinear I c d η (toSection I _ ψ) := by
    change pushed I c _ = pushed I c _
    apply congrArg (pushed I c)
    funext x
    change (trivializationAt Spin4.positiveSpinors
      (Spin4.SpinCCocycle4.positiveCore C).Fiber d).linearMapAt ℂ x
        (toSection I _ ψ x) =
      η x • (trivializationAt Spin4.positiveSpinors
        (Spin4.SpinCCocycle4.positiveCore C).Fiber d).linearMapAt ℂ x
          (toSection I _ ψ x)
    by_cases hx : x ∈ tsupport (fun y => ‖toSection I _ ψ y‖)
    · rw [hηone x hx, one_smul]
    · have hz : toSection I _ ψ x = 0 :=
        norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport
          (f := fun y => ‖toSection I _ ψ y‖) hx)
      rw [hz, map_zero, smul_zero]
  have hval : ‖ψ‖ ≤ L * ‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ := by
    have h := hvalue ψ hsupp
    rw [hcoords] at h
    simpa only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp] using h
  have hD := hdirac ψ
  rw [hcut] at hD
  let N := ‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ +
    ∑ k : Fin (Module.finrank ℝ E4),
      ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
        (toSection I _ ψ)‖
  have hvN : ‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ ≤ N :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hvalN : ‖ψ‖ ≤ L * N :=
    hval.trans (mul_le_mul_of_nonneg_left hvN hL.le)
  calc
    _ ≤ B * N + L * N := add_le_add hD hvalN
    _ = (B + L) * N := by ring

/-- One constant bounds every original chart test supported where the fixed outer cutoff is one,
using its actual zero-extended Euclidean value and first partials. No density is asserted. -/
theorem exists_positiveChartTest_bound_of_supported
    (F : Spin4.PositiveSmoothL2 C g → ℝ)
    (hs : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ψ : Spin4.PositiveSmoothL2 C g,
      (∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), η x = 1) →
      F ψ ≤ C₀ * (‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
            (toSection I _ ψ)‖)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (ψ : E4 → Spin4.positiveSpinors)
      (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψt : tsupport ψ ⊆ (extChartAt I c).target)
      (hψd : (extChartAt I c).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt d)),
      (∀ x ∈ (extChartAt I c).symm '' tsupport ψ, η x = 1) →
      F (positiveChartTest (C := C) g c d ψ hψ hψc hψt hψd) ≤
        C₁ * ((eLpNorm (ψ ∘ toEuclidean.symm) 2 (volume : Measure EuStd)).toReal +
          ∑ k : Fin (Module.finrank ℝ E4),
            (eLpNorm (fun y : EuStd => fderiv ℝ (ψ ∘ toEuclidean.symm) y
              (EuclideanSpace.single k 1)) 2 volume).toReal) := by
  obtain ⟨C₀, hC, hbound⟩ := hs
  refine ⟨C₀, hC, ?_⟩
  intro ψ hψ hψc hψt hψd hηone
  let t := positiveChartTest (C := C) g c d ψ hψ hψc hψt hψd
  have hsupp : tsupport (fun x => ‖toSection I _ t x‖) ⊆
      (extChartAt I c).symm '' tsupport ψ :=
    bundleTest_tsupport c d ψ hψ hψc hψt hψd
  have h := hbound t (fun x hx => hηone x (hsupp hx))
  have hcoords := chartCoordinates_liftTest
    (F := Spin4.positiveSpinors) (V := (Spin4.SpinCCocycle4.positiveCore C).Fiber)
    I g c d ψ hψ hψc hψt hψd η hηone
  change chartCoordinatesLinear I c d η (toSection I _ t) = ψ ∘ toEuclidean.symm at hcoords
  simp only [smoothChartL2, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_toLp] at h
  simpa only [hcoords] using h

/-- One constant controls every original smooth section supported where the fixed outer cutoff
is one. The coordinates and first derivatives are the original H1 chart producers. -/
theorem exists_negativeSupportedSmooth_Dirac_coordinate_bound :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ψ : Spin4.NegativeSmoothL2 C g,
      (∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), η x = 1) →
      (‖D₋ ψ‖ + ‖ψ‖) ≤
        C₁ * (‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
              (toSection I _ ψ)‖) := by
  obtain ⟨B, hB, hdirac⟩ := exists_norm_negativeTestOperator_cutoff_le
    A g q hm R c d η hηc hηd
  obtain ⟨L, hL, hvalue⟩ := exists_smooth_norm_le_pushed_sectionCoordinates
    (F := Spin4.negativeSpinors) (V := (Spin4.SpinCCocycle4.negativeCore C).Fiber)
    g c d (isClosed_tsupport (η : M → ℝ)).isCompact hηc hηd
  refine ⟨B + L, add_nonneg hB hL.le, ?_⟩
  intro ψ hηone
  have hsupp : tsupport (fun x => ‖toSection I _ ψ x‖) ⊆ tsupport (η : M → ℝ) := by
    intro x hx
    exact subset_tsupport (η : M → ℝ) (by
      change η x ≠ 0
      rw [hηone x hx]
      exact one_ne_zero)
  have hcut : negativeCutoffSection g η ψ = ψ := by
    apply ContMDiffSection.ext
    intro x
    change η x • toSection I _ ψ x = toSection I _ ψ x
    by_cases hx : x ∈ tsupport (fun y => ‖toSection I _ ψ y‖)
    · rw [hηone x hx, one_smul]
    · have hz : toSection I _ ψ x = 0 :=
        norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport
          (f := fun y => ‖toSection I _ ψ y‖) hx)
      rw [hz, smul_zero]
  have hcoords : pushed I c (sectionCoordinates d (toSection I _ ψ)) =
      chartCoordinatesLinear I c d η (toSection I _ ψ) := by
    change pushed I c _ = pushed I c _
    apply congrArg (pushed I c)
    funext x
    change (trivializationAt Spin4.negativeSpinors
      (Spin4.SpinCCocycle4.negativeCore C).Fiber d).linearMapAt ℂ x
        (toSection I _ ψ x) =
      η x • (trivializationAt Spin4.negativeSpinors
        (Spin4.SpinCCocycle4.negativeCore C).Fiber d).linearMapAt ℂ x
          (toSection I _ ψ x)
    by_cases hx : x ∈ tsupport (fun y => ‖toSection I _ ψ y‖)
    · rw [hηone x hx, one_smul]
    · have hz : toSection I _ ψ x = 0 :=
        norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport
          (f := fun y => ‖toSection I _ ψ y‖) hx)
      rw [hz, map_zero, smul_zero]
  have hval : ‖ψ‖ ≤ L * ‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ := by
    have h := hvalue ψ hsupp
    rw [hcoords] at h
    simpa only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp] using h
  have hD := hdirac ψ
  rw [hcut] at hD
  let N := ‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ +
    ∑ k : Fin (Module.finrank ℝ E4),
      ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
        (toSection I _ ψ)‖
  have hvN : ‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ ≤ N :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hvalN : ‖ψ‖ ≤ L * N :=
    hval.trans (mul_le_mul_of_nonneg_left hvN hL.le)
  calc
    _ ≤ B * N + L * N := add_le_add hD hvalN
    _ = (B + L) * N := by ring

/-- One constant bounds every original chart test supported where the fixed outer cutoff is one,
using its actual zero-extended Euclidean value and first partials. No density is asserted. -/
theorem exists_negativeChartTest_bound_of_supported
    (F : Spin4.NegativeSmoothL2 C g → ℝ)
    (hs : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ψ : Spin4.NegativeSmoothL2 C g,
      (∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), η x = 1) →
      F ψ ≤ C₀ * (‖smoothChartL2 I g c d η.contMDiff hηc hηd ψ‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
            (toSection I _ ψ)‖)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (ψ : E4 → Spin4.negativeSpinors)
      (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψt : tsupport ψ ⊆ (extChartAt I c).target)
      (hψd : (extChartAt I c).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt d)),
      (∀ x ∈ (extChartAt I c).symm '' tsupport ψ, η x = 1) →
      F (negativeChartTest (C := C) g c d ψ hψ hψc hψt hψd) ≤
        C₁ * ((eLpNorm (ψ ∘ toEuclidean.symm) 2 (volume : Measure EuStd)).toReal +
          ∑ k : Fin (Module.finrank ℝ E4),
            (eLpNorm (fun y : EuStd => fderiv ℝ (ψ ∘ toEuclidean.symm) y
              (EuclideanSpace.single k 1)) 2 volume).toReal) := by
  obtain ⟨C₀, hC, hbound⟩ := hs
  refine ⟨C₀, hC, ?_⟩
  intro ψ hψ hψc hψt hψd hηone
  let t := negativeChartTest (C := C) g c d ψ hψ hψc hψt hψd
  have hsupp : tsupport (fun x => ‖toSection I _ t x‖) ⊆
      (extChartAt I c).symm '' tsupport ψ :=
    bundleTest_tsupport c d ψ hψ hψc hψt hψd
  have h := hbound t (fun x hx => hηone x (hsupp hx))
  have hcoords := chartCoordinates_liftTest
    (F := Spin4.negativeSpinors) (V := (Spin4.SpinCCocycle4.negativeCore C).Fiber)
    I g c d ψ hψ hψc hψt hψd η hηone
  change chartCoordinatesLinear I c d η (toSection I _ t) = ψ ∘ toEuclidean.symm at hcoords
  simp only [smoothChartL2, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_toLp] at h
  simpa only [hcoords] using h

end IndexTheory.Index.Spin4.SupportedCoordinateBound4
