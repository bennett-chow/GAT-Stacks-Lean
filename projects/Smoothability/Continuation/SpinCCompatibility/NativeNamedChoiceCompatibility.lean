import Continuation.SpinCCompatibility.NativeTestCompatibility
import Continuation.SpinCCompatibility.NativeFredholmCompatibility
import Continuation.SpinCCompatibility.Donor.NamedH1

/-! # Equality with the original generic named H1 Dirac choices -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
private local instance nativeTestCompatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance nativeTestCompatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeTestCompatibility_positive_real
    : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeTestCompatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance nativeTestCompatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance nativeTestCompatibility_negative_real
    : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeTestBorel : MeasurableSpace M := borel M
private local instance nativeTestBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

/-- Equality of the actual extended operator with the donor's original generic choice. -/
theorem positiveNativeH1Dirac_eq_upstream :
    positiveNativeH1Dirac s ρ a b ha hb =
      Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb := by
  exact Spin4.H1Dirac4.positiveH1Dirac_unique (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
    (positiveNativeH1Dirac s ρ a b ha hb)
    (positiveNativeH1Dirac_testOperator s ρ a b ha hb)

/-- The original named donor operator has the accepted original complex index. -/
theorem index_upstream_positiveH1Dirac :
    (Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index =
        s.positiveSpinorH1Dirac.toLinearMap.index := by
  have he := congrArg (fun D => D.toLinearMap.index)
    (positiveNativeH1Dirac_eq_upstream s ρ a b ha hb)
  exact he.symm.trans (index_positiveNativeH1Dirac s ρ a b ha hb)

/-- The original named donor operator has even complex index. -/
theorem even_index_upstream_positiveH1Dirac :
    Even (Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index := by
  simpa only [ContinuousLinearMap.index_def,
    positiveNativeH1Dirac_eq_upstream s ρ a b ha hb] using
    even_index_positiveNativeH1Dirac s ρ a b ha hb

/-- The original named donor operator is Fredholm for the constructed Spin geometry. -/
theorem isFredholm_upstream_positiveH1Dirac :
    ContinuousLinearMap.IsFredholm (Spin4.H1Dirac4.positiveH1Dirac
      (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb) := by
  simpa only [positiveNativeH1Dirac_eq_upstream s ρ a b ha hb] using
    isFredholm_positiveNativeH1Dirac s ρ a b ha hb

/-- Equality of the actual extended operator with the donor's original generic choice. -/
theorem negativeNativeH1Dirac_eq_upstream :
    negativeNativeH1Dirac s ρ a b ha hb =
      Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb := by
  exact Spin4.H1Dirac4.negativeH1Dirac_unique (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
    (negativeNativeH1Dirac s ρ a b ha hb)
    (negativeNativeH1Dirac_testOperator s ρ a b ha hb)

/-- The original named donor operator has the accepted original complex index. -/
theorem index_upstream_negativeH1Dirac :
    (Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index =
        s.negativeSpinorH1Dirac.toLinearMap.index := by
  have he := congrArg (fun D => D.toLinearMap.index)
    (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb)
  exact he.symm.trans (index_negativeNativeH1Dirac s ρ a b ha hb)

/-- The original named donor operator has even complex index. -/
theorem even_index_upstream_negativeH1Dirac :
    Even (Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index := by
  simpa only [ContinuousLinearMap.index_def,
    negativeNativeH1Dirac_eq_upstream s ρ a b ha hb] using
    even_index_negativeNativeH1Dirac s ρ a b ha hb

/-- The original named donor operator is Fredholm for the constructed Spin geometry. -/
theorem isFredholm_upstream_negativeH1Dirac :
    ContinuousLinearMap.IsFredholm (Spin4.H1Dirac4.negativeH1Dirac
      (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb) := by
  simpa only [negativeNativeH1Dirac_eq_upstream s ρ a b ha hb] using
    isFredholm_negativeNativeH1Dirac s ρ a b ha hb

/-- The original named operator commutes with the actual H1 and L2 comparison maps. -/
theorem upstream_positiveH1Dirac_intertwines (u : s.spinorH1PositiveSubspace) :
    Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
      (positiveH1Equiv s ρ a b ha hb u) =
        negativeL2Equiv s (s.positiveSpinorH1Dirac u) := by
  have he := congrArg (fun D => D (positiveH1Equiv s ρ a b ha hb u))
    (positiveNativeH1Dirac_eq_upstream s ρ a b ha hb)
  exact he.symm.trans (positiveNativeH1Dirac_intertwines s ρ a b ha hb u)

/-- The original named operator commutes with the actual H1 and L2 comparison maps. -/
theorem upstream_negativeH1Dirac_intertwines (u : s.spinorH1NegativeSubspace) :
    Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
      (negativeH1Equiv s ρ a b ha hb u) =
        positiveL2Equiv s (s.negativeSpinorH1Dirac u) := by
  have he := congrArg (fun D => D (negativeH1Equiv s ρ a b ha hb u))
    (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb)
  exact he.symm.trans (negativeNativeH1Dirac_intertwines s ρ a b ha hb u)

end Smoothability.SpinSpinCCompatibility
