import Continuation.DiracEnergy.Analysis.PeetreExistence
import Continuation.SpinCCompatibility.NativeGraphCompatibility
import Continuation.SpinCCompatibility.NativeNamedChoiceCompatibility
import Continuation.SpinCCompatibility.H1CompactCompatibility

/-! Quadratic coercivity on the original named H1 Dirac carriers and unchanged norms. -/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
private local instance energyCompatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance energyCompatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance energyCompatibility_positive_real
    : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance energyCompatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance energyCompatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance energyCompatibility_negative_real
    : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance energyBorel : MeasurableSpace M := borel M
private local instance energyBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

private theorem positiveNative_energy_coercive :
    ∃ r : ℝ, 0 < r ∧ ∀ u : H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb,
      r * ‖u‖ ^ 2 ≤ ‖inclusion I s.metric ρ a b ha hb u‖ ^ 2 +
        ‖positiveNativeH1Dirac s ρ a b ha hb u‖ ^ 2 := by
  exact IndexTheory.SpinCIndex.ProPeetreEnergyConsumer.shifted_energy_coercive_of_exists_peetre
    (inclusion (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb)
    (positiveNativeH1Dirac s ρ a b ha hb)
    (exists_norm_positiveH1_le_nativeDirac_add_L2 s ρ a b ha hb)

/-- The accepted native graph estimate gives coercivity for the original named positive map. -/
theorem positiveH1Dirac_energy_coercive :
    ∃ r : ℝ, 0 < r ∧ ∀ u : H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb,
      r * ‖u‖ ^ 2 ≤ ‖inclusion I s.metric ρ a b ha hb u‖ ^ 2 +
        ‖Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
          (spinCConnectionForms s.smoothFrameLiftCover) s.metric
          (metricCoframe s.smoothFrameLiftCover)
          (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
          (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb u‖ ^ 2 := by
  exact (congrArg
    (fun D : H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb →L[ℂ]
      Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric =>
      ∃ r : ℝ, 0 < r ∧ ∀ u, r * ‖u‖ ^ 2 ≤
        ‖inclusion I s.metric ρ a b ha hb u‖ ^ 2 + ‖D u‖ ^ 2)
    (positiveNativeH1Dirac_eq_upstream s ρ a b ha hb)).mp
      (positiveNative_energy_coercive s ρ a b ha hb)

private theorem negativeNative_energy_coercive :
    ∃ r : ℝ, 0 < r ∧ ∀ u : H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb,
      r * ‖u‖ ^ 2 ≤ ‖inclusion I s.metric ρ a b ha hb u‖ ^ 2 +
        ‖negativeNativeH1Dirac s ρ a b ha hb u‖ ^ 2 := by
  exact IndexTheory.SpinCIndex.ProPeetreEnergyConsumer.shifted_energy_coercive_of_exists_peetre
    (inclusion (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb)
    (negativeNativeH1Dirac s ρ a b ha hb)
    (exists_norm_negativeH1_le_nativeDirac_add_L2 s ρ a b ha hb)

/-- The accepted native graph estimate gives coercivity for the original named negative map. -/
theorem negativeH1Dirac_energy_coercive :
    ∃ r : ℝ, 0 < r ∧ ∀ u : H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb,
      r * ‖u‖ ^ 2 ≤ ‖inclusion I s.metric ρ a b ha hb u‖ ^ 2 +
        ‖Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
          (spinCConnectionForms s.smoothFrameLiftCover) s.metric
          (metricCoframe s.smoothFrameLiftCover)
          (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
          (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb u‖ ^ 2 := by
  exact (congrArg
    (fun D : H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb →L[ℂ]
      Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric =>
      ∃ r : ℝ, 0 < r ∧ ∀ u, r * ‖u‖ ^ 2 ≤
        ‖inclusion I s.metric ρ a b ha hb u‖ ^ 2 + ‖D u‖ ^ 2)
    (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb)).mp
      (negativeNative_energy_coercive s ρ a b ha hb)

end Smoothability.SpinSpinCCompatibility
