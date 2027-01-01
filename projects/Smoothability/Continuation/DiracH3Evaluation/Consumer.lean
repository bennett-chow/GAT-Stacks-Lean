import Continuation.DiracH3Evaluation.All

/-! Actual squared-resolvent consumers of native H3 evaluation and its integral norm law. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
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
private local instance nativeH3EvaluationConsumerBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationConsumerBorelSpace : BorelSpace M := ⟨rfl⟩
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

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric

private theorem norm_sq_iterate_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X) (hB : Function.Injective B) (f : X) (hf : f ≠ 0) :
    0 < ‖B (B f)‖ ^ 2 := by
  have hn : B (B f) ≠ 0 := by
    intro hz
    apply hf
    apply hB
    apply hB
    simpa only [map_zero] using hz
  exact sq_pos_of_pos (norm_pos_iff.mpr hn)

/-- A genuine nonzero original L2 input has a positive integrated evaluated
norm, exactly the original B² output norm under the accepted Q₃ inclusion. -/
example (f : L₊) (hf : f ≠ 0) :
    Integrable (fun x => ‖positiveNativeH3Evaluation s ρ a b ha hb x
      (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f)‖ ^ 2)
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ x, ‖positiveNativeH3Evaluation s ρ a b ha hb x
      (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f)‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) =
      ‖positiveDiracEnergyResolvent s ρ a b ha hb
        (positiveDiracEnergyResolvent s ρ a b ha hb f)‖ ^ 2 ∧
    0 < (∫ x, ‖positiveNativeH3Evaluation s ρ a b ha hb x
      (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f)‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) := by
  have h := positiveNativeH3Evaluation_integral_norm s ρ a b ha hb
    (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f)
  have he := DFunLike.congr_fun (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb) f
  have hnorm := congrArg (fun z : L₊ => ‖z‖ ^ 2) he
  have heq := h.2.trans hnorm
  refine ⟨h.1, heq, ?_⟩
  exact (norm_sq_iterate_pos (positiveDiracEnergyResolvent s ρ a b ha hb)
    (positiveDiracEnergyResolvent_injective s ρ a b ha hb) f hf).trans_eq heq.symm

/-- A genuine nonzero original L2 input has a positive integrated evaluated
norm, exactly the original B² output norm under the accepted Q₃ inclusion. -/
example (f : L₋) (hf : f ≠ 0) :
    Integrable (fun x => ‖negativeNativeH3Evaluation s ρ a b ha hb x
      (negativeDiracEnergyResolventSqH3 s ρ a b ha hb f)‖ ^ 2)
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ x, ‖negativeNativeH3Evaluation s ρ a b ha hb x
      (negativeDiracEnergyResolventSqH3 s ρ a b ha hb f)‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) =
      ‖negativeDiracEnergyResolvent s ρ a b ha hb
        (negativeDiracEnergyResolvent s ρ a b ha hb f)‖ ^ 2 ∧
    0 < (∫ x, ‖negativeNativeH3Evaluation s ρ a b ha hb x
      (negativeDiracEnergyResolventSqH3 s ρ a b ha hb f)‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) := by
  have h := negativeNativeH3Evaluation_integral_norm s ρ a b ha hb
    (negativeDiracEnergyResolventSqH3 s ρ a b ha hb f)
  have he := DFunLike.congr_fun (negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb) f
  have hnorm := congrArg (fun z : L₋ => ‖z‖ ^ 2) he
  have heq := h.2.trans hnorm
  refine ⟨h.1, heq, ?_⟩
  exact (norm_sq_iterate_pos (negativeDiracEnergyResolvent s ρ a b ha hb)
    (negativeDiracEnergyResolvent_injective s ρ a b ha hb) f hf).trans_eq heq.symm

end Smoothability.SpinSpinCCompatibility
