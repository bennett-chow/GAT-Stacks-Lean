import Continuation.DiracSecondCoordinate.CoordinateEnergyBound
import Continuation.SpinCCompatibility.ChiralCutoffH1Bound
import Continuation.SpinCCompatibility.H1Compatibility
import Continuation.DiracEnergy.Resolvent

/-! Actual arbitrary-cutoff first derivative control from the accepted H1 comparison. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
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
private local instance actualCutoffBorel : MeasurableSpace M := borel M
private local instance actualCutoffBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete

/-- One constant controls a genuine arbitrary-cutoff directional coordinate
in the unchanged Euclidean L2 norm, for every original smooth negative section. -/
theorem exists_negativeArbitraryCutoffDerivative_H1_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (w : EuStd) (hw : ‖w‖ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.NegativeSmoothL2
      (spinCCocycle s.smoothFrameLiftCover) s.metric,
      ‖derivativeL2Linear I c d χ.contMDiff hc hd w (toSection I _ ψ)‖ ≤
        K * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  apply Smoothability.DiracSecondCoordinate.exists_bound_of_equiv
    (negativeSmoothL2Equiv s).toEquiv
    (fun ψ => ‖derivativeL2Linear I c d χ.contMDiff hc hd w (toSection I _ ψ)‖)
    (fun φ => ‖s.negativeSpinorH1Embedding φ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
  · exact exists_derivativeL2_bound_of_chart_energy I
      (fun φ => negativeSmoothSectionEquiv s φ)
      (fun φ => ‖s.negativeSpinorH1Embedding φ‖) (fun _ => norm_nonneg _)
      c d χ.contMDiff hc hd w hw
      (exists_negativeCutoffCoordinates_H1_bound s c d χ hc hd)
  · exact exists_negativeH1_reverse_bound s ρ a b ha hb
end Smoothability.SpinSpinCCompatibility
