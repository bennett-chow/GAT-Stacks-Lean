import Continuation.DiracSecondCoordinate.ActualNegativeCutoffBound
import Continuation.DiracSecondCoordinate.Donor.FirstJetLift
import Continuation.DiracSecondCoordinate.GenericExtraction

/-! Actual ordered second-coordinate extraction through the original smooth first-jet lift. -/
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
private local instance secondCoordinateBorel : MeasurableSpace M := borel M
private local instance secondCoordinateBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete

/-- For a fixed unit-bounded outer direction, one constant controls the literal
ordered second coordinate by the original H1 norm of its actual first-jet lift.
This is an extraction estimate; it is not an elliptic H2 gain theorem. -/
theorem exists_negativeSecondCoordinate_firstJet_H1_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (w : EuStd) (hw : ‖w‖ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.NegativeSmoothL2
      (spinCCocycle s.smoothFrameLiftCover) s.metric, ∀ v : EuStd,
      ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd v w
        (toSection I _ ψ)‖ ≤
      K * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖ :=
  FirstJetLift.exists_secondCoordinate_bound_of_cutoff_derivative I s.metric
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖) c d χ hc hd w
    (fun η hηc hηd => exists_negativeArbitraryCutoffDerivative_H1_bound
      s ρ a b ha hb c d η hηc hηd w hw)
end Smoothability.SpinSpinCCompatibility
