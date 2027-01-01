import Continuation.DiracSecondCoordinate.ActualNegativeCutoffBound
import Continuation.DiracSecondCoordinate.FirstJetLiftL2

/-! Actual first-jet L2 reconstruction from the original compact-chart volume comparison. -/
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

/-- The genuine first-jet section has original L2 norm bounded by the original
negative H1 norm, for each fixed unit-bounded coordinate direction. -/
theorem exists_negativeFirstJetLift_L2_H1_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (v : EuStd) (hv : ‖v‖ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.NegativeSmoothL2
      (spinCCocycle s.smoothFrameLiftCover) s.metric,
      ‖FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v‖ ≤
        K * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ :=
  Smoothability.DiracSecondCoordinate.exists_fixed_bound_trans
    (fun ψ v => ‖FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v‖)
    (fun ψ v => ‖derivativeL2Linear I c d χ.contMDiff hc hd v (toSection I _ ψ)‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (FirstJetLift.exists_firstJetLift_norm_le_derivative_direct
      (F := Spin4.negativeSpinors)
      (V := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric c d χ.contMDiff hc hd) v
    (exists_negativeArbitraryCutoffDerivative_H1_bound s ρ a b ha hb c d χ hc hd v hv)
end Smoothability.SpinSpinCCompatibility
