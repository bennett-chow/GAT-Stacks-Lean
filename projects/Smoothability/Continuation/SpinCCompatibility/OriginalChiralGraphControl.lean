import Smoothability.Topology.TangentSpinorH1LowerEstimate
import Smoothability.Topology.TangentSpinorChiralOperators

/-! # The accepted intrinsic elliptic estimate on its actual chiral subspaces -/
noncomputable section
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- Restriction of the accepted full estimate to its genuine positive chiral H1 subspace. -/
theorem exists_norm_positiveSpinorH1_le_dirac_add_L2 :
    ∃ C : NNReal, ∀ u : s.spinorH1PositiveSubspace,
      ‖u‖ ≤ (C : ℝ) * (‖s.positiveSpinorH1Dirac u‖ + ‖s.positiveSpinorH1ToL2 u‖) := by
  obtain ⟨C, hC⟩ := s.exists_norm_spinorH1_le_dirac_add_L2
  exact ⟨C, fun u => hC u.val⟩

/-- The same accepted estimate on the genuine negative chiral H1 subspace. -/
theorem exists_norm_negativeSpinorH1_le_dirac_add_L2 :
    ∃ C : NNReal, ∀ u : s.spinorH1NegativeSubspace,
      ‖u‖ ≤ (C : ℝ) * (‖s.negativeSpinorH1Dirac u‖ + ‖s.negativeSpinorH1ToL2 u‖) := by
  obtain ⟨C, hC⟩ := s.exists_norm_spinorH1_le_dirac_add_L2
  exact ⟨C, fun u => hC u.val⟩

end Smoothability.TangentSpinLift
