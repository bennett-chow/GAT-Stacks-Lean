import Continuation.DiracWeakDomain.Chiral

/-! Consumers of the original, unchanged full and chiral weak domains. -/
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

example (x y : s.SpinorL2)
    (h : ∀ v : s.SpinorH1, inner ℂ (s.spinorH1Dirac v) x =
      inner ℂ (s.spinorH1ToL2 v) y) :
    ∃! u : s.SpinorH1, s.spinorH1ToL2 u = x ∧ s.spinorH1Dirac u = y :=
  s.spinorH1Dirac_weak_domain_existsUnique x y h

example (x : s.spinorL2NegativeSubspace) (y : s.spinorL2PositiveSubspace)
    (h : ∀ v : s.spinorH1PositiveSubspace, inner ℂ (s.positiveSpinorH1Dirac v) x =
      inner ℂ (s.positiveSpinorH1ToL2 v) y) :
    ∃ u : s.spinorH1NegativeSubspace,
      s.negativeSpinorH1ToL2 u = x ∧ s.negativeSpinorH1Dirac u = y :=
  (s.negativeSpinorH1Dirac_weak_domain_iff x y).mp h

example (x : s.spinorL2PositiveSubspace) (y : s.spinorL2NegativeSubspace)
    (h : ∀ v : s.spinorH1NegativeSubspace, inner ℂ (s.negativeSpinorH1Dirac v) x =
      inner ℂ (s.negativeSpinorH1ToL2 v) y) :
    ∃ u : s.spinorH1PositiveSubspace,
      s.positiveSpinorH1ToL2 u = x ∧ s.positiveSpinorH1Dirac u = y :=
  (s.positiveSpinorH1Dirac_weak_domain_iff x y).mp h
end Smoothability.TangentSpinLift
