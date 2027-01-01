import Continuation.DiracWeakDomain.Full
import Continuation.DiracWeakDomain.ChiralPairing

/-! Maximal weak domains for the original chiral restrictions. -/
noncomputable section
open Bundle TauCeti Set
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)

/-- The actual positive H1 inclusion commutes with the original projections. -/
theorem positiveSpinorH1ToL2_projection (u : s.SpinorH1) :
    s.positiveSpinorH1ToL2 (s.spinorH1PositiveProjection u) =
      s.spinorL2PositiveProjection (s.spinorH1ToL2 u) := by
  apply Subtype.ext
  exact s.spinorH1ToL2_positive u

/-- The actual negative H1 inclusion commutes with the original projections. -/
theorem negativeSpinorH1ToL2_projection (u : s.SpinorH1) :
    s.negativeSpinorH1ToL2 (s.spinorH1NegativeProjection u) =
      s.spinorL2NegativeProjection (s.spinorH1ToL2 u) := by
  apply Subtype.ext
  exact s.spinorH1ToL2_negative u

variable [T2Space M] [BoundarylessManifold I M]

/-- The adjoint test relation of the original positive operator gives precisely
an element of the original negative H1 domain and its original Dirac image. -/
theorem negativeSpinorH1Dirac_weak_domain_iff
    (x : s.spinorL2NegativeSubspace) (y : s.spinorL2PositiveSubspace) :
    (∀ v : s.spinorH1PositiveSubspace, inner ℂ (s.positiveSpinorH1Dirac v) x =
      inner ℂ (s.positiveSpinorH1ToL2 v) y) ↔
      ∃ u : s.spinorH1NegativeSubspace,
        s.negativeSpinorH1ToL2 u = x ∧ s.negativeSpinorH1Dirac u = y := by
  constructor
  · intro hweak
    have hfull : ∀ v : s.SpinorH1, inner ℂ (s.spinorH1Dirac v) (x : s.SpinorL2) =
        inner ℂ (s.spinorH1ToL2 v) (y : s.SpinorL2) := by
      intro v
      rw [s.inner_spinorL2_negative_subtype, s.inner_spinorL2_positive_subtype,
        ← s.positiveSpinorH1Dirac_projection, ← s.positiveSpinorH1ToL2_projection]
      exact hweak (s.spinorH1PositiveProjection v)
    obtain ⟨u, hJu, hDu⟩ := (s.spinorH1Dirac_weak_domain_iff x y).mp hfull
    refine ⟨s.spinorH1NegativeProjection u, ?_, ?_⟩
    · rw [s.negativeSpinorH1ToL2_projection, hJu, s.spinorL2NegativeProjection_subtype]
    · rw [s.negativeSpinorH1Dirac_projection, hDu, s.spinorL2PositiveProjection_subtype]
  · rintro ⟨u, rfl, rfl⟩ v
    exact s.spinorH1Dirac_green v u

/-- The adjoint test relation of the original negative operator gives precisely
an element of the original positive H1 domain and its original Dirac image. -/
theorem positiveSpinorH1Dirac_weak_domain_iff
    (x : s.spinorL2PositiveSubspace) (y : s.spinorL2NegativeSubspace) :
    (∀ v : s.spinorH1NegativeSubspace, inner ℂ (s.negativeSpinorH1Dirac v) x =
      inner ℂ (s.negativeSpinorH1ToL2 v) y) ↔
      ∃ u : s.spinorH1PositiveSubspace,
        s.positiveSpinorH1ToL2 u = x ∧ s.positiveSpinorH1Dirac u = y := by
  constructor
  · intro hweak
    have hfull : ∀ v : s.SpinorH1, inner ℂ (s.spinorH1Dirac v) (x : s.SpinorL2) =
        inner ℂ (s.spinorH1ToL2 v) (y : s.SpinorL2) := by
      intro v
      rw [s.inner_spinorL2_positive_subtype, s.inner_spinorL2_negative_subtype,
        ← s.negativeSpinorH1Dirac_projection, ← s.negativeSpinorH1ToL2_projection]
      exact hweak (s.spinorH1NegativeProjection v)
    obtain ⟨u, hJu, hDu⟩ := (s.spinorH1Dirac_weak_domain_iff x y).mp hfull
    refine ⟨s.spinorH1PositiveProjection u, ?_, ?_⟩
    · rw [s.positiveSpinorH1ToL2_projection, hJu, s.spinorL2PositiveProjection_subtype]
    · rw [s.positiveSpinorH1Dirac_projection, hDu, s.spinorL2NegativeProjection_subtype]
  · rintro ⟨u, rfl, rfl⟩ v
    exact s.spinorH1Dirac_green v u
end Smoothability.TangentSpinLift
