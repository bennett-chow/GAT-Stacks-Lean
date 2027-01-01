import Continuation.DiracWeakDomain.All

/-! Actual-domain, action and inverse consumers for the original full Dirac. -/
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

example : s.spinorDiracL2.domain = s.spinorH1ToL2.range := s.spinorDiracL2_domain

example (u : s.SpinorH1) :
    s.spinorDiracL2 ⟨s.spinorH1ToL2 u, ⟨u, rfl⟩⟩ = s.spinorH1Dirac u :=
  s.spinorDiracL2_apply_h1 u

example : IsSelfAdjoint s.spinorDiracL2 ∧ s.spinorDiracL2.IsClosed :=
  ⟨s.spinorDiracL2_isSelfAdjoint, s.spinorDiracL2_isClosed⟩

example (z : ℂ) (hz : z.im ≠ 0) :
    Function.Bijective (z • s.spinorH1ToL2 - s.spinorH1Dirac) ∧
      IsCompactOperator (s.spinorDiracL2Resolvent z hz) :=
  ⟨s.spinorH1Dirac_nonreal_shift_bijective z hz,
    s.spinorDiracL2Resolvent_isCompactOperator z hz⟩

example (z : ℂ) (hz : z.im ≠ 0) (f : s.SpinorL2) :
    z • s.spinorH1ToL2 ((s.spinorDiracL2ShiftEquiv z hz).symm f) -
      s.spinorH1Dirac ((s.spinorDiracL2ShiftEquiv z hz).symm f) = f :=
  s.spinorDiracL2ShiftEquiv_symm_spec z hz f
end Smoothability.TangentSpinLift
