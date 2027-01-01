import Continuation.DiracWeakDomain.Full
import Continuation.DiracWeakDomain.Analysis.PartialOperator
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-! Self-adjointness of the original full Dirac on its actual H1 range in L2. -/
noncomputable section
open Bundle TauCeti Set
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- The original full Dirac with domain the actual original H1 inclusion range
inside the same L2 Hilbert space. -/
def spinorDiracL2 : s.SpinorL2 →ₗ.[ℂ] s.SpinorL2 :=
  DiracWeakDomain.realizedOperator s.spinorH1ToL2 s.spinorH1Dirac s.spinorH1ToL2_injective

/-- The partial operator has exactly the original H1 range as domain. -/
theorem spinorDiracL2_domain : s.spinorDiracL2.domain = s.spinorH1ToL2.range := rfl

/-- Its action is exactly the original H1 Dirac action. -/
theorem spinorDiracL2_apply_h1 (u : s.SpinorH1) :
    s.spinorDiracL2 ⟨s.spinorH1ToL2 u, ⟨u, rfl⟩⟩ = s.spinorH1Dirac u :=
  DiracWeakDomain.realizedOperator_apply _ _ _ u

/-- The proved maximal weak domain and original Green identity close actual
self-adjointness on the original Hilbert space. -/
theorem spinorDiracL2_isSelfAdjoint : IsSelfAdjoint s.spinorDiracL2 :=
  DiracWeakDomain.realizedOperator_isSelfAdjoint _ _ s.spinorH1ToL2_injective
    s.denseRange_spinorH1ToL2 s.spinorH1Dirac_green
    (fun x y => (s.spinorH1Dirac_weak_domain_iff x y).mp)

/-- This actual-domain Dirac is closed in the original L2 product topology. -/
theorem spinorDiracL2_isClosed : s.spinorDiracL2.IsClosed :=
  s.spinorDiracL2_isSelfAdjoint.isClosed

/-- Every nonreal shift of the actual-domain Dirac is bijective. -/
theorem spinorDiracL2_nonreal_shift_bijective (z : ℂ) (hz : z.im ≠ 0) :
    Function.Bijective (fun u : s.spinorDiracL2.domain =>
      z • (u : s.SpinorL2) - s.spinorDiracL2 u) :=
  s.spinorDiracL2_isSelfAdjoint.smul_sub_bijective hz
end Smoothability.TangentSpinLift
