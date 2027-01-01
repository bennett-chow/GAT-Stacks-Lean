import Continuation.DiracWeakDomain.Analysis.ClosedRange
import Smoothability.Topology.TangentSpinorDiracWeakKernel
import Smoothability.Topology.TangentSpinorH1KernelRange
import Smoothability.Topology.TangentSpinorH1Green
import Smoothability.Topology.TangentSpinorH1Faithful

/-! The maximal weak domain of the original full Spin Dirac operator. -/
noncomputable section
open Bundle TauCeti Set
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- Testing against the entire original H1 domain characterizes the same H1
realization of the original full Dirac operator. -/
theorem spinorH1Dirac_weak_domain_iff (x y : s.SpinorL2) :
    (∀ v : s.SpinorH1, inner ℂ (s.spinorH1Dirac v) x =
      inner ℂ (s.spinorH1ToL2 v) y) ↔
      ∃ u : s.SpinorH1, s.spinorH1ToL2 u = x ∧ s.spinorH1Dirac u = y :=
  DiracWeakDomain.weak_domain_iff_of_closed_range s.spinorH1ToL2 s.spinorH1Dirac
    s.finiteDimensional_ker_and_isClosed_range_spinorH1Dirac.2
    s.spinorH1Dirac_green
    (fun z hz => s.exists_spinorH1_kernel_preimage_of_native_annihilator z
      (fun ψ => hz (s.spinorH1Embedding ψ))) x y

/-- Faithfulness of the original H1 inclusion makes the weak representative unique. -/
theorem spinorH1Dirac_weak_domain_existsUnique (x y : s.SpinorL2)
    (hweak : ∀ v : s.SpinorH1, inner ℂ (s.spinorH1Dirac v) x =
      inner ℂ (s.spinorH1ToL2 v) y) :
    ∃! u : s.SpinorH1, s.spinorH1ToL2 u = x ∧ s.spinorH1Dirac u = y :=
  DiracWeakDomain.weak_domain_existsUnique_of_closed_range s.spinorH1ToL2 s.spinorH1Dirac
    s.finiteDimensional_ker_and_isClosed_range_spinorH1Dirac.2
    s.spinorH1Dirac_green
    (fun z hz => s.exists_spinorH1_kernel_preimage_of_native_annihilator z
      (fun ψ => hz (s.spinorH1Embedding ψ))) s.spinorH1ToL2_injective x y hweak
end Smoothability.TangentSpinLift
