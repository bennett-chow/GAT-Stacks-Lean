import Continuation.SpinCCompatibility.Donor.SpinCBundleCore4

/-! Literal original determinant pair and zero section, excluding the Thom-class producer.
Exact source revisions and ranges are recorded in Evidence/donor-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.Spin4.DeterminantIntegralClass4
open Bundle Set Topology
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

def puncturedDeterminant : Set C.determinantCore.TotalSpace := {p | p.snd ≠ 0}

def zeroSection : C(M,C.determinantCore.TotalSpace) :=
  ⟨Bundle.zeroSection ℂ C.determinantCore.Fiber,Bundle.Trivialization.continuous_zeroSection ℂ⟩

end IndexTheory.Index.Spin4.DeterminantIntegralClass4
