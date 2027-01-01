import IndexTheory.Index.RecenterSolutionQuotient
import IndexTheory.Index.EquivariantRadialLink
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CompactProjectiveZeroFrontier
open Set Topology

/-- The SAME finite complex kernel of rank one has the existing genuine CP0
carrier as its projectivization, with the original quotient topology. -/
def projectiveZeroHomeomorph {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (hdim : (Module.finrank ℂ W : ℤ)=1) :
    Projectivization ℂ W ≃ₜ Donaldson.ComplexProjectiveZero := by
  have hd : Module.finrank ℂ W=Module.finrank ℂ ℂ := by
    simp only [Module.finrank_self]
    exact_mod_cast hdim
  exact DifferentialGeometry.ProjectiveSpace.homeomorphMap
    (ContinuousLinearEquiv.ofFinrankEq hd)

/-- At SAME complex index one, the ENTIRE topological frontier, not just one
local link, is the genuine CP0. This gives no orientation or normalized class. -/
theorem entire_frontier_rank_one {X W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (S : Set X) (hc : IsCompact S)
    (hfront : Nonempty (frontier S ≃ₜ Projectivization ℂ W))
    (hdim : (Module.finrank ℂ W : ℤ)=1) :
    IsCompact S ∧ Nonempty (frontier S ≃ₜ Donaldson.ComplexProjectiveZero) := by
  obtain ⟨e⟩ := hfront
  exact ⟨hc,⟨e.trans (projectiveZeroHomeomorph hdim)⟩⟩
end IndexTheory.Index.CompactProjectiveZeroFrontier
#lint- only unusedArguments simpNF synTaut
