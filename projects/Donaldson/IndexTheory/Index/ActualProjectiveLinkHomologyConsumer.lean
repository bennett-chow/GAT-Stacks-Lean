import IndexTheory.Index.ComplexProjectiveHomology
import Mathlib.Tactic.Linter

/-!
# Homology of the actual reducible projective link

The link of a reducible with complex kernel `K` is the actual weight-one circle quotient
of the unit sphere of `K` (`ComplexProjectiveLink.CircleQuotient K`). When
`dim_ℂ K = m + 1`, its actual integral singular homology vanishes above degree `2m` and
in odd degrees and is infinite cyclic in degree `2m`. This identifies the group that
must contain the whole boundary class of the excised moduli space; it does not identify
that boundary class or evaluate any cap power.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualProjectiveLinkHomologyConsumer
open DifferentialGeometry.Topology DifferentialGeometry.ProjectiveSpace
open IndexTheory.Donaldson.ComplexProjectiveLink IndexTheory.Index.ComplexProjectiveHomology

variable (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]

/-- The actual circle-quotient link is homeomorphic to `CP m` when `dim_ℂ K = m + 1`. -/
def linkHomeomorph (m : ℕ) (hm : Module.finrank ℂ K = m + 1) : CircleQuotient K ≃ₜ CP m :=
  quotientHomeomorph.trans (homeomorphMap (ContinuousLinearEquiv.ofFinrankEq
    (by rw [hm, Module.finrank_fin_fun])))

/-- The actual reducible link has the integral homology of `CP m`. -/
theorem actual_link_homology (m : ℕ) (hm : Module.finrank ℂ K = m + 1) :
    (∀ k, (2 * m < k ∨ Odd k) → Subsingleton (integralSingularHomology k (CircleQuotient K))) ∧
      ∃ c : integralSingularHomology (2 * m) (CircleQuotient K),
        Function.Bijective (fun z : ℤ => z • c) := by
  obtain ⟨hv, c, hc⟩ := homology_CP m
  let e := fun k => homologyEquivOfHomeomorph k (linkHomeomorph K m hm)
  refine ⟨fun k hk => ?_, (e (2 * m)).symm c, ?_⟩
  · have := hv k hk
    exact (e k).injective.subsingleton
  · simpa only [Function.comp_def, map_zsmul] using (e (2 * m)).symm.bijective.comp hc

end IndexTheory.Index.ActualProjectiveLinkHomologyConsumer
#lint- only unusedArguments simpNF checkType synTaut
