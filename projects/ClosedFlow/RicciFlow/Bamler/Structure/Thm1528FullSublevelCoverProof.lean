/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528SublevelCover
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Toward `Thm1528FullSublevelCoverStatement`: two transport ingredients and an obstruction

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4935) for Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`), setting of Subsection `subsec_setup_limit` (l.4471–4480).

The planned proof of `Thm1528FullSublevelCoverStatement` transports the original-sequence
lemma `CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover`
to limit rows. Two of its inputs are proved here:

* `thm1528_conjugate_eq_poleKernel`: the conjugate flow of a limit pair with a singleton slice
  at its greatest time is the conjugate heat kernel from that point (the lemma's `ν`), so
  `thm1528_poleKernel_support` gives the lemma's full-support hypothesis `_hν`;
* `curvatureRadius_le_of_carrier_subset`: the two-sided curvature radius can only grow when
  the time domain shrinks.

## Obstruction (faithfulness finding)

The lemma's sources end at the pole: `hT : ∀ i, IsGreatest (D i).carrier T`, as in the source
(`I_i = (-T_i, 0]`, l.4475). A `LimitRow` only asks `[Tᵢ - εᵢ⁻¹, Tᵢ] ⊆ Dᵢ`; `Dᵢ` may extend past
the pole time `Tᵢ`. `Thm1528IsFullRadius` (through `IsThm1528Radius`) uses the two-sided radius
`curvatureRadius (Z i).S x (Tᵢ + t)` on all of `Dᵢ`. Any source row for the lemma has a carrier
ending at the pole, so by `curvatureRadius_le_of_carrier_subset` its radius is at least the
target's, with equality only when the admissible windows `[t - r², t + r²]` stay below the pole.
Hence the lemma's radius hypothesis does not hold for the target's `rad`: the lemma covers the
sublevel set of a radius that may be larger, so its sublevel set may be smaller. Closing the gap
needs forward control of the row curvature on `(Tᵢ, Tᵢ + r²]` near the pole (pseudolocality),
or rows truncated at the pole (`Dᵢ ⊆ Iic Tᵢ`). Neither is in the frozen statement. This is not
evidence that the target is false: by pseudolocality the two radii should be comparable on the
near-pole band.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open scoped ENNReal NNReal Topology Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

/-- **The lemma's `ν` is the limit pair's conjugate flow.** If the slice of a metric-flow pair
at its greatest time `T` is a single point `p`, its distinguished conjugate flow is the
conjugate heat kernel `ν_{p;·}` based at `p`. Every earlier measure is the kernel mixture of the
terminal point mass (`probability_eq_kernel_of_subsingleton`). -/
theorem thm1528_conjugate_eq_poleKernel {I : Set ℝ} (R : MetricFlowPair.{u} I) {T : ℝ}
    (hT : IsGreatest R.times T) (hs : Subsingleton (R.flow.Slice ⟨T, hT.1⟩))
    (p : R.flow.Slice ⟨T, hT.1⟩) :
    R.conjugate = R.flow.conjugateHeatKernelOfGreatest hT p := by
  apply ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  exact (R.conjugate.probability_eq_kernel_of_subsingleton ⟨T, hT.1⟩ p t (hT.2 t.2)).trans
    (R.flow.conjugateHeatKernelOfGreatest_probability hT p t).symm

/-- **The lemma's full-support hypothesis `_hν`** for a limit pair with a singleton slice at its
greatest time: the conjugate heat kernel from the pole is the pair's conjugate flow, which has
full support. -/
theorem thm1528_poleKernel_support {I : Set ℝ} (R : MetricFlowPair.{u} I) {T : ℝ}
    (hT : IsGreatest R.times T) (hs : Subsingleton (R.flow.Slice ⟨T, hT.1⟩))
    (p : R.flow.Slice ⟨T, hT.1⟩) (t : R.times) :
    ((R.flow.conjugateHeatKernelOfGreatest hT p).probability t :
      Measure (R.flow.Slice t)).support = univ := by
  rw [← thm1528_conjugate_eq_poleKernel R hT hs p]
  exact R.fullSupport t

section Radius

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **The curvature radius is antitone in the time domain.** For the same solution family on a
smaller carrier, every admissible radius stays admissible (fewer times are tested), so the
two-sided radius can only grow. This is the direction of the obstruction in the module
docstring: a source row ending at the pole has radius at least that of the full row. -/
theorem curvatureRadius_le_of_carrier_subset {D D' : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (S' : SolutionOn (I := I) (M := M) D')
    (hb : S.base = S'.base) (hD : D'.carrier ⊆ D.carrier) (x : M) (t : ℝ) :
    curvatureRadius S x t ≤ curvatureRadius S' x t := by
  unfold curvatureRadius parabolicBoundRadius
  rw [hb]
  refine iSup₂_le fun r hr => le_iSup₂_of_le (f := fun r (_ : IsParabolicBoundRadius _ _ _ _ _ r)
    => ENNReal.ofReal r) r ⟨hr.1, fun s hs => hr.2 s (hD hs)⟩ le_rfl

end Radius

end RicciFlow.Bamler.Structure
