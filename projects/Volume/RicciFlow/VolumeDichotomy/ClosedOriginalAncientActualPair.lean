/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry

/-! # Identifying the ancient atlas target with the prescribed strict-past pair

The atlas restricts an ambient pair. The geometric conclusions use the
restriction of the actual flow to the full strict past. These two presentations
of the limiting pair are equal, including their probabilities and kernels.
-/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy

private def pairOnActualSubset {I J S : Set ℝ} (Q : MetricFlowPair.{u} I)
    (hS : S ⊆ Q.times) (hJ : S ⊆ J) (hn : volume (J \ S) = 0) : MetricFlowPair.{u} J where
  times := S
  subset := hJ
  null_compl := hn
  flow := Q.flow.restrict hS
  conjugate := Q.conjugate.restrict Q.flow hS
  fullSupport t := Q.fullSupport ⟨t, hS t.2⟩

private theorem pairOnActualSubset_congr {I J S T : Set ℝ} (Q : MetricFlowPair.{u} I)
    (hS : S ⊆ Q.times) (hJ : S ⊆ J) (hn : volume (J \ S) = 0)
    (hT : T ⊆ Q.times) (hJ' : T ⊆ J) (hn' : volume (J \ T) = 0) (e : S = T) :
    pairOnActualSubset Q hS hJ hn = pairOnActualSubset Q hT hJ' hn' := by subst T; rfl

/-- Restricting a pair to a fully defined subset gives the literal
restriction of its actual flow, with the original distinguished kernel law. -/
theorem pair_restrict_eq_of_fully_defined {I J : Set ℝ} (Q : MetricFlowPair.{u} I)
    (hJ : J ⊆ I) (h : J ⊆ Q.times) :
    Q.restrict hJ = ofConjugateHeatFlow (Q.flow.restrict h)
      (Q.conjugate.restrict Q.flow h) (fun t => Q.fullSupport ⟨t, h t.2⟩) :=
  pairOnActualSubset_congr Q inter_subset_right inter_subset_left (Q.restrict hJ).null_compl
    h Subset.rfl (by simp) (inter_eq_left.mpr h)

/-- The actual target used in the closed-limit structure inputs, carrying
the restriction of the specified distinguished probability. -/
def closedOriginalStrictPastPair {h : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (full : Q.times = Iic h) : MetricFlowPair.{u} (Iio h) :=
  let inc : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  ofConjugateHeatFlow (closedLimitStrictPast Q full) (Q.conjugate.restrict Q.flow inc)
    (fun t => Q.fullSupport ⟨t, inc t.2⟩)

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Equality of the target pairs lets one use the common ancient atlas
with precisely the strict-past flow in the Appendix B conclusions. -/
theorem originalOpenPairs_limit_eq_prescribed (full : Q.times = Iic h) :
    P.originalOpenPairs none = closedOriginalStrictPastPair Q full :=
  pair_restrict_eq_of_fully_defined Q Iio_subset_Iic_self
    (fun _ ht => full.ge (show _ ≤ h from le_of_lt ht))

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
