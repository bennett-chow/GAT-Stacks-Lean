/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.OnDomain

/-! # Gluing the literal compatible chart metrics

The metric coefficients agree on overlaps. Pointwise choice therefore gives
the same local form in every chart, and smoothness follows locally. No
partition averaging changes the physical metric, and no completeness or
countability assumption is needed for this construction.
-/
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*}

/-- Compatible actual open-domain metrics define a single global smooth
metric with their literal coefficients. The covering domains and all local
forms are fixed before any pointwise representative is chosen. -/
def characteristicMetricOfCompatibleDomains
    (U : ι → TopologicalSpace.Opens M)
    (g : ∀ i, SmoothRiemannianMetricOn (I := I) (U i : Set M))
    (cover : ∀ x : M, ∃ i, x ∈ U i)
    (compatible : ∀ i j (x : M), x ∈ U i → x ∈ U j → ∀ v w : TangentSpace I x,
      (g i).inner x v w = (g j).inner x v w) : SmoothRiemannianMetric I M := by
  classical
  let B (x : M) := (g (Classical.choose (cover x))).inner x
  have agree (i : ι) (x : M) (hx : x ∈ U i) : B x = (g i).inner x := by
    ext v w
    exact compatible _ i x (Classical.choose_spec (cover x)) hx v w
  refine { inner := B
           symm := fun x => (g (Classical.choose (cover x))).symm x
             (Classical.choose_spec (cover x))
           pos := fun x => (g (Classical.choose (cover x))).pos x
             (Classical.choose_spec (cover x))
           isVonNBounded := fun x => posDef_isVonNBounded (E := E) (B x)
             ((g (Classical.choose (cover x))).pos x (Classical.choose_spec (cover x)))
           contMDiff := ?_ }
  intro x
  let i := Classical.choose (cover x)
  have hx : x ∈ U i := Classical.choose_spec (cover x)
  have smooth := ((g i).contMDiffOn x hx).contMDiffAt ((U i).isOpen.mem_nhds hx)
  apply smooth.congr_of_eventuallyEq
  filter_upwards [(U i).isOpen.mem_nhds hx] with y hy
  exact congrArg (fun A => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y A) (agree i y hy)

/-- Every given chart coefficient is retained by the glued metric. -/
theorem characteristicMetricOfCompatibleDomains_inner
    (U : ι → TopologicalSpace.Opens M)
    (g : ∀ i, SmoothRiemannianMetricOn (I := I) (U i : Set M))
    (cover : ∀ x : M, ∃ i, x ∈ U i)
    (compatible : ∀ i j (x : M), x ∈ U i → x ∈ U j → ∀ v w : TangentSpace I x,
      (g i).inner x v w = (g j).inner x v w)
    (i : ι) (x : M) (hx : x ∈ U i) (v w : TangentSpace I x) :
    (characteristicMetricOfCompatibleDomains U g cover compatible).inner x v w =
      (g i).inner x v w := by
  classical
  change (g (Classical.choose (cover x))).inner x v w = _
  exact compatible _ i x (Classical.choose_spec (cover x)) hx v w

/-- The physical chart identities characterize the glued metric uniquely. -/
theorem characteristicMetricOfCompatibleDomains_unique
    (U : ι → TopologicalSpace.Opens M)
    (g : ∀ i, SmoothRiemannianMetricOn (I := I) (U i : Set M))
    (cover : ∀ x : M, ∃ i, x ∈ U i)
    (compatible : ∀ i j (x : M), x ∈ U i → x ∈ U j → ∀ v w : TangentSpace I x,
      (g i).inner x v w = (g j).inner x v w)
    (G : SmoothRiemannianMetric I M)
    (charts : ∀ i (x : M), x ∈ U i → ∀ v w : TangentSpace I x,
      G.inner x v w = (g i).inner x v w) :
    G = characteristicMetricOfCompatibleDomains U g cover compatible := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  obtain ⟨i, hi⟩ := cover x
  exact (charts i x hi v w).trans
    (characteristicMetricOfCompatibleDomains_inner U g cover compatible i x hi v w).symm

end RicciFlow.VolumeDichotomy
