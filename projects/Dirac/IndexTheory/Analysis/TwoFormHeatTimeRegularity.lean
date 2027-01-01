import IndexTheory.Analysis.TwoFormHeatKernel
import IndexTheory.Analysis.TwoFormHeatEquation

/-! # The pointwise time derivative of the actual smooth two-form heat flow -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private theorem heat_deriv {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    HasDerivAt (fun s => twoFormHeatSemigroup g o s f)
      (twoFormHeatSemigroupDeriv g o t ht f) t := by
  have h := twoFormHeatSemigroup_hasDerivAt g o ht f
  rw [hodgeLaplacianTwoFormL2_heatSemigroup g o ht f, neg_neg] at h
  exact h

private theorem heat_deriv_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatSemigroupDeriv g o (a + b) (by positivity) f =
      twoFormHeatSemigroup g o a (twoFormHeatSemigroupDeriv g o b hb f) := by
  have hleft := (heat_deriv g o (show 0 < a + b by positivity) f).scomp b
    ((hasDerivAt_id b).const_add a)
  have hright := (twoFormHeatSemigroup g o a).hasFDerivAt.comp_hasDerivAt b
    (heat_deriv g o hb f)
  have he : (fun s => twoFormHeatSemigroup g o (a + s) f) =ᶠ[nhds b]
      (fun s => twoFormHeatSemigroup g o a (twoFormHeatSemigroup g o s f)) := by
    filter_upwards [eventually_gt_nhds hb] with s hs
    exact congrArg (fun L => L f) ((twoFormHeatSemigroup g o).apply_add a s ha hs.le)
  simpa only [one_smul] using (hleft.congr_of_eventuallyEq he.symm).unique hright

private theorem smooth_heat_laplacian_toL2 (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothFormToAlternatingL2 g 2
        (metricHodgeLaplacianTwoForm g o (smoothTwoFormHeatSemigroup g o t ht f)) =
      -twoFormHeatSemigroupDeriv g o t ht f := by
  rw [← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2]
  have he : (⟨smoothFormToAlternatingL2 g 2 (smoothTwoFormHeatSemigroup g o t ht f),
      smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o _⟩ :
      (hodgeLaplacianTwoFormL2 g).domain) =
    ⟨twoFormHeatSemigroup g o t f,
      twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩ :=
    Subtype.ext (smoothTwoFormHeatSemigroup_toL2 g o t ht f)
  rw [he, hodgeLaplacianTwoFormL2_heatSemigroup]

private theorem smooth_heat_deriv_factor (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup g o a ha (twoFormHeatSemigroupDeriv g o b hb f) =
      -metricHodgeLaplacianTwoForm g o
        (smoothTwoFormHeatSemigroup g o (a + b) (by positivity) f) := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL2, map_neg, smooth_heat_laplacian_toL2, neg_neg]
  exact (heat_deriv_add g o a b ha.le hb f).symm

/-- At every positive time the smooth heat flow solves the geometric Hodge heat
 equation at each point, for arbitrary alternating L² initial data. The function
 is extended by zero outside positive times solely to state the ordinary real
 derivative; the asserted derivative is at a strictly positive time. -/
theorem hasDerivAt_smoothTwoFormHeatSemigroup (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) (x : M) :
    HasDerivAt (fun s => if hs : 0 < s then
        smoothTwoFormHeatSemigroup g o s hs f x else 0)
      (-(metricHodgeLaplacianTwoForm g o (smoothTwoFormHeatSemigroup g o t ht f)) x) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hb : 0 < t - a := by dsimp [a]; linarith
  have hd := (heat_deriv g o hb f).scomp t ((hasDerivAt_id t).sub_const a)
  have hpoint := (twoFormHeatEvaluation g o a ha x).hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun s => if hs : 0 < s then smoothTwoFormHeatSemigroup g o s hs f x else 0)
      =ᶠ[nhds t] (fun s => twoFormHeatEvaluation g o a ha x
        (twoFormHeatSemigroup g o (s - a) f)) := by
    filter_upwards [eventually_gt_nhds (show a < t by linarith)] with s hs
    rw [dite_eq_left (lt_trans ha hs), twoFormHeatEvaluation_apply]
    have hh := smoothTwoFormHeatSemigroup_apply_add g o a (s - a) ha (by linarith) f
    have hab : a + (s - a) = s := by ring
    simpa only [hab] using congrArg (fun α : DifferentialForm I M 2 => α x) hh
  have hv : twoFormHeatEvaluation g o a ha x
      (twoFormHeatSemigroupDeriv g o (t - a) hb f) =
        -(metricHodgeLaplacianTwoForm g o (smoothTwoFormHeatSemigroup g o t ht f)) x := by
    rw [twoFormHeatEvaluation_apply, smooth_heat_deriv_factor g o a (t - a) ha hb f]
    simp only [show a + (t - a) = t by ring, DifferentialForm.neg_apply]
    exact neg_one_smul ℝ
      ((metricHodgeLaplacianTwoForm g o (smoothTwoFormHeatSemigroup g o t ht f)) x)
  simpa only [one_smul, hv] using hpoint.congr_of_eventuallyEq he

end IndexTheory.Analysis
