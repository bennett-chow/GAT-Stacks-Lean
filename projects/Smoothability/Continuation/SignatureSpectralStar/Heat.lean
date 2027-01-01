import Continuation.SignatureSpectralStar.Resolvent
import Continuation.SignatureHodgeDuhamel.Evolution

/-! The actual L² star commutes with Hodge heat for every nonnegative time. -/
noncomputable section
open DifferentialGeometry Set
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- Geometric star preserves the natural domain and intertwines the unshifted Hodge action. -/
theorem hodgeLaplacianTwoFormL2_star (u : (hodgeLaplacianTwoFormL2 g).domain) :
    ∃ h : metricHodgeStarTwoFormL2 g o u.val ∈ (hodgeLaplacianTwoFormL2 g).domain,
      hodgeLaplacianTwoFormL2 g ⟨metricHodgeStarTwoFormL2 g o u.val, h⟩ =
        metricHodgeStarTwoFormL2 g o (hodgeLaplacianTwoFormL2 g u) := by
  have h := (hodgeLaplacianTwoFormL2_graph_star_iff g o u.val (hodgeLaplacianTwoFormL2 g u)).mpr
    ((hodgeLaplacianTwoFormL2 g).mem_graph_iff.mpr ⟨u, rfl, rfl⟩)
  obtain ⟨v, hv, he⟩ := (hodgeLaplacianTwoFormL2 g).mem_graph_iff.mp h
  change v.val = metricHodgeStarTwoFormL2 g o u.val at hv
  have hd := hv ▸ v.property
  refine ⟨hd, ?_⟩
  exact (congrArg (hodgeLaplacianTwoFormL2 g) (Subtype.ext hv.symm)).trans he

/-- Star commutes with the heat semigroup on all native L² data, by the weak energy symmetry
and uniqueness of the actual strong heat evolution. -/
theorem metricHodgeStarL2_heatSemigroup (t : ℝ) (ht : 0 ≤ t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t f) =
      twoFormHeatSemigroup g o t (metricHodgeStarTwoFormL2 g o f) := by
  let S := (metricHodgeStarTwoFormL2 g o).toContinuousLinearEquiv.toContinuousLinearMap
  let u := fun s : ℝ => S (twoFormHeatSemigroup g o s f)
  have hu : ContinuousOn u (Icc 0 t) :=
    S.continuous.comp_continuousOn
      (((twoFormHeatSemigroup g o).continuousOn_apply f).mono Icc_subset_Ici_self)
  have hA (s : ℝ) (hs : s ∈ Ioo 0 t) := hodgeLaplacianTwoFormL2_star g o
    ⟨twoFormHeatSemigroup g o s f,
      twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o hs.1 f⟩
  have h := eq_twoFormHeatSemigroup_add_integral_of_hasDerivAt g o (u := u) (F := fun _ => 0)
    ht hu continuousOn_const (fun s hs => (hA s hs).choose) (by
      intro s hs
      rw [add_zero]
      have he : hodgeLaplacianTwoFormL2 g ⟨u s, (hA s hs).choose⟩ =
          S (hodgeLaplacianTwoFormL2 g
            ⟨twoFormHeatSemigroup g o s f,
              twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o hs.1 f⟩) :=
        (hA s hs).choose_spec
      rw [he]
      have hd := S.hasFDerivAt.comp_hasDerivAt s (twoFormHeatSemigroup_hasDerivAt g o hs.1 f)
      simpa only [Function.comp_def, map_neg] using! hd)
  have h₀ : u 0 = S f := by
    dsimp only [u]
    rw [(twoFormHeatSemigroup g o).apply_zero]
    rfl
  change u t = twoFormHeatSemigroup g o t (S f)
  simpa only [h₀, map_zero, intervalIntegral.integral_zero, add_zero] using h

end IndexTheory.Analysis
