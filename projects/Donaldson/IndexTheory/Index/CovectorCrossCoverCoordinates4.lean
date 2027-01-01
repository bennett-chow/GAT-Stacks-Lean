import IndexTheory.Index.MetricCoframeJoin4
import IndexTheory.Index.TransportedH4Piece
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.CovectorCrossCoverCoordinates4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent CoulombPrincipalSymbol4
  CovectorChartZeroExtension4 CovectorCoordinateNorm4 MetricCoframeJoin4
  Spin4.VariationWeitzenbock4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι κ : Type*}
  (S : MetricCoframeCover g ι) (T : MetricCoframeCover g κ)

/-- The actual zero extension at a genuine base-chart image. -/
theorem chartZeroVector_at_image (a b x : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 S.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (hx : x ∈ (chartAt H a).source) :
    chartZeroVector S a b ρ hb α (toEuclidean (extChartAt I a x)) =
      coefficientVector S b ρ hb α x := by
  have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hx
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x,(extChartAt I a).map_source hxs,rfl⟩
  exact (pushed_apply_of_mem I a _ hy).trans (by
    rw [ContinuousLinearEquiv.symm_apply_apply,(extChartAt I a).left_inv hxs])

/-- Exact cross-cover cutoff identity on the original real covector. The joint
index set indexes the matrix only and does not change either section carrier. -/
theorem coefficient_product_transition (b d x : M) (χ ρ : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 S.complexCore.Fiber b).baseSet)
    (hχ : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    coefficientVector T d (χ*ρ) ((tsupport_mul_subset_left).trans hχ) α x =
      χ x • (joined S T).realTransition (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) x
        (coefficientVector S b ρ hρ α x) := by
  rw [coefficientVector_eq_coordinates,coefficientVector_eq_coordinates,
    transition_coordinates]
  ext j
  simp only [PiLp.smul_apply,smul_eq_mul,covectorCoordinates_apply]
  change (χ x * ρ x) * α x _ = χ x * ((ρ • α) x _)
  change (χ x * ρ x) * α x _ = χ x * (ρ x * α x _)
  exact mul_assoc _ _ _

/-- The same exact matrix action after the two actual base charts. -/
theorem chart_product_transition (a b c d x : M) (χ ρ : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 S.complexCore.Fiber b).baseSet)
    (hχ : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M))
    (hxa : x ∈ (chartAt H a).source) (hxc : x ∈ (chartAt H c).source) :
    chartZeroVector T c d (χ*ρ) ((tsupport_mul_subset_left).trans hχ) α
      (toEuclidean (extChartAt I c x)) =
    χ x • (joined S T).realTransition (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) x
      (chartZeroVector S a b ρ hρ α (toEuclidean (extChartAt I a x))) := by
  rw [chartZeroVector_at_image T c d x _ _ α hxc,
    chartZeroVector_at_image S a b x _ _ α hxa]
  exact coefficient_product_transition S T b d x χ ρ hρ hχ α

end IndexTheory.Index.CovectorCrossCoverCoordinates4
#print axioms IndexTheory.Index.CovectorCrossCoverCoordinates4.chart_product_transition
#lint- only unusedArguments simpNF synTaut
