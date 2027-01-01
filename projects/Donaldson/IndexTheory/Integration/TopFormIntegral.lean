import IndexTheory.Integration.TopFormDensityAlgebra
import IndexTheory.Integration.MetricVolumeComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integration of top forms

Integrate the proved smooth scalar density against the canonical Riemannian
measure. The change-of-metric identities for the density and the measure show
that this construction is independent of the auxiliary metric. Integrability
on a compact set is a conclusion of smoothness and local finiteness.
-/

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure MeasureTheory Set

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integral of an oriented top form, computed using any smooth Riemannian metric. -/
def integralTopForm (α : DifferentialForm I M n) : ℝ :=
  ∫ x, topFormDensity g o α x ∂riemannianVolumeMeasure (I := I) (M := M) g

/-- Integral over a subset of the oriented manifold. -/
def integralTopFormOn (α : DifferentialForm I M n) (s : Set M) : ℝ :=
  ∫ x in s, topFormDensity g o α x ∂riemannianVolumeMeasure (I := I) (M := M) g

@[simp]
theorem integralTopFormOn_univ (α : DifferentialForm I M n) :
    integralTopFormOn g o α univ = integralTopForm g o α := by
  simp [integralTopFormOn, integralTopForm]

/-- The metric used to compute a top-form integral does not affect its value. -/
theorem integralTopForm_changeMetric (h : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M n) :
    integralTopForm h o α = integralTopForm g o α := by
  unfold integralTopForm
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => (topFormDensity_changeMetric g h o α x).symm

/-- Integrability, as well as the integral value, is independent of the metric. -/
theorem integrable_topFormDensity_changeMetric (h : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M n) :
    Integrable (topFormDensity h o α) (riemannianVolumeMeasure (I := I) (M := M) h) ↔
      Integrable (topFormDensity g o α) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [riemannianVolumeMeasure_eq_withDensity g h]
  have hρ : Measurable (fun x : M => ENNReal.ofReal (riemannianVolumeDensity g h x)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff g h).continuous.measurable
  refine (integrable_withDensity_iff_integrable_smul'
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (g := (topFormDensity h o α : M → ℝ)) hρ
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).trans ?_
  apply integrable_congr
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (riemannianVolumeDensity_pos g h x).le]
  exact (topFormDensity_changeMetric g h o α x).symm

theorem integralTopFormOn_changeMetric (h : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M n) {s : Set M} (hs : MeasurableSet s) :
    integralTopFormOn h o α s = integralTopFormOn g o α s := by
  unfold integralTopFormOn
  calc
    (∫ x in s, topFormDensity h o α x ∂riemannianVolumeMeasure (I := I) (M := M) h) =
        ∫ x, s.indicator (topFormDensity h o α) x ∂riemannianVolumeMeasure (I := I) (M := M) h :=
      (integral_indicator hs).symm
    _ = ∫ x, riemannianVolumeDensity g h x • s.indicator (topFormDensity h o α) x
        ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g h _
    _ = ∫ x, s.indicator (topFormDensity g o α) x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ s
      · simp only [indicator_of_mem hx, smul_eq_mul]
        exact (topFormDensity_changeMetric g h o α x).symm
      · simp [hx]
    _ = ∫ x in s, topFormDensity g o α x ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_indicator hs

@[simp]
theorem integralTopForm_zero :
    integralTopForm g o (0 : DifferentialForm I M n) = 0 := by
  simp [integralTopForm]

theorem integralTopForm_add (α β : DifferentialForm I M n)
    (hα : Integrable (topFormDensity g o α) (riemannianVolumeMeasure (I := I) (M := M) g))
    (hβ : Integrable (topFormDensity g o β) (riemannianVolumeMeasure (I := I) (M := M) g)) :
    integralTopForm g o (α + β) = integralTopForm g o α + integralTopForm g o β := by
  simp only [integralTopForm, topFormDensity_add]
  exact integral_add hα hβ

@[simp]
theorem integralTopForm_smul (r : ℝ) (α : DifferentialForm I M n) :
    integralTopForm g o (r • α) = r * integralTopForm g o α := by
  simp [integralTopForm, integral_const_mul]

@[simp]
theorem integralTopForm_neg (α : DifferentialForm I M n) :
    integralTopForm g o (-α) = -integralTopForm g o α := by
  simp [integralTopForm, integral_neg]

/-- Reversing orientation reverses the top-form integral. -/
@[simp]
theorem integralTopForm_opposite (α : DifferentialForm I M n) :
    integralTopForm g o.opposite α = -integralTopForm g o α := by
  simp [integralTopForm, integral_neg]

@[simp]
theorem integralTopFormOn_opposite (α : DifferentialForm I M n) (s : Set M) :
    integralTopFormOn g o.opposite α s = -integralTopFormOn g o α s := by
  simp [integralTopFormOn, integral_neg]

/-- Additivity on a finite disjoint measurable decomposition. -/
theorem integralTopFormOn_biUnion_finset {ι : Type*} (t : Finset ι)
    (α : DifferentialForm I M n) (s : ι → Set M)
    (hmeas : ∀ i ∈ t, MeasurableSet (s i))
    (hdisj : (↑t : Set ι).PairwiseDisjoint s)
    (hint : ∀ i ∈ t, IntegrableOn (topFormDensity g o α) (s i)
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    integralTopFormOn g o α (⋃ i ∈ t, s i) = ∑ i ∈ t, integralTopFormOn g o α (s i) := by
  exact integral_biUnion_finset t hmeas hdisj hint

/-- Every smooth top form is integrable over each compact subset. -/
theorem integrableOn_topFormDensity_of_isCompact (α : DifferentialForm I M n)
    {K : Set M} (hK : IsCompact K) :
    IntegrableOn (topFormDensity g o α) K (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (topFormDensity g o α).property.continuous.continuousOn.integrableOn_compact hK

theorem integrable_topFormDensity [CompactSpace M] (α : DifferentialForm I M n) :
    Integrable (topFormDensity g o α) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  simpa using integrableOn_topFormDensity_of_isCompact g o α isCompact_univ

/-- On compact manifolds, no separate integrability assumptions are needed. -/
theorem integralTopForm_add_of_compactSpace [CompactSpace M]
    (α β : DifferentialForm I M n) :
    integralTopForm g o (α + β) = integralTopForm g o α + integralTopForm g o β :=
  integralTopForm_add g o α β (integrable_topFormDensity g o α)
    (integrable_topFormDensity g o β)

end IndexTheory
