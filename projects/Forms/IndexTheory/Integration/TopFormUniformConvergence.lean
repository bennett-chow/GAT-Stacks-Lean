import IndexTheory.Integration.TopFormIntegral
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Topology.Manifold.SphereOrientation

/-! # Compact top-form integration under uniform unit-vector control -/
noncomputable section
open Manifold Module Set Filter MeasureTheory Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory

section Compact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {n : ℕ} {A : Type*} {l : Filter A}

/-- Uniform convergence on all metric-unit tangent tuples implies convergence
of top-form integrals on a compact oriented manifold. The parameter filter is arbitrary. -/
theorem tendsto_integralTopForm_of_uniform_eval
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : A → DifferentialForm I M n) (β : DifferentialForm I M n)
    (h : ∀ ε > 0, ∀ᶠ a in l, ∀ x : M, ∀ v : Fin n → TangentSpace I x,
      (∀ i, g.inner x (v i) (v i) ≤ 1) → |α a x v - β x v| < ε) :
    Tendsto (fun a => integralTopForm g o (α a)) l (𝓝 (integralTopForm g o β)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let C := μ.real univ
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hn : 0 < n := o.dimension_eq ▸ Module.finrank_pos (R := ℝ) (M := E)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [h δ hδ] with a ha
  have hbound (x : M) :
      |topFormDensity g o (α a) x - topFormDensity g o β x| ≤ δ := by
    obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis g o x hn
    have hvol := metricVolumeFormAt_apply_basis g o x b hb hbo
    rw [topFormDensity_apply_eq_div g o (α a) x b,
      topFormDensity_apply_eq_div g o β x b, hvol, div_one, div_one]
    apply (ha x b ?_).le
    intro i
    rw [hb i i]
    simp
  have hbnd : ‖∫ x, (topFormDensity g o (α a) x - topFormDensity g o β x) ∂μ‖ ≤ δ * C :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hbound x)
  rw [Real.dist_eq]
  unfold integralTopForm
  rw [← integral_sub (integrable_topFormDensity g o (α a)) (integrable_topFormDensity g o β)]
  change |∫ x, (topFormDensity g o (α a) x - topFormDensity g o β x) ∂μ| < ε
  calc
    _ ≤ δ * C := hbnd
    _ < δ * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one C) hδ
    _ = ε := div_mul_cancel₀ ε (by positivity)

end Compact

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- On the unit three-sphere, ambient Euclidean control of all tangent triples
suffices, and the integral may be computed with any auxiliary smooth metric. -/
theorem tendsto_integralTopForm_sphere_of_uniform_ambient_eval
    {A : Type*} {l : Filter A}
    (q : SmoothRiemannianMetric (𝓡 3) S3)
    (α : A → DifferentialForm (𝓡 3) S3 3) (β : DifferentialForm (𝓡 3) S3 3)
    (h : ∀ ε > 0, ∀ᶠ a in l, ∀ x : S3, ∀ v : Fin 3 → TangentSpace (𝓡 3) x,
      (∀ i, ‖mfderiv (𝓡 3) (𝓡 4) (Subtype.val : S3 → E4) x (v i)‖ ≤ 1) →
        |α a x v - β x v| < ε) :
    Tendsto (fun a => integralTopForm q (sphereOrientation 3 (by decide)) (α a)) l
      (𝓝 (integralTopForm q (sphereOrientation 3 (by decide)) β)) := by
  let g := roundMetric (E := E4) (n := 3)
  have ht := tendsto_integralTopForm_of_uniform_eval (l := l) g (sphereOrientation 3 (by decide)) α β ?_
  · simpa only [integralTopForm_changeMetric g _ q] using ht
  intro ε hε
  filter_upwards [h ε hε] with a ha
  intro x v hv
  apply ha x v
  intro i
  have hi := hv i
  rw [roundMetric_inner, real_inner_self_eq_norm_sq] at hi
  change ‖mfderiv (𝓡 3) (𝓡 4) (Subtype.val : S3 → E4) x (v i)‖ ^ 2 ≤ 1 at hi
  nlinarith [norm_nonneg (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : S3 → E4) x (v i))]

end IndexTheory
