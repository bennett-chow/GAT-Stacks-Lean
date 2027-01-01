import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.StandardEntries

/-! The exact sum of the two Cartesian suprema in (2.10) survives chart convergence. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (p i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

/-- The Cartesian coordinate entries of the genuine limiting bilinear metric. -/
def standardMetricEntry (G : C(coordinateBall n r, MetricCoefficients n)) (i j : Fin n)
    (x : Euc n) : ℝ :=
  parameterForm G x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The identical chart tolerance passes to the limit, with independent suprema
for the coefficient error and the first derivative on the whole open chart ball. -/
theorem IsHolderChartLimit.standard_metric_bound (H : IsHolderChartLimit h σ G) (i j k : Fin n) :
    uniformNormOn (ball 0 r) (fun z => standardMetricEntry G i j z - if i = j then 1 else 0) +
      ENNReal.ofReal r * uniformNormOn (ball 0 r)
        (fun z => fderiv ℝ (standardMetricEntry G i j) z (EuclideanSpace.single k 1)) ≤
      ENNReal.ofReal (1 / 1000) := by
  let e (l : Fin n) := EuclideanSpace.single l (1 : ℝ)
  let D : ℝ := if i = j then 1 else 0
  let f (s : ℕ) := coefficient (g (σ s)) (φ (σ s)) i j
  let F := standardMetricEntry G i j
  have hr := (h 0).chart.radius_pos
  let : Nonempty (ball (0 : Euc n) r) := ⟨⟨0, mem_ball_self hr⟩⟩
  unfold uniformNormOn
  rw [ENNReal.mul_iSup]
  apply ENNReal.iSup_add_iSup_le
  intro x y
  have ha : Tendsto (fun s => f s x.val) atTop (𝓝 (F x.val)) := by
    let z : coordinateBall n r := ⟨x.val, x.property⟩
    have ht := (H.locallyUniform {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have he := ((continuous_id (X := MetricCoefficients n)).clm_apply (continuous_const (y := e i))
      |>.clm_apply (continuous_const (y := e j))).continuousAt.tendsto.comp ht
    change Tendsto (fun s => pullbackMetricCoefficients (g (σ s)) (φ (σ s)) x.val (e i) (e j))
      atTop (𝓝 (parameterForm G x.val (e i) (e j)))
    rw [show parameterForm G x.val = G z by simp [parameterForm, z, x.property]]
    exact he
  have hd := H.tendsto_metric_firstJet_at y.property (e i) (e j) (e k)
  change Tendsto (fun s => fderiv ℝ (f s) y.val (e k)) atTop
    (𝓝 (fderiv ℝ F y.val (e k))) at hd
  have heq (a b : ℝ) : ENNReal.ofReal (|a| + r * |b|) =
      ENNReal.ofReal |a| + ENNReal.ofReal r * ENNReal.ofReal |b| := by
    rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hr.le (abs_nonneg _)),
      ENNReal.ofReal_mul hr.le]
  have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((ha.sub_const D).abs).add (hd.abs.const_mul r))
  simp only [Function.comp_def, heq] at hc
  apply le_of_tendsto hc
  apply Eventually.of_forall
  intro s
  apply le_trans _ ((h (σ s)).chart.metric_bound i j k)
  exact add_le_add (le_iSup_of_le x le_rfl)
    (mul_le_mul' le_rfl (le_iSup_of_le y le_rfl))

end DifferentialGeometry.HarmonicRadius
