import Continuation.SignatureChartTransport.Existence
import Continuation.SignatureNormalChart.All

/-! The original chosen radial parallel section and its original fixed-chart ODE. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

lemma radialCurve_domain_isOpen (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    IsOpen {s : ℝ | @norm E _ (s • v) < expMapC2Radius (I := I) g p} := by
  let w : E := v
  change IsOpen {s : ℝ | ‖s • w‖ < expMapC2Radius (I := I) g p}
  exact isOpen_Iio.preimage (continuous_norm.comp (continuous_id.smul continuous_const))

private theorem radialParallelTransportData (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) :
    ∃ V : ∀ t, TangentSpace I (expMap (I := I) g p (t • v)),
      V 0 = η₀ ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 2, DifferentiableAt ℝ
        (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v)) V t) t) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 2,
        covDerivAlong (I := I) g (fun s : ℝ => expMap (I := I) g p (s • v)) V t = 0) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 2,
        HasDerivWithinAt (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v)) V 0)
          (- chartChristoffelContraction (I := I) g p
              (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v))) t)
              (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v)) V 0 t)
              (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v)) t))
          (Set.Icc (-1 : ℝ) 2) t) :=
  exists_parallel_transport_on_Ioo_contMDiffOn (I := I) g p
    (fun s : ℝ => expMap (I := I) g p (s • v)) (N := 2) le_rfl
    (radialCurve_domain_isOpen (I := I) g p v)
    (radialCurve_contMDiffOn_two (I := I) g p v)
    (by norm_num : (-1 : ℝ) < 2) (t₀ := 0) ⟨by norm_num, by norm_num⟩
    (fun t ht => norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hv ht)
    (fun t ht => radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hv ht)
    (by simpa using (radialCurve_zero (I := I) g p v).symm) η₀

noncomputable def radialParallelTransportSection (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : @norm E _ v < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) : ∀ t : ℝ, TangentSpace I (expMap (I := I) g p (t • v)) :=
  Classical.choose (radialParallelTransportData (I := I) g p hv η₀)

theorem radialParallelTransportSection_initial (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) :
    radialParallelTransportSection (I := I) g p hv η₀ 0 = η₀ :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).1

theorem radialParallelTransportSection_differentiableAt (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : @norm E _ v < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v))
        (radialParallelTransportSection (I := I) g p hv η₀) t) t :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).2.1 t ht

theorem radialParallelTransportSection_covDerivAlong (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : @norm E _ v < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    covDerivAlong (I := I) g (fun s : ℝ => expMap (I := I) g p (s • v))
      (radialParallelTransportSection (I := I) g p hv η₀) t = 0 :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).2.2.1 t ht

theorem radialParallelTransportSection_ode (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 2) :
    HasDerivWithinAt
      (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v))
        (radialParallelTransportSection (I := I) g p hv η₀) 0)
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v))) t)
          (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v))
            (radialParallelTransportSection (I := I) g p hv η₀) 0 t)
          (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v)) t))
      (Set.Icc (-1 : ℝ) 2) t :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).2.2.2 t ht

end DifferentialGeometry.Geometry.Riemannian.Variation
