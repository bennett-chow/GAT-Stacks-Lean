/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicLimitProduct
import CheegerColdingNaber.Topology.MetricSpace.PointedCoordinateCompactness
import CheegerColdingNaber.Geometry.Metric.OriginalHarmonicProduct
import CheegerColdingNaber.Topology.MetricSpace.CoordinateProductLimitFromBallMaps

/-! Original harmonic errors on every fixed ball yield the specified limit product. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric WithLp
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original centered harmonic data on each fixed ball construct both an actual
limiting coordinate and a global product on a prescribed proper metric limit.
The approximation maps carry the original source functions into that coordinate. -/
theorem exists_original_harmonic_coordinate_product_subseq
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (u : ∀ i, M i → ℝ)
    (hu0 : ∀ i, u i (o i) = 0)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ (R : ℝ), 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ContMDiffOn I 𝓘(ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) R) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) R,
        laplacian (LeviCivita (g i)) (g i) (u i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) R,
        Real.sqrt ((g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)) ≤ 1 + δ) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) ∧
      (∫ x in riemannianBallOf (g i) (o i) R,
        ((g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) - 1) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        δ ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R) ∧
      (∫ x, normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ δ ^ 2) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → ℝ,
      LipschitzWith 1 v ∧ v p = 0 ∧
      (letI : ∀ i, TopologicalSpace.MetrizableSpace (M (φ i)) :=
         fun i => Manifold.metrizableSpace I (M (φ i))
       letI : ∀ i, PseudoMetricSpace (M (φ i)) := fun i => (g (φ i)).toPseudoMetricSpace
       TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i))
         (fun i => o (φ i)) p (fun i => u (φ i)) v) ∧
      ∃ (Y : Type) (dY : MetricSpace Y),
        letI := dY
        ∃ (_ : ProperSpace Y) (b : Y) (F : Z ≃ᵢ WithLp 2 (ℝ × Y)),
          F p = toLp 2 (0, b) ∧ ∀ z, (F z).fst = v z := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hdata
  have hLip : ∀ R : ℝ, 0 < R → ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ i in atTop, LipschitzOnWith K (u i) (ball (o i) R) := by
    intro R hR K hK
    have hδ : 0 < (K : ℝ) - 1 := by
      have hk : (1 : ℝ) < K := by exact_mod_cast hK
      linarith
    filter_upwards [hdata (4 * R) (by positivity) ((K : ℝ) - 1) hδ] with i hi
    obtain ⟨hf, _, hgrad, _, _, _⟩ := hi
    have hgrad' : ∀ x ∈ riemannianBallOf (g i) (o i) (4 * R),
        Real.sqrt ((g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)) ≤ K := by
      intro x hx
      have hh := hgrad x hx
      linarith
    have hclosed {x : M i} (hx : x ∈ ball (o i) R) :
        x ∈ riemannianClosedBallOf (g i) (o i) R := by
      change riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal R
      rw [← ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top (g i) (o i) x)
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hR.le]
      change dist (o i) x ≤ R
      have hh : dist x (o i) < R := hx
      rw [dist_comm]
      exact hh.le
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound (g i) (hg i) (o i)
      hR.le (show 3 * R < 4 * R by linarith) (hf.of_le (by simp)) hgrad'
      (hclosed hx) (hclosed hy)
    have hh' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (riemannianEDistOf_ne_top (g i) x y) ENNReal.coe_ne_top) hh
    simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hh'
    change |u i y - u i x| ≤ dist x y * (K : ℝ) at hh'
    simpa only [Real.dist_eq, abs_sub_comm, mul_comm] using hh'
  obtain ⟨φ, hφ, v, hv, hv0, hcoord⟩ :=
    TendstoPointedGromovHausdorff.exists_coordinate_subseq M o p hlim u hu0 hLip
  refine ⟨φ, hφ, v, hv, hv0, hcoord, ?_⟩
  apply exists_original_harmonic_limit_product (fun i => M (φ i)) (fun i => g (φ i))
    (fun i => hg (φ i)) (fun i => o (φ i)) hn (fun i => u (φ i))
    (fun i => hu0 (φ i)) p v hv hcoord
  intro R hR δ hδ
  exact hφ.tendsto_atTop.eventually (hdata R hR δ hδ)
end DifferentialGeometry
