/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OuterTangentChartBallVolume
import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality

/-! # Uniform volume comparison for moving centers in a four-dimensional source chart -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D]
  [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩
private local instance (U : Opens D) : MeasurableSpace U := borel U
private local instance (U : Opens D) : BorelSpace U := ⟨rfl⟩

/-- One tail of the prescribed closed rows works for all centers and radii with
twice their ball contained in the same chart compact. The volume factor is independent
of the compact set, radius, center, and choice of regular comparison. -/
theorem RegularSliceComparison.eventually_source_ball_volume_le_closed_row_ball
    {g : SmoothRiemannianMetric (𝓡 4) D} {p : D} {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {μ : ℕ → Measure N} {m : Set D → ℝ} (A : RegularSliceComparison g p G μ m)
    (K : Set A.domain) (compact : IsCompact K) :
    ∀ᶠ i in atTop, ∀ (y : A.domain) (r : ℝ), 0 < r →
      riemannianClosedBallOf g y.val (2*r) ⊆ Subtype.val '' K →
      riemannianVolumeMeasure (𝓡 4) D g (riemannianBallOf g y.val r) ≤
        4 * riemannianVolumeMeasure 𝓘(ℝ, E) N (G (A.seq i))
          (riemannianBallOf (G (A.seq i)) (A.embed i y) (3*r)) := by
  let : SigmaCompactSpace A.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen (𝓡 4) A.domain.isOpen)
  filter_upwards [(A.metric K compact 0).eventually_quadratic_bounds compact
    (by norm_num : (0 : ℝ) < 1/2)] with i bounds
  intro y r pos inside
  let small := riemannianClosedBallOf g y.val r
  let C := (Subtype.val : A.domain → D) ⁻¹' small
  have larger : small ⊆ riemannianClosedBallOf g y.val (2*r) :=
    fun _ h => h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have within := inside.trans (image_subset_iff.mpr fun x _ => x.property)
  have pre (x : A.domain) (hx : x.val ∈ riemannianClosedBallOf g y.val (2*r)) : x ∈ K := by
    obtain ⟨u,hu,eq⟩ := inside hx
    exact Subtype.val_injective eq ▸ hu
  have meas : MeasurableSet small := (isClosed_riemannianClosedBallOf g y.val r).measurableSet
  have cm : MeasurableSet C := continuous_subtype_val.measurable meas
  let h := localPullMetric (G (A.seq i)) (A.embed i) (A.localDiffeo i)
  have vol := riemannianVolumeMeasure_apply_le_of_inner_le_on h (g.restrictOpen A.domain) cm
    (by norm_num : (0 : ℝ) < 2) (fun x hx v => by
      have low := (bounds x (pre x (larger hx)) v).1
      change _ ≤ 2 * (localPullMetric _ _ _).inner x v v
      linarith)
  have image := riemannianVolumeMeasure_image_eq_of_injective_local_isometry h (G (A.seq i))
    (A.embed i) (A.localDiffeo i) (A.injective i)
    (fun x v w => localPullMetric_inner _ _ _ x v w) cm
  have source := riemannianVolumeMeasure_restrictOpen_preimage_of_subset g A.domain meas
    (larger.trans within)
  change riemannianVolumeMeasure (𝓡 4) A.domain (g.restrictOpen A.domain) C = _ at source
  rw [source, image, finrank_euclideanSpace_fin] at vol
  norm_num at vol
  have capture := image_closedBall_subset_ball_of_metric_upper_on_opens (G (A.seq i)) g A.domain
    (A.embed i) (A.localDiffeo i) (A.injective i) y pos (by linarith : r < 2*r)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) within (by
      intro x hx v
      have hi := (bounds x (pre x hx) v).2
      rw [localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner] at hi
      linarith [metric_inner_self_nonneg g x.val v])
  have included : riemannianBallOf g y.val r ⊆ small := by
    intro x hx
    exact le_of_lt (show riemannianEDistOf g y.val x < ENNReal.ofReal r from hx)
  exact (measure_mono included).trans (vol.trans (mul_le_mul' le_rfl (measure_mono capture)))

end RicciFlow.VolumeDichotomy
