/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.InitialCurvature
import RicciFlow.Geometry.Compactness.Pointed.InitialVolume
import RicciFlow.Geometry.Metric.EuclideanModel
import RicciFlow.Pseudolocality.CurvatureVolume.Statements

/-!
# Initial curvature-volume hypotheses from genuine Euclidean convergence

The hypotheses come from the actual convergence maps. In particular, no
initial curvature or volume estimate is inserted as a surrogate assumption.
The one eventual index controls the entire ambient ball at the chosen radius.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.Metric
open scoped Topology Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality

/-- Any strict volume fraction leaves an inner radius and a multiplicative spatial buffer. -/
theorem exists_inner_radius_volume_fraction (n : ℕ) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ < 1) :
    ∃ A L : ℝ, 0 < A ∧ 1 < L ∧ L * A < r ∧ θ * r ^ n < A ^ n := by
  have hp : 0 < r ^ n := pow_pos hr _
  have he : ∀ᶠ a : ℝ in 𝓝 r, θ * r ^ n < a ^ n :=
    (continuousAt_id.pow n).eventually
      (Ioi_mem_nhds (by change θ * r ^ n < r ^ n; nlinarith))
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨A, hA, hAr⟩ := exists_between (show max l 0 < r from max_lt hlu.1 hr)
  have hA0 : 0 < A := (le_max_right _ _).trans_lt hA
  let L := (1 + r / A) / 2
  have hratio : 1 < r / A := (one_lt_div hA0).mpr hAr
  refine ⟨A, L, hA0, by dsimp [L]; linarith, ?_, hsub ⟨?_, ?_⟩⟩
  · dsimp [L]
    have heq : (1 + r / A) / 2 * A = (A + r) / 2 := by field_simp
    rw [heq]
    linarith
  · exact (le_max_left _ _).trans_lt hA
  · exact hAr.trans hlu.2

/-- The half-volume specialization used for Lu's v0 = omega_n/2. -/
theorem exists_inner_radius_half_volume (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ A L : ℝ, 0 < A ∧ 1 < L ∧ L * A < r ∧ (1 / 2 : ℝ) * r ^ n < A ^ n :=
  exists_inner_radius_volume_fraction n hr (by norm_num)

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

/-- Genuine Euclidean pointed convergence supplies both initial hypotheses
on any fixed positive radius for every fixed positive deficit below one. -/
theorem initialCurvatureVolume_eventually_of_euclidean_convergence_deficit
    [NeZero (Module.finrank ℝ E)]
    (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ i in atTop, InitialCurvatureVolume (X.obj (phi i)).metric
      (X.obj (phi i)).basepoint r δ := by
  have hc : MetricComplete P := hEucl.complete.complete
  have hcurv := pointedCurvature_eventually_small_on_ambient_ball
    C hcanonical hc hEucl.curvature_zero (R := r)
    (eta := 1 / r ^ 2) (by positivity)
  obtain ⟨A, L, hA, hL, hmargin, hpow⟩ := exists_inner_radius_volume_fraction
    (Module.finrank ℝ E) hr (θ := 1 - δ) (by linarith)
  let omega := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)
  have homega : 0 < omega := Metric.measure_ball_pos volume _ (by norm_num)
  have homega_fin : omega ≠ ⊤ := (measure_ball_lt_top (μ := volume)).ne
  have hpow' : ENNReal.ofReal (1 - δ) * ENNReal.ofReal r ^ Module.finrank ℝ E <
      ENNReal.ofReal A ^ Module.finrank ℝ E := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow hA.le,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hA _)).mpr hpow
  have hv : ENNReal.ofReal (1 - δ) * omega *
      ENNReal.ofReal r ^ Module.finrank ℝ E <
      riemannianVolumeMeasure I P.M P.metric (riemannianClosedBallOf P.metric P.basepoint A) := by
    have hm := ENNReal.mul_lt_mul_left homega.ne' homega_fin hpow'
    have hb := hEucl.volume_ball P.basepoint hA
    apply lt_of_lt_of_le _ (measure_mono (show
      riemannianBallOf P.metric P.basepoint A ⊆
        riemannianClosedBallOf P.metric P.basepoint A from fun x hx => by
          change riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal A at hx
          exact hx.le))
    rw [hb]
    simpa only [omega, mul_assoc, mul_comm, mul_left_comm] using hm
  have hvol := Phi.eventually_volume_ball_gt C hcanonical hc hA.le hr hL hmargin hv
  filter_upwards [hcurv, hvol] with i hi hvi
  refine ⟨fun x hx => ?_, hvi.le⟩
  exact (hi x hx).le

/-- The half-volume specialization, retaining its original public interface. -/
theorem initialCurvatureVolume_eventually_of_euclidean_convergence
    [NeZero (Module.finrank ℝ E)]
    (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, InitialCurvatureVolume (X.obj (phi i)).metric
      (X.obj (phi i)).basepoint r (1 / 2) :=
  initialCurvatureVolume_eventually_of_euclidean_convergence_deficit
    Phi C hcanonical hEucl hr (by norm_num) (by norm_num)

end RicciFlow.Pseudolocality
