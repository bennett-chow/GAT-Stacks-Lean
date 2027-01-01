/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Curvature.RicciUniformPerturbation
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Ricci pinching on the actual embeddings of a regular slice comparison -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
  [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D]
  {g : SmoothRiemannianMetric (𝓡 d) D} {p : D}
  {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable {μ : ℕ → Measure N} {m : Set D → ℝ}
  (A : RegularSliceComparison g p G μ m)

/-- A relative error bound for the Ricci tensor on the whole compact test set,
in the metric of the source of the prescribed chart. -/
theorem RegularSliceComparison.eventually_ricci_error_on_compact
    (K : Set A.domain) (compact : IsCompact K) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ v : TangentSpace (𝓡 d) x,
      |ricciTensor (G (A.seq i)) (A.embed i x) (mfderiv (𝓡 d) 𝓘(ℝ, E) (A.embed i) x v)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (A.embed i) x v) - ricciTensor g x.val v v| ≤
        ε * g.inner x.val v v := by
  let : SigmaCompactSpace A.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen (𝓡 d) A.domain.isOpen)
  let δ := min (1/2 : ℝ) (ε / (240 * d + 1))
  have positive : 0 < δ := by dsimp [δ]; positivity
  have budget : 240 * (d : ℝ) * δ ≤ ε := by
    have hb := (le_div_iff₀ (by positivity : 0 < 240 * (d : ℝ) + 1)).mp
      (min_le_right _ _ : δ ≤ ε / (240 * d + 1))
    nlinarith [positive.le]
  obtain ⟨n, small⟩ := A.metric K compact 2 δ positive
  filter_upwards [eventually_ge_atTop n] with i hi
  intro x hx v
  let h := localPullMetric (G (A.seq i)) (A.embed i) (A.localDiffeo i)
  let base := g.restrictOpen A.domain
  have err := abs_ricci_difference_bound_of_small_metric_derivatives h base x δ
    (min_le_left _ _) (fun a ha => (derivNorm_le_sup compact ha h base base hx).trans
      (small i hi).le) v v
  rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg base x v)] at err
  simp only [h, base, finrank_euclideanSpace_fin, ricciTensor_localPullMetric,
    Curvature.ricciTensor_restrictOpen, mfderiv_subtype_val_apply,
    SmoothRiemannianMetric.restrictOpen_inner] at err
  exact err.trans (mul_le_mul_of_nonneg_right budget (metric_inner_self_nonneg g x.val v))

/-- At sufficiently late indices the closed metric has Ricci bounded below by
minus any prescribed multiple of itself on the image of the source compact. -/
theorem RegularSliceComparison.eventually_closed_row_ricci_lower_on_image
    (K : Set A.domain) (compact : IsCompact K)
    (nonneg : ∀ x ∈ K, ∀ v : TangentSpace (𝓡 d) x.val, 0 ≤ ricciTensor g x.val v v)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, ∀ q ∈ A.embed i '' K, ∀ w : TangentSpace 𝓘(ℝ, E) q,
      -ε * (G (A.seq i)).inner q w w ≤ ricciTensor (G (A.seq i)) q w w := by
  filter_upwards [A.eventually_ricci_error_on_compact K compact (half_pos pos),
    (A.metric K compact 0).eventually_quadratic_bounds compact
      (by norm_num : (0 : ℝ) < 1/2)] with i err metric
  rintro _ ⟨x,hx,rfl⟩ w
  let L := (A.localDiffeo i).mfderivToContinuousLinearEquiv (by simp) x
  let v := L.symm w
  have hv : mfderiv (𝓡 d) 𝓘(ℝ, E) (A.embed i) x v = w := by
    rw [← (A.localDiffeo i).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact L.apply_symm_apply w
  have h := (abs_le.mp (err x hx v)).1
  have lo := (metric x hx v).1
  rw [localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner] at lo
  rw [hv] at h lo
  linarith [mul_le_mul_of_nonneg_left lo pos.le, nonneg x hx v]

/-- Vanishing lower pinching on the closed rows at this chart point implies
nonnegative Ricci curvature at the corresponding point of the limiting metric. -/
theorem RegularSliceComparison.ricci_nonnegative_of_closed_row_pinching
    (x : A.domain) (lower : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
      ∀ w : TangentSpace 𝓘(ℝ, E) (A.embed i x), -ε * (G (A.seq i)).inner (A.embed i x) w w ≤
        ricciTensor (G (A.seq i)) (A.embed i x) w w)
    (v : TangentSpace (𝓡 d) x.val) : 0 ≤ ricciTensor g x.val v v := by
  by_contra! neg
  let a := g.inner x.val v v
  have ha : 0 ≤ a := metric_inner_self_nonneg g x.val v
  let ε := -ricciTensor g x.val v v / (4 * (a + 1))
  have pos : 0 < ε := div_pos (neg_pos.mpr neg) (by positivity)
  have eq : ε * (4 * (a + 1)) = -ricciTensor g x.val v v :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨i, bound, err, metric⟩ := ((lower ε pos).and
    ((A.eventually_ricci_error_on_compact {x} isCompact_singleton pos).and
    ((A.metric {x} isCompact_singleton 0).eventually_quadratic_bounds isCompact_singleton
      (by norm_num : (0 : ℝ) < 1)))).exists
  have h := (abs_le.mp (err x (mem_singleton x) v)).2
  have hi := (metric x (mem_singleton x) v).2
  rw [localPullMetric_inner (G (A.seq i)) (A.embed i) (A.localDiffeo i) x v v,
    SmoothRiemannianMetric.restrictOpen_inner] at hi
  have lo := bound (mfderiv (𝓡 d) 𝓘(ℝ, E) (A.embed i) x v)
  change _ ≤ (1 + 1) * a at hi
  change _ ≤ ε * a at h
  nlinarith [mul_le_mul_of_nonneg_left hi pos.le, mul_nonneg pos.le ha]

end RicciFlow.VolumeDichotomy
