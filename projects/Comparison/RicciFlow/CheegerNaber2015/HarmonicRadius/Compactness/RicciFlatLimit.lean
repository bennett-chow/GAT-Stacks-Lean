/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.ConnectionLimit
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.WeakRicciPairing

/-! # Weak Ricci-flatness of limits of authentic harmonic-coordinate metrics -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Curvature Tensor0SBundle
  Tensor.Coordinates

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}

def IsWeaklyRicciFlat (G : C(coordinateBall n r, MetricCoefficients n)) : Prop :=
  ∀ V K : Set (Coordinates n), IsOpen V → IsCompact K → V ⊆ K → K ⊆ ball 0 r →
    ∀ i k (ψ : Coordinates n → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      weakRicciPairing (limitConnection G) V i k ψ = 0

theorem IsChart.abs_parameterRicci_le
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y] [IsManifold (𝓡 n) ∞ Y]
    [T2Space Y] {g' : SmoothRiemannianMetric (𝓡 n) Y} {y : Y}
    {p : OpenPartialHomeomorph (Coordinates n) Y} (h : IsChart g' y r p)
    (he : IsUniformlyEllipticOn g' p (ball 0 r) m L) {N : ℝ} (z : coordinateBall n r)
    (hRic : Real.sqrt (normSq0S g' (p z) 2 (metricRicciAt g' (p z))) ≤ N) (i k : ModelIndex n) :
    |parameterRicci h.parameterConnection i k (z : Coordinates n)| ≤
      N * coordinateMetricBound n L := by
  rw [h.parameterRicci_eq]
  have hN := (Real.sqrt_nonneg _).trans hRic
  apply (h.abs_ricci_param_le z hRic _ _).trans
  apply mul_le_mul_of_nonneg_left _ hN
  exact (mul_le_mul (h.basis_length_le he z i) (h.basis_length_le he z k) (Real.sqrt_nonneg _)
    (mul_nonneg he.upper_nonneg (modelBasisBound_pos n).le)).trans_eq (sq _).symm

theorem IsSobolevChartLimit.weaklyRicciFlat
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)} (H : IsSobolevChartLimit h σ G)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g (σ s)) (φ (σ s) z) 2 (metricRicciAt (g (σ s)) (φ (σ s) z))) ≤ e s) :
    IsWeaklyRicciFlat G := by
  intro V K hV hK hVK hKU i k ψ hψ hψc hψs
  have hΓ := H.connection hV hK hVK hKU
  have hconv := tendsto_weakRicciPairing hΓ hψ hψc i k
  apply tendsto_nhds_unique hconv
  let Γ (s : ℕ) := (h (σ s)).chart.parameterConnection
  have hΓs (s a b c) : ContDiffOn ℝ ∞ (Γ s a b c) (ball 0 r) :=
    contDiffOn_parameterChristoffel isOpen_ball
      (fun d l => contDiffOn_parameterScalar ((h (σ s)).chart.contMDiff_metricEntry d l))
      (fun d l => contDiffOn_parameterScalar ((h (σ s)).chart.contMDiff_inverseEntry d l)) a b c
  have hpair (s) := weakRicciPairing_eq_integral isOpen_ball hV hK hVK hKU (hΓs s) hψ hψc hψs i k
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hVK).trans_lt hK.measure_lt_top).ne
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun s => (e s * coordinateMetricBound n L * |B|) * (volume.restrict V).real univ)
  · intro s
    rw [Real.dist_eq, sub_zero, hpair]
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const (μ := volume.restrict V)
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    have hz : x ∈ ball 0 r := hKU (hVK hx)
    have hh := (h (σ s)).chart.abs_parameterRicci_le (h (σ s)).ellipticity ⟨x, hz⟩ (hR s _) i k
    change |ψ x * parameterRicci (Γ s) i k x| ≤ _
    rw [abs_mul, mul_comm]
    exact mul_le_mul hh ((hB x (hVK hx)).trans (le_abs_self _)) (abs_nonneg _)
      (mul_nonneg ((Real.sqrt_nonneg _).trans (hR s ⟨x, hz⟩)) (sq_nonneg _))
  · simpa only [zero_mul] using ((he.mul_const (coordinateMetricBound n L)).mul_const |B|).mul_const
      ((volume.restrict V).real univ)

/-- A sequence of genuine elliptic harmonic charts with shrinking Ricci bound
has a locally strongly W¹,² convergent subsequence whose limit metric satisfies
the distributional Ricci-flat equation. -/
theorem exists_weaklyRicciFlat_chartLimit [NeZero (Module.finrank ℝ (Coordinates n))]
    [∀ i, SigmaCompactSpace (M i)] (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ e s) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)),
      IsSobolevChartLimit h σ G ∧ IsWeaklyRicciFlat G := by
  obtain ⟨B, hB⟩ := he.bddAbove_range
  obtain ⟨σ, G, H⟩ := exists_sobolevChartLimit hr h
    (fun s z => (hR s z).trans (hB (mem_range_self s)))
  exact ⟨σ, G, H, H.weaklyRicciFlat (he.comp H.strictMono.tendsto_atTop) (fun s => hR (σ s))⟩

end DifferentialGeometry.HarmonicRadius
