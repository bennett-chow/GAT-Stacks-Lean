/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConvergenceChartJointFormSmoothProof
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Canonical.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

/-! # Convergence measured against the limit metric at a nearby time

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a)). `MetricTendsto` measures the `C^m` distance between the pulled-back stage metric and
`g_t` with the reference `g_t` itself, the limit metric at the same time `t`. For a jointly
smooth family `g`, near a time `t₀` the references `g_t` and `g_{t₀}` are uniformly comparable
on compacta (`metricDerivNormSupOn_le_of_reference_swap_of_covDerivNorm` with `eps = 1`), so the
convergence is uniform in `t` near `t₀` also measured with the fixed reference `g_{t₀}`.

* `eventually_metricDerivNorm_lt`: `g_s → g_{t₀}` in `C^p` on a compact set as `s → t₀`, in both
  reference conventions.
* `exists_reference_window`: the reference change from `g_s` to `g_{t₀}` costs a fixed factor
  for `s` near `t₀`.
* `exists_window_fixedReference`: time-uniform convergence with the fixed reference `g_{t₀}` on a
  window around `t₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Constant families have jointly smooth chart Gram entries. -/
theorem chartGramOnE_const_joint_contDiffOn (g₀ : SmoothRiemannianMetric I M) (A : Set ℝ)
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartGramOnE g₀ x i j q.2)
      (A ×ˢ (extChartAt I x).target) :=
  (chartGramOnE_contDiffOn g₀ x i j).comp contDiffOn_snd fun _ hq => hq.2

omit [SigmaCompactSpace M] in
/-- **`g_s → g_{t₀}` in `C^p` on a compact set as `s → t₀`**, for a family with jointly smooth
chart Gram entries on `A × e.target`, measured with the reference `g_s` and with `g_{t₀}`. -/
theorem eventually_metricDerivNorm_lt (g : ℝ → SmoothRiemannianMetric I M) {A : Set ℝ}
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ (extChartAt I x).target))
    {t₀ : ℝ} (ht₀ : t₀ ∈ A) {K : Set M} (hK : IsCompact K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[A] t₀, ∀ q ≤ p, ∀ x ∈ K, metricDerivNorm q (g t₀) (g s) (g s) x < ε ∧
      metricDerivNorm q (g s) (g t₀) (g t₀) x < ε := by
  have hc : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE ((fun _ : ℝ => g t₀) q.1) x i j q.2)
      (A ×ˢ (extChartAt I x).target) := fun x i j =>
    chartGramOnE_const_joint_contDiffOn (g t₀) A x i j
  have hloc : ∀ (a b c : ℝ → SmoothRiemannianMetric I M),
      (∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (a q.1) x i j q.2) (A ×ˢ (extChartAt I x).target)) →
      (∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (b q.1) x i j q.2) (A ×ˢ (extChartAt I x).target)) →
      (∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (c q.1) x i j q.2) (A ×ˢ (extChartAt I x).target)) →
      ∀ x ∈ (univ : Set M), ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
        V ⊆ (extChartAt I x).target ∧ ∀ i j : Fin (Module.finrank ℝ E),
          ContDiffOn ℝ ∞ (fun q : ℝ × E => chartGramOnE (a q.1) x i j q.2) (A ×ˢ V) ∧
          ContDiffOn ℝ ∞ (fun q : ℝ × E => chartGramOnE (b q.1) x i j q.2) (A ×ˢ V) ∧
          ContDiffOn ℝ ∞ (fun q : ℝ × E => chartGramOnE (c q.1) x i j q.2) (A ×ˢ V) :=
    fun a b c ha hb hc' x _ => ⟨_, isOpen_extChartAt_target x, mem_extChartAt_target x,
      subset_rfl, fun i j => ⟨ha x i j, hb x i j, hc' x i j⟩⟩
  have hsmall : ∀ (a b c : ℝ → SmoothRiemannianMetric I M),
      (∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (a q.1) x i j q.2) (A ×ˢ (extChartAt I x).target)) →
      (∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (b q.1) x i j q.2) (A ×ˢ (extChartAt I x).target)) →
      (∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (c q.1) x i j q.2) (A ×ˢ (extChartAt I x).target)) →
      a t₀ = b t₀ → ∀ q : ℕ,
        ∀ᶠ s in 𝓝[A] t₀, ∀ x ∈ K, metricDerivNorm q (a s) (b s) (c s) x < ε := by
    intro a b c ha hb hc' hab q
    have hu := metricDerivNorm_tendstoUniformlyOn a b c (hloc a b c ha hb hc') hK
      (subset_univ K) ht₀ q
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu ε hε] with s hs x hx
    have h1 := hs x hx
    rw [hab, metricDerivNorm_self, Real.dist_eq, zero_sub, abs_neg] at h1
    exact (le_abs_self _).trans_lt h1
  have h1 := hsmall (fun _ => g t₀) g g hc hg hg rfl
  have h2 := hsmall g (fun _ => g t₀) (fun _ => g t₀) hg hc hc rfl
  have hall : ∀ᶠ s in 𝓝[A] t₀, ∀ q ∈ Finset.range (p + 1), ∀ x ∈ K,
      metricDerivNorm q (g t₀) (g s) (g s) x < ε ∧
        metricDerivNorm q (g s) (g t₀) (g t₀) x < ε := by
    rw [eventually_all_finset]
    intro q _
    filter_upwards [h1 q, h2 q] with s hs1 hs2 x hx
    exact ⟨hs1 x hx, hs2 x hx⟩
  filter_upwards [hall] with s hs q hq x hx
  exact hs q (Finset.mem_range.2 (Nat.lt_succ_of_le hq)) x hx

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- `C^r` norms on a compact set are monotone in the order. -/
theorem metricDerivNormSupOn_mono_order {K : Set M} (hK : IsCompact K) {r p : ℕ} (hrp : r ≤ p)
    (B g R : SmoothRiemannianMetric I M) :
    metricDerivNormSupOn K r B g R ≤ metricDerivNormSupOn K p B g R :=
  metricDerivNormSupOn_le_of_forall K r B g R _
    (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.metricDerivNormSupOn_nonneg K p B g R)
    fun _ ha _ hx => derivNorm_le_sup hK (ha.trans hrp) B g R hx

omit [SigmaCompactSpace M] in
/-- **Reference change near a time `t₀`**: for `s` near `t₀`, the `C^p` distance on `K`
measured with `g_{t₀}` is at most a fixed multiple of the one measured with `g_s`. -/
theorem exists_reference_window (g : ℝ → SmoothRiemannianMetric I M) {A : Set ℝ}
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ (extChartAt I x).target))
    {t₀ : ℝ} (ht₀ : t₀ ∈ A) {K : Set M} (hK : IsCompact K) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[A] t₀, ∀ (B : SmoothRiemannianMetric I M) (c : ℝ), 0 ≤ c →
      (∀ r ≤ p, metricDerivNormSupOn K r B (g s) (g s) ≤ c) →
      metricDerivNormSupOn K p B (g s) (g t₀) ≤ C * c := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  have hD := metric_covariant_derivative_comparison_constant_nonneg (E := E) 2 p
  refine ⟨Real.sqrt ((1 + 1) ^ (2 + p)) *
      (1 + 1 * metricCovariantDerivativeComparisonConstant (E := E) 2 p * ((p : ℝ) + 1)),
    mul_nonneg (Real.sqrt_nonneg _) (by positivity), ?_⟩
  filter_upwards [eventually_metricDerivNorm_lt g hg ht₀ hK' p (ε := 1 / 2) (by norm_num)]
    with s hs B c hc hconv
  refine metricDerivNormSupOn_le_of_reference_swap_of_covDerivNorm hK isOpen_interior hKK' B
    (g s) (g t₀) (g s) p (eps := 1) zero_le_one le_rfl hc ?_ ?_ hconv
  · intro x hx v
    have hd := metricDifference_abs_le (g t₀) (g s) (g s) x v v
    have h0 := (hs 0 (Nat.zero_le _) x (interior_subset hx)).1
    have hpos : 0 ≤ (g s).inner x v v := by
      by_cases hv : v = 0
      · subst hv; simp
      · exact ((g s).pos x v hv).le
    rw [mul_assoc, Real.mul_self_sqrt hpos] at hd
    have hm := mul_nonneg (sub_nonneg.2 h0.le) hpos
    have hab := abs_le.1 hd
    constructor <;> nlinarith
  · intro x hx q hq1 hqp
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [← metricDerivNorm_succ_self_reference]
    exact (hs _ hqp x (interior_subset hx)).1.le.trans (by norm_num)

omit [SigmaCompactSpace M] in
/-- **Time-uniform convergence with a fixed reference.** If `h n t → g t` in `C^m` on compacta,
uniformly for `t` in compact windows of an open set `A`, measured with the reference `g t`, and
`g` has jointly smooth chart Gram entries on `A`, then near every `t₀ ∈ A` the convergence is
uniform in `t` also measured with the fixed reference `g t₀`. -/
theorem exists_window_fixedReference (g : ℝ → SmoothRiemannianMetric I M)
    (h : ℕ → ℝ → SmoothRiemannianMetric I M) {A : Set ℝ} (hA : IsOpen A)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ (extChartAt I x).target))
    (hconv : ∀ Kc : Set M, IsCompact Kc → ∀ a b : ℝ, Icc a b ⊆ A → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn Kc m (h n t) (g t) (g t) < ε)
    {t₀ : ℝ} (ht₀ : t₀ ∈ A) {K : Set M} (hK : IsCompact K) (p : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), metricDerivNormSupOn K p (h n t) (g t) (g t₀) < ε := by
  obtain ⟨C, hC, hev⟩ := exists_reference_window g hg ht₀ hK p
  rw [hA.nhdsWithin_eq ht₀] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (hA.mem_nhds ht₀))
  have hIcc : ∀ t ∈ Icc (t₀ - δ / 2) (t₀ + δ / 2), dist t t₀ < δ := fun t ht => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  refine ⟨δ / 2, by positivity, fun t ht => (hball (hIcc t ht)).2, fun ε hε => ?_⟩
  filter_upwards [hconv K hK _ _ (fun t ht => (hball (hIcc t ht)).2) p (ε / (C + 1))
    (by positivity)] with n hn t ht
  have hle := (hball (hIcc t ht)).1 (h n t) _
    (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.metricDerivNormSupOn_nonneg K p _ _ _)
    (fun r hr => metricDerivNormSupOn_mono_order hK hr _ _ _)
  calc metricDerivNormSupOn K p (h n t) (g t) (g t₀)
      ≤ C * metricDerivNormSupOn K p (h n t) (g t) (g t) := hle
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (hn t ht).le hC
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

end RicciFlow.Bamler.Structure
