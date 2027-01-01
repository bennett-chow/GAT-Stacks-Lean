/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.CoveredMixedGradientEnergy
import CheegerColdingNaber.MeasureTheory.MeasuredSourceCover
import CheegerColdingNaber.Geometry.Comparison.MinJoinThinBox
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! Actual mixed-gradient convergence through the original product approximation maps.
The proof first fixes the box scale and passes to the sequence limit, then sends
that scale to zero. Covers, canonical paths and relative volume are derived.
Source: CN15 published (3.105)--(3.116), with relative normalization under collapse. -/
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace DifferentialGeometry

private def thinBoxBound (n : ℕ) (q B C Hf Hh N D s e : ℝ) : ℝ :=
  N * D * ((1 + e) * B * (2 * s) + (2 * C * s ^ 3 + 2 * e) / (s ^ 2 - e) +
    B * (Real.sqrt ((1 + e) ^ 2 - 1) + Real.sqrt 2 *
      (2 * s ^ 3 / s ^ 2 + Real.sqrt (3 * e / (s ^ 2 - e)))) +
    12 * ((2 : ℝ) ^ (n - 1) * Real.exp (q * ((n - 1 : ℕ) : ℝ) * (6 * s))) * s *
      (B * Hf + (1 + e) * Hh))

private theorem thinBoxBound_zero (n : ℕ) (q B C Hf Hh N D : ℝ) {s : ℝ} (hs : s ≠ 0) :
    thinBoxBound n q B C Hf Hh N D s 0 =
      N * D * ((2 * B + 2 * C + 2 * Real.sqrt 2 * B) * s +
        12 * ((2 : ℝ) ^ (n - 1) * Real.exp (q * ((n - 1 : ℕ) : ℝ) * (6 * s))) * s *
          (B * Hf + Hh)) := by
  simp only [thinBoxBound, add_zero, one_mul, one_pow, sub_self, Real.sqrt_zero,
    mul_zero, sub_zero, zero_div, zero_add]
  field_simp

private theorem tendsto_zero_of_bounds
    (n : ℕ) (q B C Hf Hh N D : ℝ) {S : ℝ} (hS : 0 < S)
    (a : ℕ → ℝ≥0∞) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ s ∈ Ioo (0 : ℝ) S, ∀ᶠ i in atTop,
      a i ≤ ENNReal.ofReal (thinBoxBound n q B C Hf Hh N D s (e i))) :
    Tendsto a atTop (𝓝 0) := by
  have houter : Tendsto (fun s : ℝ => ENNReal.ofReal (thinBoxBound n q B C Hf Hh N D s 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℝ => ENNReal.ofReal
        (N * D * ((2 * B + 2 * C + 2 * Real.sqrt 2 * B) * s +
          12 * ((2 : ℝ) ^ (n - 1) * Real.exp (q * ((n - 1 : ℕ) : ℝ) * (6 * s))) * s *
            (B * Hf + Hh)))) 0 := by
      apply ENNReal.continuous_ofReal.continuousAt.comp
      fun_prop
    have H' := H.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simp only [mul_zero, zero_mul, add_zero, ENNReal.ofReal_zero] at H'
    apply H'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [thinBoxBound_zero n q B C Hf Hh N D (ne_of_gt hs)]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hsmall := houter.eventually (gt_mem_nhds hε)
  have hS' : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < S :=
    mem_of_superset (nhdsWithin_le_nhds (gt_mem_nhds hS)) (fun _ h => h)
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs0, hsS, hsε⟩ := (hpos.and (hS'.and hsmall)).exists
  have hcont : ContinuousAt
      (fun t : ℝ => ENNReal.ofReal (thinBoxBound n q B C Hf Hh N D s t)) 0 := by
    apply ENNReal.continuous_ofReal.continuousAt.comp
    unfold thinBoxBound
    have hsz : s ≠ 0 := ne_of_gt hs0
    fun_prop (disch := simpa using pow_ne_zero 2 hsz)
  have hi := (hcont.tendsto.comp he).eventually (gt_mem_nhds hsε)
  filter_upwards [ha s ⟨hs0, hsS⟩, hi] with i hia hie
  exact hia.trans hie.le


open Bundle Manifold MeasureTheory Metric WithLp
open scoped Manifold ContDiff NNReal ProbabilityTheory
open Geometry.Connection Tensor0SBundle Geometry.Operator Geometry.Riemannian
open Geometry.Riemannian.Exponential Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual smooth gradients become orthogonal when their values approximate
independent product coordinates, with sharp gradient control and uniformly
bounded Hessian energies. All source covers and path estimates are derived. -/
theorem tendsto_lintegral_cond_inner_gradFun_zero_of_product_approximation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {q ρ R : ℝ}
    (hq : 0 ≤ q) (hρ : 0 < ρ) (hR : 9 * ρ ≤ R)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (ν : Measure (WithLp 2 (ℝ × Y))) (η : Measure Y) [SFinite η]
    [Measure.IsOpenPosMeasure η] [IsFiniteMeasureOnCompacts η]
    (hprod : ν.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod η)
    (D : ℝ≥0)
    (hgrowth : ∀ r ∈ Ioo (0 : ℝ) ρ, ∀ y, η (closedBall y (7 * r / 2)) ≤
      (D : ℝ≥0∞) * η (closedBall y (r / 6)))
    (O : WithLp 2 (ℝ × Y)) (F : ∀ i, M i → WithLp 2 (ℝ × Y))
    (hFo : ∀ i, F i (o i) = O)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hdist : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) R,
      ∀ y ∈ riemannianBallOf (g i) (o i) R,
      |(riemannianEDistOf (g i) x y).toReal - dist (F i x) (F i y)| ≤ e i)
    (f h : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (5 * ρ)))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (5 * ρ)))
    (B Hf Hh : ℝ) (hB : 0 ≤ B) (hHf : 0 ≤ Hf) (hHh : 0 ≤ Hh)
    (hfg : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (5 * ρ) →
      (g i).inner z (gradFun (g i) (f i) z) (gradFun (g i) (f i) z) ≤ (1 + e i) ^ 2)
    (hhg : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (5 * ρ) →
      Real.sqrt ((g i).inner z (gradFun (g i) (h i) z) (gradFun (g i) (h i) z)) ≤ B)
    (v : Y → ℝ) (C : ℝ≥0) (hv : LipschitzWith C v)
    (hfc : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (3 * ρ) →
      |f i z - (F i z).fst| ≤ e i)
    (hhc : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (3 * ρ) →
      |h i z - v (F i z).snd| ≤ e i) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, Measurable (F i)) →
    (∀ i, (∫ z, normSq0S (g i) z 2 (hessTensorAt (g i) (f i) z)
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      ≤ Hf ^ 2) →
    (∀ i, (∫ z, normSq0S (g i) z 2 (hessTensorAt (g i) (h i) z)
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      ≤ Hh ^ 2) →
    ∀ (μs : ℕ → FiniteMeasure (WithLp 2 (ℝ × Y))) (μ : FiniteMeasure (WithLp 2 (ℝ × Y))),
    Tendsto μs atTop (𝓝 μ) → (μ : Measure _) = ν.restrict (ball O R) →
    ∀ w : ℕ → ℝ≥0∞, (∀ i, w i ≠ 0) → (∀ i, w i ≠ ⊤) →
    (∀ i, (μs i : Measure _) = w i •
      ((riemannianVolumeMeasure I (M i) (g i)).restrict
        (riemannianBallOf (g i) (o i) R)).map (F i)) →
    Tendsto (fun i => ∫⁻ x, ‖(g i).inner x (gradFun (g i) (f i) x)
      (gradFun (g i) (h i) x)‖ₑ
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ]) atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hEf hEh μs μ hconv hrestrict w hw0 hwfin hmap
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let : ∀ i, ProperSpace (M i) := fun i =>
    HopfRinow.properSpace_riemMetric_of_complete_metric (g i) (hg i)
  have hnorm (i : ℕ) : IsMetricNorm (I := I) (M := M i) (g i) :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (g i) x v
  have hed (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have hball (i : ℕ) (x : M i) (t : ℝ) :
      ball x t = riemannianBallOf (g i) x t := by
    ext y
    change dist y x < t ↔ riemannianEDistOf (g i) x y < ENNReal.ofReal t
    rw [← hed, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  have hdist' (i : ℕ) (x : M i) (hx : x ∈ riemannianBallOf (g i) (o i) R)
      (y : M i) (hy : y ∈ riemannianBallOf (g i) (o i) R) :
      |dist x y - dist (F i x) (F i y)| ≤ e i := by
    simpa only [← hed, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hdist i x hx y hy
  have he0 (i : ℕ) : 0 ≤ e i := by
    have ho : o i ∈ riemannianBallOf (g i) (o i) R := by
      rw [← hball]; exact mem_ball_self (by linarith)
    simpa using hdist' i (o i) ho (o i) ho
  let σ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let W (i : ℕ) := riemannianBallOf (g i) (o i) R
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) (4 * ρ)
  let Dvol := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (5 * ρ) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) ρ
  have hDvol : 0 ≤ Dvol := (div_pos
    (hyperbolicRadialVolume_pos hq (by positivity)) (hyperbolicRadialVolume_pos hq hρ)).le
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) (5 * ρ) := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (4 * ρ) from hx).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
  have hmass (i : ℕ) : σ i (K i) ≤ ENNReal.ofReal Dvol * σ i (riemannianBallOf (g i) (o i) ρ) :=
    (measure_mono (hKU i)).trans
      (riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) hq hρ
        (by linarith) (hRic i))
  apply tendsto_zero_of_bounds (Module.finrank ℝ E) q B C Hf Hh (441 * (D : ℝ) ^ 2) Dvol
    (S := min 1 (ρ / 12)) (by positivity) _ e he
  intro s hs
  have hs0 := hs.1
  have hs1 : s < 1 := hs.2.trans_le (min_le_left _ _)
  have hsρ : s < ρ / 12 := hs.2.trans_le (min_le_right _ _)
  have hr : 0 < s ^ 3 := by positivity
  have hrs : s ^ 3 ≤ s := by nlinarith [sq_nonneg s, mul_nonneg hs0.le (sq_nonneg (s - 1))]
  obtain ⟨t, τ, hτ, hcover⟩ := exists_finite_source_product_cover_of_weak_convergence
    ν η hprod O hr hrs hsρ (R := R) (by linarith) (D := D)
    (hgrowth (s ^ 3) ⟨hr, by linarith⟩) hconv hrestrict M σ o W
    (fun i => by dsimp only [W]; rw [← hball]; exact measurableSet_ball)
    (fun i => by dsimp only [W]; rw [← hball]; exact ball_subset_ball (by linarith))
    F hF hFo e he hdist' w hw0 hwfin hmap (δ := s ^ 2) (ζ := s) (by positivity) hs0
  have hsmall : 0 < (s ^ 3) ^ 2 / (12 * s) := by positivity
  filter_upwards [hcover, he.eventually (gt_mem_nhds hsmall),
    he.eventually (gt_mem_nhds (show 0 < s ^ 2 by positivity))] with i hi hethin heδ
  let A (z : ℝ × Y) := W i ∩ (fun x => ofLp (F i x)) ⁻¹'
    (Ioo (z.1 - s) (z.1 + s) ×ˢ ball z.2 (τ z))
  let V (z : ℝ × Y) := W i ∩ (fun x => ofLp (F i x)) ⁻¹'
    (Icc (z.1 - 3 * s) (z.1 + 3 * s) ×ˢ closedBall z.2 (3 * s ^ 3))
  have hVK (z : ℝ × Y) (hz : z ∈ t) : V z ⊆ K i := by
    intro x hx
    have H := (hi.2.1 z hz).2.2.2.2.2.1 hx
    rw [hball] at H
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (3 * ρ) from H).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hpaths (z : ℝ × Y) (hz : z ∈ t) (x : M i) (hx : x ∈ A z)
      (y : M i) (hy : y ∈ A z) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      minJoin (g i) (hnorm i) x y u ∈ V z := by
    have hgeom := hi.2.1 z hz
    have hxball := hgeom.2.2.2.2.2.1 (hgeom.2.2.2.2.1 hx)
    have hyball := hgeom.2.2.2.2.2.1 (hgeom.2.2.2.2.1 hy)
    exact minJoin_mem_preimage_threefold_product_box (g i) (hnorm i) (F i) (o i)
      (R := 3 * ρ) (by positivity) (he0 i) hr hrs hethin (W i)
      (by rw [show W i = ball (o i) R from (hball i (o i) R).symm]
          exact ball_subset_ball (by linarith))
      (hdist' i) x y hxball hyball z.1 z.2
      ⟨hx.2.1, ball_subset_ball (hτ z hz).1.2.le hx.2.2⟩
      ⟨hy.2.1, ball_subset_ball (hτ z hz).1.2.le hy.2.2⟩ hu
  have hriem (x y : M i) : riemannianEDist I x y = ENNReal.ofReal (dist x y) := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
  have hstrip : ∀ z ∈ t, ∀ x ∈ A z,
      (σ i)[|A z] {y | |(F i y).fst - (F i x).fst| ≤ s ^ 2} ≤ ENNReal.ofReal (2 * s) := by
    intro z hz x hx
    have hratio : s ^ 2 / s + s = 2 * s := by field_simp; ring_nf
    rw [← hratio]
    exact (hi.2.1 z hz).2.2.2.2.2.2.2.2 x hx |>.le
  have hover : ∀ x, ((t.filter (fun z => x ∈ V z)).card : ℝ≥0∞) ≤
      441 * (D : ℝ≥0∞) ^ 2 := by
    intro x
    convert hi.2.2 x using 1
  have hT := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hρ
  have hb := lintegral_cond_inner_gradFun_le_of_cover_and_hessian_L2
    (g i) (hnorm i) hn hq
    (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const) (hf i) (hh i)
    ((hg i).closedEBall_isCompact (o i) (4 * ρ)) (hKU i) t A V
    (by simpa only [hball] using hi.1)
    (fun z hz => (hi.2.1 z hz).1) (fun z hz => (hi.2.1 z hz).2.1) hVK
    (fun z hz => (hi.2.1 z hz).2.2.1) (fun z hz => (hi.2.1 z hz).2.2.2.1)
    hT.1 hT.2
    (R := 6 * s)
    (by
      intro z hz x hx y hy
      rw [hriem, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
      exact ((hi.2.1 z hz).2.2.2.2.2.2.1 x hx y hy).1.trans (by linarith))
    (by
      intro z hz x hx y hy
      change riemannianEDist I x y < ENNReal.ofReal (6 * s) at hy
      rw [hriem, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hy
      rw [← hball]
      exact (hi.2.1 z hz).2.2.2.2.2.2.2.1 x hx (by simpa only [mem_ball, dist_comm] using hy))
    (hRic i) hpaths (by linarith [he0 i]) hB (hfg i) (hhg i) (F i)
    ((WithLp.continuous_fst (2 : ℝ≥0∞) ℝ Y).measurable.comp (hF i)) v C hv
    (he0 i) heδ (by positivity : 0 ≤ 2 * s ^ 3)
    (by intro z _ x hx y hy; exact hdist' i x hx.1 y hy.1)
    (by
      intro z hz x hx
      apply hfc i x
      rw [← hball]
      exact (hi.2.1 z hz).2.2.2.2.2.1 ((hi.2.1 z hz).2.2.2.2.1 hx))
    (by
      intro z hz x hx
      apply hhc i x
      rw [← hball]
      exact (hi.2.1 z hz).2.2.2.2.2.1 ((hi.2.1 z hz).2.2.2.2.1 hx))
    (by intro z hz x hx y hy; exact ((hi.2.1 z hz).2.2.2.2.2.2.1 x hx y hy).2.le)
    hstrip (N := 441 * (D : ℝ≥0∞) ^ 2)
    (by
      intro x
      convert hover x using 1
      congr 2
      ext z
      simp only [Finset.mem_filter]) (hmass i) hHf hHh (hEf i) (hEh i)
  apply hb.trans
  have hden : 0 ≤ s ^ 2 - e i := sub_nonneg.mpr heδ.le
  have hei := he0 i
  have H : (441 : ℝ≥0∞) * (D : ℝ≥0∞) ^ 2 = ENNReal.ofReal (441 * (D : ℝ) ^ 2) := by
    simp
  rw [H]
  apply le_of_eq
  simp (disch := positivity) only [thinBoxBound, ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  ring_nf
end DifferentialGeometry
