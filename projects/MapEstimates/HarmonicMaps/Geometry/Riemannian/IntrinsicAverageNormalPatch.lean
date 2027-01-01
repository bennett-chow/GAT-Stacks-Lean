/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageChartValue
import HarmonicMaps.Analysis.WeightedTransitionQuantitative
import HarmonicMaps.Geometry.Riemannian.UniformIntrinsicAverageChartClosedSupport
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageRegularity
import HarmonicMaps.Geometry.Riemannian.ExponentialAverage
import HarmonicMaps.Topology.OpenPartialHomeomorph.CoordinateConjugacy
import HarmonicMaps.Analysis.WeightedTransition
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import HarmonicMaps.Geometry.Riemannian.NormalConjugatedProjection
import HarmonicMaps.Geometry.Riemannian.UniformNormalChartTransition
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import HarmonicMaps.Geometry.Riemannian.ShortEndpointHessian

/-! # The same intrinsic average at a point and on a fixed normal patch

Original local curvature and injectivity bounds give actual domains, physical
C1 regularity and physical-scale errors for the full intrinsic update. Fine
geometry is required only on the closed active supports at the queried point.
The centered chart is an internal proof device. The previous whole-patch
theorem is an exact-signature wrapper around the pointwise primary.

Source: Chow--Jiang--Naber, Chapter6, p:reifenberg:intrinsic_fixed_patch and
p:reifenberg:retained_intrinsic_affine, complete working revision V193.
Recursive images and integrated family mass are separate.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The original geometric hypotheses imply the centered residual; a controlled
actual transition and fixed-coordinate budgets transport it to the same full
intrinsic map in the supplied fixed chart. -/
private theorem finite_log_average_fixed_chart_bounds_of_tsupport
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {b | b.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g b.1 b.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source, Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ b ∈ Φ.target,
        (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b) →
      ∀ (q : M) (z : E) (r ell t : ℝ),
        q ∈ riemannianBallOf g p 1 → r ≤ 4 * ρ →
        0 ≤ ell → ell ≤ ρ → ell < r →
        ∀ (Fq Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞),
          Fq.source = Metric.ball (0 : E) r →
          Fq.target = riemannianBallOf g q r →
          EqOn Fq (framedExpMap g q) Fq.source →
          z ∈ Fb.source → Fb z = q →
          ∀ (A : E ≃ₗᵢ[ℝ] E) (η B M₀ : ℝ),
            0 ≤ η → η < 1 → 1 ≤ B → ell ≤ t →
            Metric.closedBall (0 : E) t ⊆ (Fq.trans Fb.symm).source →
            (∀ u ∈ Metric.closedBall (0 : E) t,
              ‖fderiv ℝ (Fq.trans Fb.symm) u -
                A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η) →
            ∀ {α : Type*} (s : Finset α) (φ : α → M → ℝ) (P : α → M → M),
              (∀ i ∈ s, q ∈ tsupport (φ i) → ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) q) →
              (∀ i ∈ s, q ∈ tsupport (φ i) → ContMDiffAt I I 1 (P i) q) →
              (∀ i ∈ s, q ∈ tsupport (φ i) → 0 ≤ φ i q) →
              (∑ i ∈ s, φ i q ≤ 1) →
              (∀ i ∈ s, q ∈ tsupport (φ i) →
                riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ell) →
              (∀ i ∈ s, q ∈ tsupport (φ i) →
                ‖fderiv ℝ (fun w => Fb.symm (P i (Fb w))) z‖ ≤ B) →
              ell * (∑ i ∈ s, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀ →
              let V : (x : M) → TangentSpace I x :=
                fun x => ∑ i ∈ s, φ i x • L x (P i x)
              let Q : M → M := fun x => expMap (I := I) g x (V x)
              let Sb : E → E := fun w => Fb.symm (Q (Fb w))
              let σb : E → E := fun w => w + ∑ i ∈ s,
                φ i (Fb w) • (Fb.symm (P i (Fb w)) - w)
              (∀ i ∈ s, q ∈ tsupport (φ i) → P i q ∈ Fb.target) ∧
                Q q ∈ Fb.target ∧ Q q ∈ Fq.target ∧
                riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell ∧
                ContDiffAt ℝ 1 Sb z ∧
                ‖Sb z - σb z‖ ≤ 2 * η * ell ∧
                ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ ≤
                  ((1 + η) * (2 * K ^ 2 * ell ^ 2) + 2 * η * B) / (1 - η) +
                    2 * η * M₀ := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource htarget hforward htotal q z r ell t hq hr4
    hell hellρ hellr Fq Fb hqsrc hqtgt hFq hz hzq
    A η B M₀ hη₀ hη hB hellt hwindow hD α s φ P hφ hP ha hsum hdist hendpoint hcutoff
  let J := s.filter (fun i => q ∈ tsupport (φ i))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let aq : α → E → ℝ := fun i u => φ i (Fq u)
  let pq : α → E → E := fun i u => Fq.symm (P i (Fq u))
  let ab : α → E → ℝ := fun i w => φ i (Fb w)
  let pb : α → E → E := fun i w => Fb.symm (P i (Fb w))
  let Sq : E → E := fun u => Fq.symm (Q (Fq u))
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let σq : E → E := fun u => u + ∑ i ∈ s, aq i u • (pq i u - u)
  let σqJ : E → E := fun u => u + ∑ i ∈ J, aq i u • (pq i u - u)
  let σb : E → E := fun w => w + ∑ i ∈ s, ab i w • (pb i w - w)
  let σbJ : E → E := fun w => w + ∑ i ∈ J, ab i w • (pb i w - w)
  let T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1 :=
    (Fq.trans Fb.symm).ofLE (by norm_num)
  have hρ : 0 < ρ := by
    have hm : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
    dsimp only [ρ]
    positivity
  have hr : 0 < r := hell.trans_lt hellr
  have hqU : q ∈ riemannianBallOf g p (3 / 2) :=
    hq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 3 / 2))
  obtain ⟨hVsource, _, _, _, hdQ, hPq, hQq, hSqdiff, _, _, hcenterVec⟩ :=
    norm_fderiv_finite_exp_average_chart_sub_weighted_update_le_on_uniform_ball_of_tsupport
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal q hq r hr4
      Fq hqsrc hqtgt hFq s φ P ell hell hellρ hellr
      (fun i hi hqi => (hφ i hi hqi).mdifferentiableAt (by norm_num))
      (fun i hi hqi => (hP i hi hqi).mdifferentiableAt (by norm_num)) ha hsum hdist
  change (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source at hVsource
  change riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell at hdQ
  change Q q ∈ Fq.target at hQq
  change DifferentiableAt ℝ Sq 0 at hSqdiff
  have hinjq : InjOn (framedExpMap g q) (Metric.ball (0 : E) r) := by
    intro u hu v hv he
    exact Fq.injOn (hqsrc.symm ▸ hu) (hqsrc.symm ▸ hv)
      ((hFq (hqsrc.symm ▸ hu)).trans (he.trans (hFq (hqsrc.symm ▸ hv)).symm))
  have hlocq : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g q) (Metric.ball (0 : E) r) := by
    intro u
    have hu : u.val ∈ Fq.source := hqsrc.symm ▸ u.2
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq ?_
      (Fq.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hu)
    filter_upwards [Fq.open_source.mem_nhds hu] with v hv
    exact (hFq hv).symm
  have hnorm (i : α) (hi : i ∈ s) (hqi : q ∈ tsupport (φ i)) :
      ‖Fq.symm (P i q)‖ ≤ ell := by
    have hpin := Fq.map_target (hPq i hi hqi)
    have hn := norm_eq_riemannianEDist_framedExpMap g q hinjq hlocq (hqsrc ▸ hpin)
    change ‖Fq.symm (P i q)‖ =
      (riemannianEDistOf g q (framedExpMap g q (Fq.symm (P i q)))).toReal at hn
    have he : framedExpMap g q (Fq.symm (P i q)) = P i q :=
      (hFq hpin).symm.trans (Fq.right_inv (hPq i hi hqi))
    rw [he] at hn
    rw [hn]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdist i hi hqi)
    simpa only [ENNReal.toReal_ofReal hell] using hh
  obtain ⟨hFq0, hbar, _, _, _, _, _, hQcoord, hSq0, _⟩ :=
    finite_log_average_chart_value_of_tsupport
      g q Φ hsource hforward L htotal hqU Fq hqsrc hr4 hFq
      hell hellr s φ P ha hsum hPq hnorm
  change Sq 0 = ∑ i ∈ s, φ i q • Fq.symm (P i q) at hSq0
  have hqzero : (0 : E) ∈ Fq.source := by rw [hqsrc]; simpa using hr
  have hqtarget : q ∈ Fq.target := hFq0 ▸ Fq.map_source hqzero
  have hT0 : T (0 : E) = z := by
    change Fb.symm (Fq 0) = z
    rw [hFq0, ← hzq]
    exact Fb.left_inv hz
  have hGamma0 : T.symm z = 0 := by
    change Fq.symm (Fb z) = 0
    rw [hzq, ← hFq0]
    exact Fq.left_inv hqzero
  have hfixed (y : M) (hy : y ∈ Fq.target) (hn : ‖Fq.symm y‖ ≤ ell) :
      y ∈ Fb.target := by
    have hw := hwindow (show Fq.symm y ∈ Metric.closedBall (0 : E) t by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hn.trans hellt)
    have ht : Fq (Fq.symm y) ∈ Fb.target := hw.2
    exact (congrArg (fun a => a ∈ Fb.target) (Fq.right_inv hy)).mp ht
  have hPb (i : α) (hi : i ∈ s) (hqi : q ∈ tsupport (φ i)) : P i q ∈ Fb.target :=
    hfixed (P i q) (hPq i hi hqi) (hnorm i hi hqi)
  have hQb : Q q ∈ Fb.target := hfixed (Q q) hQq (by
    rw [hQcoord]
    exact hbar)
  have hpointRaw (i : α) (hi : i ∈ s) (hqi : q ∈ tsupport (φ i)) :
      (q, P i q) ∈ Φ.target := by
    rw [htarget]
    refine ⟨hqU, (hdist i hi hqi).trans_lt ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * ρ)).mpr (by linarith)
  obtain ⟨_, hQC1, _⟩ := contMDiffAt_finite_log_average_of_tsupport
    g (n := 1) (by norm_num) Φ hforward L htotal s φ P hφ hP hpointRaw hVsource
  change ContMDiffAt I I 1 Q q at hQC1
  have hFbC1 : ContMDiffAt 𝓘(ℝ, E) I 1 Fb z :=
    (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds hz)).of_le (by norm_num)
  have hFqC1 : ContMDiffAt 𝓘(ℝ, E) I 1 Fq 0 :=
    (Fq.contMDiffOn.contMDiffAt (Fq.open_source.mem_nhds hqzero)).of_le (by norm_num)
  have hQC1b : ContMDiffAt 𝓘(ℝ, E) I 1 (fun w => Q (Fb w)) z := by
    have hc : ContMDiffAt I I 1 Q (Fb z) := by simpa only [hzq] using hQC1
    exact hc.comp z hFbC1
  have hSbC1 : ContDiffAt ℝ 1 Sb z := by
    have hout : Q (Fb z) ∈ Fb.target := by simpa only [hzq] using hQb
    exact (((Fb.symm.contMDiffOn.contMDiffAt
      (Fb.open_target.mem_nhds hout)).of_le (by norm_num)).comp z hQC1b).contDiffAt
  have hzeroM : ∀ᶠ x in 𝓝 q, ∀ i ∈ s, q ∉ tsupport (φ i) → φ i x = 0 := by
    apply (Filter.eventually_all_finset s).mpr
    intro i _hi
    by_cases hqi : q ∈ tsupport (φ i)
    · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hqi)
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hqi] with x hx
      exact fun _ => hx
  have hfilter (C : E → M) (x : E) (hC : Tendsto C (𝓝 x) (𝓝 q))
      (W : α → E → E) :
      (fun u => u + ∑ i ∈ s, φ i (C u) • (W i u - u)) =ᶠ[𝓝 x]
        (fun u => u + ∑ i ∈ J, φ i (C u) • (W i u - u)) := by
    filter_upwards [hC.eventually hzeroM] with u hu
    congr 1
    symm
    apply Finset.sum_subset (Finset.filter_subset _ s)
    intro i hi hnot
    have hqi : q ∉ tsupport (φ i) := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
    rw [hu i hi hqi, zero_smul]
  have hFqt : Tendsto Fq (𝓝 (0 : E)) (𝓝 q) := by
    simpa only [hFq0] using hFqC1.continuousAt.tendsto
  have hFbt : Tendsto Fb (𝓝 z) (𝓝 q) := by
    simpa only [hzq] using hFbC1.continuousAt.tendsto
  have hσq : σq =ᶠ[𝓝 (0 : E)] σqJ := hfilter Fq 0 hFqt pq
  have hσb : σb =ᶠ[𝓝 z] σbJ := hfilter Fb z hFbt pb
  have hJzero (i : α) (hi : i ∈ s) (hnot : i ∉ J) : φ i q = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
  have hsumJ : ∑ i ∈ J, aq i 0 ≤ 1 := by
    simp only [aq, hFq0]
    exact (Finset.sum_subset (Finset.filter_subset _ s) hJzero).trans_le hsum
  have hweightJ (i : α) (hi : i ∈ J) : 0 ≤ aq i 0 := by
    simpa only [aq, hFq0] using ha i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hlengthJ (i : α) (hi : i ∈ J) : ‖pq i 0‖ ≤ ell := by
    simpa only [pq, hFq0] using hnorm i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hSq0J : Sq 0 = ∑ i ∈ J, aq i 0 • pq i 0 := by
    rw [hSq0]
    simp only [aq, pq, hFq0]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ s)
    intro i hi hnot
    rw [hJzero i hi hnot, zero_smul]
  have haq (i : α) (hi : i ∈ J) : DifferentiableAt ℝ (aq i) 0 := by
    have hc : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fq 0) := by
      simpa only [hFq0] using hφ i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    exact (hc.comp 0 hFqC1).contDiffAt.differentiableAt (by norm_num)
  have hpq (i : α) (hi : i ∈ J) : DifferentiableAt ℝ (pq i) 0 := by
    have hc : ContMDiffAt I I 1 (P i) (Fq 0) := by
      simpa only [hFq0] using hP i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    have hout : P i (Fq 0) ∈ Fq.target := by
      simpa only [hFq0] using hPq i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    exact (((Fq.symm.contMDiffOn.contMDiffAt (Fq.open_target.mem_nhds hout)).of_le
      (by norm_num)).comp 0 (hc.comp 0 hFqC1)).contDiffAt.differentiableAt (by norm_num)
  have hcenter : ‖fderiv ℝ Sq 0 - fderiv ℝ σqJ 0‖ ≤ 2 * K ^ 2 * ell ^ 2 := by
    rw [← hσq.fderiv_eq]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    exact hcenterVec w
  have hinput : ∀ᶠ w in 𝓝 z, Fb w ∈ Fq.target :=
    hFbt.eventually (Fq.open_target.mem_nhds hqtarget)
  have hscalar (i : α) : ab i =ᶠ[𝓝 z] (fun w => aq i (T.symm w)) := by
    filter_upwards [hinput] with w hw
    change φ i (Fb w) = φ i (Fq (Fq.symm (Fb w)))
    exact (congrArg (φ i) (Fq.right_inv hw)).symm
  have hQgerm : Sb =ᶠ[𝓝 z] (fun w => T (Sq (T.symm w))) := by
    have hcont : ContinuousAt Q (Fb z) := by simpa only [hzq] using hQC1.continuousAt
    have hc := Fb.toOpenPartialHomeomorph.eventually_coordinate_conjugacy
      Fq.toOpenPartialHomeomorph Q z hz (by
        change Fb z ∈ Fq.target
        rw [hzq]
        exact hqtarget)
      hcont (by
        change Q (Fb z) ∈ Fb.target
        rw [hzq]
        exact hQb) (by
        change Q (Fb z) ∈ Fq.target
        rw [hzq]
        exact hQq)
    filter_upwards [hc] with w hw
    have he := hw.2.2.2.2.1
    change Sb w = T (Sq (T.symm w)) at he
    exact he
  have hPgerm (i : α) (hi : i ∈ J) :
      pb i =ᶠ[𝓝 z] (fun w => T (pq i (T.symm w))) := by
    have his := (Finset.mem_filter.mp hi).1
    have hqi := (Finset.mem_filter.mp hi).2
    have hcont : ContinuousAt (P i) (Fb z) := by
      simpa only [hzq] using (hP i his hqi).continuousAt
    have hc := Fb.toOpenPartialHomeomorph.eventually_coordinate_conjugacy
      Fq.toOpenPartialHomeomorph (P i) z hz (by
        change Fb z ∈ Fq.target
        rw [hzq]
        exact hqtarget)
      hcont (by
        change P i (Fb z) ∈ Fb.target
        rw [hzq]
        exact hPb i his hqi)
      (by
        change P i (Fb z) ∈ Fq.target
        rw [hzq]
        exact hPq i his hqi)
    filter_upwards [hc] with w hw
    have he := hw.2.2.2.2.1
    change pb i w = T (pq i (T.symm w)) at he
    exact he
  have hσtransport : σb =ᶠ[𝓝 z] (fun w => w + ∑ i ∈ J,
      aq i (T.symm w) • (T (pq i (T.symm w)) - w)) := by
    apply hσb.trans
    have hpall := (Filter.eventually_all_finset J).mpr hPgerm
    have haall := (Filter.eventually_all_finset J).mpr (fun i _hi => hscalar i)
    filter_upwards [hpall, haall] with w hpw haw
    change w + ∑ i ∈ J, ab i w • (pb i w - w) = _
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hpw i hi, haw i hi]
  have hpointJ (i : α) (hi : i ∈ J) : pq i 0 ∈ Metric.closedBall (0 : E) t := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hlengthJ i hi).trans hellt
  have hzeroT : (0 : E) ∈ Metric.closedBall (0 : E) t := by
    simpa only [Metric.mem_closedBall, dist_self] using hell.trans hellt
  have hendpointT (i : α) (hi : i ∈ J) :
      ‖fderiv ℝ (fun w => T (pq i (T.symm w))) (T 0)‖ ≤ B := by
    rw [hT0, ← (hPgerm i hi).fderiv_eq]
    exact hendpoint i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hcutoffT : ell *
      (∑ i ∈ J, ‖fderiv ℝ (fun w => aq i (T.symm w)) (T 0)‖) ≤ M₀ := by
    rw [hT0]
    have he : (∑ i ∈ J, ‖fderiv ℝ (fun w => aq i (T.symm w)) z‖) =
        ∑ i ∈ J, ‖fderiv ℝ (ab i) z‖ := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [← (hscalar i).fderiv_eq]
    rw [he]
    apply le_trans (mul_le_mul_of_nonneg_left ?_ hell) hcutoff
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
      (fun _ _ _ => norm_nonneg _)
  have hquant := WeightedTransition.norm_fderiv_transition_weighted_update_sub_le_of_near_isometry
    T A (convex_closedBall (0 : E) t) hwindow hzeroT J aq pq Sq
    hη₀ hη hB hD haq hpq hweightJ hsumJ hpointJ hlengthJ hSqdiff hSq0J
    hcenter hendpointT hcutoffT
  dsimp only at hquant
  rw [hT0, ← hQgerm.fderiv_eq, ← hσtransport.fderiv_eq] at hquant
  have hTdiff (u : E) (hu : u ∈ Metric.closedBall (0 : E) t) :
      DifferentiableAt ℝ T u :=
    (T.mdifferentiableAt (by norm_num) (hwindow hu)).differentiableAt
  have hvalue := WeightedTransition.norm_finite_average_transition_commutator_le_of_fderiv
    J (fun i => aq i 0) (fun i => pq i 0) T
    A.toContinuousLinearEquiv.toContinuousLinearMap hη₀ hell hellt
    hweightJ hsumJ hlengthJ hTdiff hD
  have hSbvalue : Sb z = T (∑ i ∈ J, aq i 0 • pq i 0) := by
    rw [hQgerm.eq_of_nhds, hGamma0, hSq0J]
  have hσbvalue : σb z = (1 - ∑ i ∈ J, aq i 0) • T 0 +
      ∑ i ∈ J, aq i 0 • T (pq i 0) := by
    rw [hσtransport.eq_of_nhds, hGamma0, hT0]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel
  have hvalueFinal : ‖Sb z - σb z‖ ≤ 2 * η * ell := by
    rw [hSbvalue, hσbvalue]
    exact hvalue
  exact ⟨hPb, hQb, hQq, hdQ, hSbC1, hvalueFinal, hquant⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

noncomputable section

open Bundle Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On the original closed analysis ball, actual conjugated affine projections
have genuine physical inverse domains, smooth physical representatives, and
the original metric distance buffers. All charts and the affine plane remain
the supplied ones. The physical map is the literal totalized composition. -/
private theorem retained_normal_projection_physical_domains
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ x ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
    ∀ xi : M, riemannianEDistOf g b xi ≤ ENNReal.ofReal s →
    ∀ Fb Fi : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Fb.source = ball (0 : E) (2 * ρ) →
    Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
    Fi.source = ball (0 : E) (2 * ρ) →
    Fi.target = riemannianBallOf g xi (2 * ρ) → Fi.toFun = framedExpMap g xi →
    ∀ (L : AffineSubspace ℝ E) [Nonempty L],
    ‖(orthogonalProjection L (0 : E) : E)‖ ≤ s →
    let πL : E → E := fun w => (orthogonalProjection L w : E)
    let P : M → M := fun x => Fi (πL (Fi.symm x))
    let T := Fb.trans Fi.symm
    let proj : E → E := fun w => T.symm (πL (T w))
    ∀ z ∈ closedBall (0 : E) s,
      let q := Fb z
      z ∈ T.source ∧ q ∈ riemannianBallOf g p 1 ∧
      q ∈ Fb.target ∧ q ∈ Fi.target ∧ Fi.symm q ∈ Fi.source ∧
      πL (Fi.symm q) ∈ Fi.source ∧ πL (T z) ∈ T.target ∧
      P q ∈ Fi.target ∧ P q ∈ Fb.target ∧
      Fi.symm (P q) = πL (Fi.symm q) ∧
      Fb.symm (P q) = proj z ∧ Fb (proj z) = P q ∧
      ‖Fb.symm (P q)‖ < 9 * s ∧
      riemannianEDistOf g b q ≤ ENNReal.ofReal s ∧
      riemannianEDistOf g b (P q) < ENNReal.ofReal (9 * s) ∧
      riemannianEDistOf g q (P q) < ENNReal.ofReal (10 * s) ∧
      (riemannianEDistOf g q (P q)).toReal < 10 * s ∧
      ContMDiffAt I I ∞ P q := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  dsimp only
  intro b hb s hs hsρ xi hbxi Fb Fi hbsrc hbtgt hFb hisrc hitgt hFi L hL hoff
  let πL : E → E := fun w => (orthogonalProjection L w : E)
  let P : M → M := fun x => Fi (πL (Fi.symm x))
  let T := Fb.trans Fi.symm
  let proj : E → E := fun w => T.symm (πL (T w))
  have hb1 : b ∈ riemannianBallOf g p 1 :=
    hb.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hxi : xi ∈ riemannianClosedBallOf g b (ρ / 4) :=
    hbxi.trans (ENNReal.ofReal_le_ofReal (by linarith : s ≤ ρ / 4))
  have hxireal : (riemannianEDistOf g b xi).toReal ≤ s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbxi
    simpa only [ENNReal.toReal_ofReal hs.le] using h
  obtain ⟨A, _, _, _, _, hscale⟩ :=
    exists_retained_uniform_normal_conjugated_affineProjection_bounds
      g p hK hι hinj hsec b hb1 xi hxi Fb Fi hbsrc hbtgt hFb hisrc hitgt hFi
  obtain ⟨_, _, ha, _, hprojection⟩ :=
    hscale s hs (by linarith : 36 * s ≤ ρ) hxireal
  have hinjb : InjOn (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    rw [← hbsrc, ← hFb]
    exact Fb.injOn
  have hradial (w : E) (hw : w ∈ Fb.source) :
      riemannianEDistOf g b (Fb w) ≤ ENNReal.ofReal ‖w‖ := by
    have hd := riemannianEDistOf_expMap_le g b
      (exp_dom_of_inj g b hinjb (hbsrc ▸ hw))
    rw [normalFrame_sqrt] at hd
    change riemannianEDistOf g b (framedExpMap g b w) ≤ _ at hd
    rw [← hFb] at hd
    exact hd
  intro z hz
  let q := Fb z
  have hzn : ‖z‖ ≤ s := by simpa only [mem_closedBall, dist_zero_right] using hz
  obtain ⟨hzT, hpiT, hprojball, _, _, _, _, _⟩ := hprojection L hoff z hz
  have hzFb : z ∈ Fb.source := hzT.1
  have hqFi : q ∈ Fi.target := hzT.2
  have hqFb : q ∈ Fb.target := Fb.map_source hzFb
  have hdom : πL (Fi.symm q) ∈ Fi.source ∧ P q ∈ Fb.target := by
    change πL (Fi.symm (Fb z)) ∈ Fi.source ∧
      Fi (πL (Fi.symm (Fb z))) ∈ Fb.target at hpiT
    exact hpiT
  have hPFi : P q ∈ Fi.target := Fi.map_source hdom.1
  have hPiInv : Fi.symm (P q) = πL (Fi.symm q) := Fi.left_inv hdom.1
  have hcoord : Fb.symm (P q) = proj z := rfl
  have hphysical : Fb (proj z) = P q := by
    rw [← hcoord]
    exact Fb.right_inv hdom.2
  have hwFb : proj z ∈ Fb.source := hcoord ▸ Fb.map_target hdom.2
  have hwn : ‖proj z‖ < 9 * s := by
    have hwa : ‖proj z - Fb.symm xi‖ < 8 * s := by
      simpa only [mem_ball, dist_eq_norm] using hprojball
    have htri := norm_le_norm_sub_add (proj z) (Fb.symm xi)
    linarith
  have hbq : riemannianEDistOf g b q ≤ ENNReal.ofReal s :=
    (hradial z hzFb).trans (ENNReal.ofReal_le_ofReal hzn)
  have hq1 : q ∈ riemannianBallOf g p 1 := by
    calc riemannianEDistOf g p q
        ≤ riemannianEDistOf g p b + riemannianEDistOf g b q :=
          riemannianEDistOf_triangle g p b q
      _ ≤ ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal s := add_le_add hb.le hbq
      _ = ENNReal.ofReal (3 / 4 + s) :=
          (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) hs.le).symm
      _ < ENNReal.ofReal (1 : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hbPnorm : riemannianEDistOf g b (P q) ≤ ENNReal.ofReal ‖proj z‖ := by
    have h := hradial (proj z) hwFb
    rwa [hphysical] at h
  have hbP : riemannianEDistOf g b (P q) < ENNReal.ofReal (9 * s) :=
    hbPnorm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hwn)
  have hqP : riemannianEDistOf g q (P q) < ENNReal.ofReal (10 * s) := by
    calc riemannianEDistOf g q (P q)
        ≤ riemannianEDistOf g q b + riemannianEDistOf g b (P q) :=
          riemannianEDistOf_triangle g q b (P q)
      _ = riemannianEDistOf g b q + riemannianEDistOf g b (P q) := by
          rw [riemannianEDistOf_comm g q b]
      _ ≤ ENNReal.ofReal ‖z‖ + ENNReal.ofReal ‖proj z‖ :=
          add_le_add (hradial z hzFb) hbPnorm
      _ = ENNReal.ofReal (‖z‖ + ‖proj z‖) :=
          (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).symm
      _ < ENNReal.ofReal (10 * s) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hqPreal : (riemannianEDistOf g q (P q)).toReal < 10 * s :=
    (ENNReal.lt_ofReal_iff_toReal_lt
      (ne_top_of_lt (hqP.trans_le le_top))).mp hqP
  have hπ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ πL :=
    (L.subtypeA.comp (orthogonalProjection L)).contDiff.contMDiff
  have hPinv : ContMDiffAt I 𝓘(ℝ, E) ∞ Fi.symm q :=
    Fi.symm.contMDiffOn.contMDiffAt (Fi.open_target.mem_nhds hqFi)
  have hPforward : ContMDiffAt 𝓘(ℝ, E) I ∞ Fi (πL (Fi.symm q)) :=
    Fi.contMDiffOn.contMDiffAt (Fi.open_source.mem_nhds hdom.1)
  have hPsmooth : ContMDiffAt I I ∞ P q :=
    hPforward.comp q (hπ.contMDiffAt.comp q hPinv)
  have hcoordnorm : ‖Fb.symm (P q)‖ < 9 * s := by rw [hcoord]; exact hwn
  exact ⟨hzT, hq1, hqFb, hqFi, Fi.map_target hqFi, hdom.1, hpiT,
    hPFi, hdom.2, hPiInv, hcoord, hphysical, hcoordnorm, hbq, hbP,
    hqP, hqPreal, hPsmooth⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

noncomputable section

open Bundle Manifold Set DifferentialGeometry Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The retained transition from the chart centered at the actual q=Fb z to
the fixed chart has one derivative comparison on the full closed 12*s ball.
All center identities and the finite inverse radius are derived. -/
private theorem retained_intrinsic_average_transition_window
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ x ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
    ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Fb.source = ball (0 : E) (2 * ρ) →
    Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
    ∀ z ∈ closedBall (0 : E) s,
    let q := Fb z
    ∀ Fq : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Fq.source = ball (0 : E) (2 * ρ) →
    Fq.target = riemannianBallOf g q (2 * ρ) → Fq.toFun = framedExpMap g q →
    let T := Fq.trans Fb.symm
    let a := Fq.symm b
    let η := 9216 * K ^ 2 * s ^ 2
    0 ≤ η ∧ η ≤ 1 / 64 ∧ 12 * s ≤ ρ / 4 ∧
      q ∈ riemannianBallOf g p 1 ∧ z ∈ Fb.source ∧
      riemannianEDistOf g q b ≤ ENNReal.ofReal s ∧
      (riemannianEDistOf g q b).toReal ≤ s ∧
      Fb.symm q = z ∧ Fq 0 = q ∧
      (0 : E) ∈ T.source ∧ T 0 = z ∧ T.symm z = 0 ∧
      a ∈ T.source ∧ Fq a = b ∧ T a = 0 ∧
      ‖a‖ = (riemannianEDistOf g q b).toReal ∧ ‖a‖ ≤ s ∧
      normalFrame g q a ∈ expDomain g q ∧
      ∃ A : E ≃ₗᵢ[ℝ] E, ∀ w ∈ closedBall (0 : E) (12 * s),
        w ∈ T.source ∧
        ‖fderiv ℝ T w - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  dsimp only
  intro b hb s hs hsρ Fb hbsrc hbtgt hFb z hz Fq hqsrc hqtgt hFq
  let q := Fb z
  let T := Fq.trans Fb.symm
  let a := Fq.symm b
  let η := 9216 * K ^ 2 * s ^ 2
  have hη₀ : 0 ≤ η := by dsimp only [η]; positivity
  have hs12 : 12 * s ≤ ρ / 4 := by linarith
  have hK12 : K * (12 * s) ≤ 1 / 64 := by
    have hm := mul_le_mul_of_nonneg_left hs12 hK
    nlinarith
  have hη : η ≤ 1 / 64 := by
    have hbnd := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 12 * s))
      (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hK12
    have heq : η = 64 * (K * (12 * s)) ^ 2 := by dsimp only [η]; ring
    rw [heq]
    nlinarith
  have hzn : ‖z‖ ≤ s := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hzFb : z ∈ Fb.source := by
    rw [hbsrc, mem_ball, dist_zero_right]
    exact hzn.trans_lt (by linarith : s < 2 * ρ)
  have hinjb : InjOn (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    rw [← hbsrc, ← hFb]
    exact Fb.injOn
  have hbq : riemannianEDistOf g b q ≤ ENNReal.ofReal s := by
    have hd := riemannianEDistOf_expMap_le g b
      (exp_dom_of_inj g b hinjb (hbsrc ▸ hzFb))
    rw [normalFrame_sqrt] at hd
    change riemannianEDistOf g b (framedExpMap g b z) ≤ _ at hd
    rw [← hFb] at hd
    exact hd.trans (ENNReal.ofReal_le_ofReal hzn)
  have hqb : riemannianEDistOf g q b ≤ ENNReal.ofReal s := by
    rw [riemannianEDistOf_comm g q b]
    exact hbq
  have hqbreal : (riemannianEDistOf g q b).toReal ≤ s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hqb
    simpa only [ENNReal.toReal_ofReal hs.le] using h
  have hq1 : q ∈ riemannianBallOf g p 1 := by
    calc riemannianEDistOf g p q
        ≤ riemannianEDistOf g p b + riemannianEDistOf g b q :=
          riemannianEDistOf_triangle g p b q
      _ ≤ ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal s := add_le_add hb.le hbq
      _ = ENNReal.ofReal (3 / 4 + s) :=
          (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) hs.le).symm
      _ < ENNReal.ofReal (1 : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hbnear : b ∈ riemannianClosedBallOf g q (ρ / 4) :=
    hqb.trans (ENNReal.ofReal_le_ofReal (by linarith : s ≤ ρ / 4))
  have hqFb : q ∈ Fb.target := Fb.map_source hzFb
  have hbFq : b ∈ Fq.target := by
    rw [hqtgt]
    exact hqb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith : s < 2 * ρ))
  have hbzero : (0 : E) ∈ Fb.source := by
    rw [hbsrc]
    simpa only [mem_ball, dist_self] using (show 0 < 2 * ρ by positivity)
  have hqzero : (0 : E) ∈ Fq.source := by
    rw [hqsrc]
    simpa only [mem_ball, dist_self] using (show 0 < 2 * ρ by positivity)
  have hFb0 : Fb (0 : E) = b := by
    rw [hFb, framedExpMap_apply, map_zero, expMap_zero]
  have hFq0 : Fq (0 : E) = q := by
    rw [hFq, framedExpMap_apply, map_zero, expMap_zero]
  have hbinv : Fb.symm q = z := Fb.left_inv hzFb
  have hzeroT : (0 : E) ∈ T.source := by
    change (0 : E) ∈ Fq.source ∧ Fq 0 ∈ Fb.target
    exact ⟨hqzero, hFq0.symm ▸ hqFb⟩
  have hT0 : T (0 : E) = z := by
    change Fb.symm (Fq 0) = z
    rw [hFq0]
    exact hbinv
  have hTinv : T.symm z = 0 := by
    rw [← hT0]
    exact T.left_inv hzeroT
  have hasrc : a ∈ Fq.source := Fq.map_target hbFq
  have haend : Fq a = b := Fq.right_inv hbFq
  have hbFb : b ∈ Fb.target := hFb0 ▸ Fb.map_source hbzero
  have haT : a ∈ T.source := by
    change a ∈ Fq.source ∧ Fq a ∈ Fb.target
    exact ⟨hasrc, haend.symm ▸ hbFb⟩
  have hTa : T a = 0 := by
    change Fb.symm (Fq a) = 0
    rw [haend, ← hFb0]
    exact Fb.left_inv hbzero
  have hinjq : InjOn (framedExpMap g q) (ball (0 : E) (2 * ρ)) := by
    rw [← hqsrc, ← hFq]
    exact Fq.injOn
  have hlocq : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g q) (ball (0 : E) (2 * ρ)) := by
    intro w
    have hw : w.val ∈ Fq.source := hqsrc.symm ▸ w.2
    rw [← hFq]
    exact Fq.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hw
  have haexp : framedExpMap g q a = b := by
    rw [← hFq]
    exact haend
  have hanorm : ‖a‖ = (riemannianEDistOf g q b).toReal := by
    have hn := norm_eq_riemannianEDist_framedExpMap g q hinjq hlocq (hqsrc ▸ hasrc)
    change ‖a‖ = (riemannianEDistOf g q (framedExpMap g q a)).toReal at hn
    rwa [haexp] at hn
  have hadom : normalFrame g q a ∈ expDomain g q :=
    exp_dom_of_inj g q hinjq (hqsrc ▸ hasrc)
  obtain ⟨A, _, hcomparison⟩ := exists_retained_uniform_normal_chart_transition_comparison
    g p hK hι hinj hsec q hq1 b hbnear Fq Fb hqsrc hqtgt hFq hbsrc hbtgt hFb
  refine ⟨hη₀, hη, hs12, hq1, hzFb, hqb, hqbreal, hbinv, hFq0,
    hzeroT, hT0, hTinv, haT, haend, hTa, hanorm, hanorm.trans_le hqbreal, hadom,
    A, ?_⟩
  intro w hw
  have h := hcomparison (12 * s) (by positivity) hs12
    (hqbreal.trans (by linarith : s ≤ 12 * s)) w hw
  refine ⟨h.1, h.2.1.trans_eq ?_⟩
  ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Original uniform geometry controls the SAME full intrinsic average of
literal retained-chart affine projections in the supplied fixed chart.
The endpoint derivative budget and the transition estimate are derived.
Geometry and regularity of the assigned projections are needed only at
closed-active indices. -/
private theorem finite_log_average_normal_projections_fixed_chart_bounds_of_tsupport
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {c | c.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g c.1 c.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source, Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ c ∈ Φ.target,
        (⟨c.1, L c.1 c.2⟩ : TangentBundle I M) = Φ.symm c) →
      ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        ∀ z ∈ closedBall (0 : E) s,
        let q := Fb z
        ∀ Fq : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
          Fq.source = ball (0 : E) (2 * ρ) →
          Fq.target = riemannianBallOf g q (2 * ρ) → Fq.toFun = framedExpMap g q →
          ∀ {α : Type*} (indices : Finset α) (φ : α → M → ℝ) (xi : α → M)
            (Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
            (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)] (M₀ : ℝ),
            (∀ i ∈ indices, q ∈ tsupport (φ i) →
              riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
            (∀ i ∈ indices, q ∈ tsupport (φ i) →
              (Fi i).source = ball (0 : E) (2 * ρ) ∧
              (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
              (Fi i).toFun = framedExpMap g (xi i)) →
            (∀ i ∈ indices, q ∈ tsupport (φ i) →
              ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
            (∀ i ∈ indices, q ∈ tsupport (φ i) →
              ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) q) →
            (∀ i ∈ indices, q ∈ tsupport (φ i) → 0 ≤ φ i q) →
            (∑ i ∈ indices, φ i q ≤ 1) →
            s * (∑ i ∈ indices, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀ →
            let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
            let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
            let V : (x : M) → TangentSpace I x :=
              fun x => ∑ i ∈ indices, φ i x • L x (P i x)
            let Q : M → M := fun x => expMap (I := I) g x (V x)
            let Sb : E → E := fun w => Fb.symm (Q (Fb w))
            let σb : E → E := fun w => w + ∑ i ∈ indices,
              φ i (Fb w) • (Fb.symm (P i (Fb w)) - w)
            let η := 9216 * K ^ 2 * s ^ 2
            let ηp := 5184 * K ^ 2 * s ^ 2
            η ≤ 1 / 64 ∧ ηp ≤ 1 / 64 ∧ q ∈ riemannianBallOf g p 1 ∧
              z ∈ Fb.source ∧
              (∀ i ∈ indices, q ∈ tsupport (φ i) →
                q ∈ (Fi i).target ∧ (Fi i).symm q ∈ (Fi i).source ∧
                piL i ((Fi i).symm q) ∈ (Fi i).source ∧
                P i q ∈ (Fi i).target ∧ P i q ∈ Fb.target ∧
                (Fi i).symm (P i q) = piL i ((Fi i).symm q) ∧
                ‖Fb.symm (P i q)‖ < 9 * s ∧
                riemannianEDistOf g q (P i q) < ENNReal.ofReal (10 * s) ∧
                ContMDiffAt I I ∞ (P i) q) ∧
              Q q ∈ Fb.target ∧ Q q ∈ Fq.target ∧
              riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal (10 * s) ∧
              ContDiffAt ℝ 1 Sb z ∧ ‖Sb z - σb z‖ ≤ 20 * η * s ∧
              ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ ≤
                ((1 + η) * (200 * K ^ 2 * s ^ 2) +
                  2 * η * (1 + 2 * ηp / (1 - ηp))) / (1 - η) +
                  20 * η * M₀ := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb s hs hsρ Fb hbsrc hbtgt hFb z hz
    Fq hqsrc hqtgt hFq α indices φ xi Fi planes hplanes M₀ hxi hFi hoff hφ ha hsum hcutoff
  let q := Fb z
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x :=
    fun x => ∑ i ∈ indices, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let σb : E → E := fun w => w + ∑ i ∈ indices,
    φ i (Fb w) • (Fb.symm (P i (Fb w)) - w)
  let η := 9216 * K ^ 2 * s ^ 2
  let ηp := 5184 * K ^ 2 * s ^ 2
  let B := 1 + 2 * ηp / (1 - ηp)
  obtain ⟨hη₀, hη, _, hq1, hzFb, _, _, _, _, _, _, _, _, _, _, _, _, _,
      A, hwindow⟩ :=
    retained_intrinsic_average_transition_window
      g p hK hι hinj hsec b hb s hs hsρ Fb hbsrc hbtgt hFb z hz Fq hqsrc hqtgt hFq
  change 0 ≤ η at hη₀
  change η ≤ 1 / 64 at hη
  have hηp₀ : 0 ≤ ηp := by dsimp only [ηp]; positivity
  have hηple : ηp ≤ η := by
    have hprod : 0 ≤ K ^ 2 * s ^ 2 := mul_nonneg (sq_nonneg K) (sq_nonneg s)
    dsimp only [ηp, η]
    nlinarith
  have hηp : ηp ≤ 1 / 64 := hηple.trans hη
  have hdenp : 0 < 1 - ηp := by linarith
  have hB : 1 ≤ B := by
    have hquot : 0 ≤ 2 * ηp / (1 - ηp) :=
      div_nonneg (mul_nonneg (by norm_num) hηp₀) hdenp.le
    dsimp only [B]
    linarith
  have hphysical (i : α) (hi : i ∈ indices) (hqi : q ∈ tsupport (φ i)) :
      q ∈ (Fi i).target ∧ (Fi i).symm q ∈ (Fi i).source ∧
      piL i ((Fi i).symm q) ∈ (Fi i).source ∧
      P i q ∈ (Fi i).target ∧ P i q ∈ Fb.target ∧
      (Fi i).symm (P i q) = piL i ((Fi i).symm q) ∧
      ‖Fb.symm (P i q)‖ < 9 * s ∧
      riemannianEDistOf g q (P i q) < ENNReal.ofReal (10 * s) ∧
      ContMDiffAt I I ∞ (P i) q := by
    obtain ⟨hisrc, hitgt, hFii⟩ := hFi i hi hqi
    obtain ⟨_, _, _, hqin, hinv, hpdom, _, hPFi, hPFb, hpinv, _, _, hpn,
        _, _, hpd, _, hPC⟩ :=
      retained_normal_projection_physical_domains
        g p hK hι hinj hsec b hb s hs hsρ (xi i) (hxi i hi hqi)
        Fb (Fi i) hbsrc hbtgt hFb hisrc hitgt hFii (planes i) (hoff i hi hqi) z hz
    exact ⟨hqin, hinv, hpdom, hPFi, hPFb, hpinv, hpn, hpd, hPC⟩
  have hPdiff (i : α) (hi : i ∈ indices) (hqi : q ∈ tsupport (φ i)) :
      ContMDiffAt I I 1 (P i) q :=
    (hphysical i hi hqi).2.2.2.2.2.2.2.2.of_le (by norm_num)
  have hPdist (i : α) (hi : i ∈ indices) (hqi : q ∈ tsupport (φ i)) :
      riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal (10 * s) :=
    (hphysical i hi hqi).2.2.2.2.2.2.2.1.le
  have hendpoint (i : α) (hi : i ∈ indices) (hqi : q ∈ tsupport (φ i)) :
      ‖fderiv ℝ (fun w => Fb.symm (P i (Fb w))) z‖ ≤ B := by
    obtain ⟨hisrc, hitgt, hFii⟩ := hFi i hi hqi
    have hb1 : b ∈ riemannianBallOf g p 1 :=
      hb.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 4 : ℝ) ≤ 1))
    have hxine : xi i ∈ riemannianClosedBallOf g b (ρ / 4) :=
      (hxi i hi hqi).trans (ENNReal.ofReal_le_ofReal (by linarith : s ≤ ρ / 4))
    have hxireal : (riemannianEDistOf g b (xi i)).toReal ≤ s := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hxi i hi hqi)
      simpa only [ENNReal.toReal_ofReal hs.le] using hh
    obtain ⟨Ai, _, _, _, _, hscale⟩ :=
      exists_retained_uniform_normal_conjugated_affineProjection_bounds
        g p hK hι hinj hsec b hb1 (xi i) hxine Fb (Fi i)
        hbsrc hbtgt hFb hisrc hitgt hFii
    obtain ⟨_, _, _, _, hprojection⟩ :=
      hscale s hs (by linarith : 36 * s ≤ ρ) hxireal
    obtain ⟨_, _, _, _, _, _, _, herror⟩ :=
      hprojection (planes i) (hoff i hi hqi) z hz
    let C : E →L[ℝ] E := Ai.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((planes i).direction.starProjection.comp
        Ai.toContinuousLinearEquiv.toContinuousLinearMap)
    have hC : ‖C‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      change ‖Ai.symm ((planes i).direction.starProjection (Ai w))‖ ≤ 1 * ‖w‖
      rw [Ai.symm.norm_map, one_mul]
      exact ((planes i).direction.norm_starProjection_apply_le (Ai w)).trans_eq
        (Ai.norm_map w)
    change ‖fderiv ℝ (fun w => Fb.symm (P i (Fb w))) z - C‖ ≤
      2 * ηp / (1 - ηp) at herror
    calc
      ‖fderiv ℝ (fun w => Fb.symm (P i (Fb w))) z‖
          ≤ ‖fderiv ℝ (fun w => Fb.symm (P i (Fb w))) z - C‖ + ‖C‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ 2 * ηp / (1 - ηp) + 1 := add_le_add herror hC
      _ = B := by dsimp only [B]; ring
  have hcutoff10 :
      (10 * s) * (∑ i ∈ indices, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ 10 * M₀ := by
    calc
      (10 * s) * (∑ i ∈ indices, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖)
          = 10 * (s * (∑ i ∈ indices, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖)) := by
        ring
      _ ≤ 10 * M₀ := mul_le_mul_of_nonneg_left hcutoff (by norm_num)
  obtain ⟨_, hQb, hQq, hQdist, hSb, hvalue, hderiv⟩ :=
    finite_log_average_fixed_chart_bounds_of_tsupport
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      q z (2 * ρ) (10 * s) (12 * s) hq1
      (by linarith) (by positivity) (by linarith) (by linarith)
      Fq Fb hqsrc hqtgt (fun u _ => congrFun hFq u)
      hzFb rfl A η B (10 * M₀) hη₀ (by linarith) hB (by linarith)
      (fun u hu => (hwindow u hu).1) (fun u hu => (hwindow u hu).2)
      indices φ P hφ hPdiff ha hsum hPdist hendpoint hcutoff10
  change Q q ∈ Fb.target at hQb
  change Q q ∈ Fq.target at hQq
  change riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal (10 * s) at hQdist
  change ContDiffAt ℝ 1 Sb z at hSb
  change ‖Sb z - σb z‖ ≤ 2 * η * (10 * s) at hvalue
  change ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ ≤
    ((1 + η) * (2 * K ^ 2 * (10 * s) ^ 2) + 2 * η * B) / (1 - η) +
      2 * η * (10 * M₀) at hderiv
  refine ⟨hη, hηp, hq1, hzFb, hphysical, hQb, hQq, hQdist, hSb, ?_, ?_⟩
  · calc
      ‖Sb z - σb z‖ ≤ 2 * η * (10 * s) := hvalue
      _ = 20 * η * s := by ring
  · calc
      ‖fderiv ℝ Sb z - fderiv ℝ σb z‖
          ≤ ((1 + η) * (2 * K ^ 2 * (10 * s) ^ 2) + 2 * η * B) / (1 - η) +
              2 * η * (10 * M₀) := hderiv
      _ = ((1 + η) * (200 * K ^ 2 * s ^ 2) +
            2 * η * (1 + 2 * ηp / (1 - ηp))) / (1 - η) + 20 * η * M₀ := by
        dsimp only [B]
        ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Curvature

private theorem normal_patch_rational_error_le
    {κ M₀ η ηp : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M₀)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 64) (hηeq : η = 9216 * κ)
    (hηp₀ : 0 ≤ ηp) (hηp : ηp ≤ 1 / 64) :
    ((1 + η) * (200 * κ) + 2 * η * (1 + 2 * ηp / (1 - ηp))) / (1 - η) +
      20 * η * M₀ ≤ 200000 * (1 + M₀) * κ := by
  let B := 1 + 2 * ηp / (1 - ηp)
  let N := (1 + η) * (200 * κ) + 2 * η * B
  have hden : 0 < 1 - η := by linarith
  have hdenp : 0 < 1 - ηp := by linarith
  have hquot₀ : 0 ≤ 2 * ηp / (1 - ηp) :=
    div_nonneg (mul_nonneg (by norm_num) hηp₀) hdenp.le
  have hquot : 2 * ηp / (1 - ηp) ≤ 1 := by
    apply (div_le_iff₀ hdenp).mpr
    linarith
  have hB₀ : 0 ≤ B := by dsimp only [B]; linarith
  have hB : B ≤ 2 := by dsimp only [B]; linarith
  have hN₀ : 0 ≤ N := by dsimp only [N]; positivity
  have hN : N ≤ 400 * κ + 4 * η := by
    calc
      N ≤ 2 * (200 * κ) + (2 * η) * 2 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 2) (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = 400 * κ + 4 * η := by ring
  have hfrac : N / (1 - η) ≤ 2 * N := by
    apply (div_le_iff₀ hden).mpr
    have hp := mul_nonneg hN₀ (show 0 ≤ 1 - 2 * η by linarith)
    nlinarith
  change N / (1 - η) + 20 * η * M₀ ≤ _
  calc
    N / (1 - η) + 20 * η * M₀
        ≤ 2 * (400 * κ + 4 * η) + 20 * η * M₀ :=
      add_le_add
        (hfrac.trans (mul_le_mul_of_nonneg_left hN (by norm_num))) le_rfl
    _ ≤ 200000 * (1 + M₀) * κ := by
      rw [hηeq]
      nlinarith [mul_nonneg hM hκ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Original uniform geometry controls the same full intrinsic average at a
single queried point of a retained normal chart. Only closed-active data at
that physical point are required. The auxiliary centered chart is constructed
internally. Actual domains, physical C1 regularity and the physical-scale
value/derivative errors are derived without assumptions on the whole ball. -/
theorem finite_log_average_normal_patch_bounds_at_of_tsupport
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {c | c.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g c.1 c.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source, Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ c ∈ Φ.target,
        (⟨c.1, L c.1 c.2⟩ : TangentBundle I M) = Φ.symm c) →
      ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        ∀ {α : Type*} (indices : Finset α) (φ : α → M → ℝ) (xi : α → M)
          (Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
          (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)] (M₀ : ℝ),
          ∀ z ∈ closedBall (0 : E) s,
          (∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            (Fi i).source = ball (0 : E) (2 * ρ) ∧
            (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
            (Fi i).toFun = framedExpMap g (xi i)) →
          (∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z)) →
          (∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            0 ≤ φ i (Fb z)) →
          (∑ i ∈ indices, φ i (Fb z) ≤ 1) →
          s * (∑ i ∈ indices, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀ →
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ indices, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let Sb : E → E := fun w => Fb.symm (Q (Fb w))
          let σb : E → E := fun w => w + ∑ i ∈ indices,
            φ i (Fb w) • (Fb.symm (P i (Fb w)) - w)
          let q := Fb z;
            q ∈ riemannianBallOf g p 1 ∧ z ∈ Fb.source ∧
              (∀ i ∈ indices, q ∈ tsupport (φ i) →
                q ∈ (Fi i).target ∧ (Fi i).symm q ∈ (Fi i).source ∧
                piL i ((Fi i).symm q) ∈ (Fi i).source ∧
                P i q ∈ (Fi i).target ∧ P i q ∈ Fb.target ∧
                (Fi i).symm (P i q) = piL i ((Fi i).symm q) ∧
                ‖Fb.symm (P i q)‖ < 9 * s ∧
                riemannianEDistOf g q (P i q) < ENNReal.ofReal (10 * s) ∧
                ContMDiffAt I I ∞ (P i) q) ∧
              Q q ∈ Fb.target ∧ Q q ∈ riemannianBallOf g q (2 * ρ) ∧
              riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal (10 * s) ∧
              ContMDiffAt I I 1 Q q ∧ ContDiffAt ℝ 1 Sb z ∧
              ‖Sb z - σb z‖ ≤ 200000 * K ^ 2 * s ^ 3 ∧
              ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ ≤
                200000 * (1 + M₀) * K ^ 2 * s ^ 2 := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb s hs hsρ Fb hbsrc hbtgt hFb
    α indices φ xi Fi planes hplanes M₀ z hz hxi hFi hoff hφ ha hsum hcutoff
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x :=
    fun x => ∑ i ∈ indices, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let σb : E → E := fun w => w + ∑ i ∈ indices,
    φ i (Fb w) • (Fb.symm (P i (Fb w)) - w)
  let η := 9216 * K ^ 2 * s ^ 2
  let ηp := 5184 * K ^ 2 * s ^ 2
  let κ := K ^ 2 * s ^ 2
  have hκ : 0 ≤ κ := mul_nonneg (sq_nonneg K) (sq_nonneg s)
  have hη₀ : 0 ≤ η := by dsimp only [η]; positivity
  have hηp₀ : 0 ≤ ηp := by dsimp only [ηp]; positivity
  have hηeq : η = 9216 * κ := by dsimp only [η, κ]; ring
  have hM : 0 ≤ M₀ :=
    (mul_nonneg hs.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hcutoff
  obtain ⟨hρ, _, hgeometry⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_uniform_ball g p hK hι hinj hsec
  have hb1 : b ∈ riemannianBallOf g p 1 :=
    hb.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hinjb : InjOn (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    rw [← hbsrc, ← hFb]
    exact Fb.injOn
  have hzn : ‖z‖ ≤ s := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hzFb : z ∈ Fb.source := by
    rw [hbsrc, mem_ball, dist_zero_right]
    exact hzn.trans_lt (by linarith : s < 2 * ρ)
  have hbq : riemannianEDistOf g b (Fb z) ≤ ENNReal.ofReal s := by
    have hd := riemannianEDistOf_expMap_le g b
      (exp_dom_of_inj g b hinjb (hbsrc ▸ hzFb))
    rw [normalFrame_sqrt] at hd
    change riemannianEDistOf g b (framedExpMap g b z) ≤ ENNReal.ofReal ‖z‖ at hd
    rw [← hFb] at hd
    exact hd.trans (ENNReal.ofReal_le_ofReal hzn)
  obtain ⟨_, _, _, _, _, _, _, hinjq4, hlocq4, _⟩ :=
    hgeometry b hb1 (Fb z) s hs.le (by linarith : s ≤ ρ) hbq
  have hsub : ball (0 : E) (2 * ρ) ⊆ ball (0 : E) (4 * ρ) :=
    ball_subset_ball (by linarith)
  have hinjq : InjOn (framedExpMap g (Fb z)) (ball (0 : E) (2 * ρ)) :=
    hinjq4.mono hsub
  have hlocq : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (Fb z)) (ball (0 : E) (2 * ρ)) := by
    intro w
    exact hlocq4 ⟨w.1, hsub w.2⟩
  obtain ⟨Fq, hqsrc, hqtgt, hFq, _⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball
      g (Fb z) (by positivity : 0 < 2 * ρ) hinjq hlocq
  obtain ⟨hη, hηp, hq1, hzsource, hphysical, hQb, hQq, hQdist,
      hSb, hvalue, hderiv⟩ :=
    finite_log_average_normal_projections_fixed_chart_bounds_of_tsupport
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb s hs hsρ Fb hbsrc hbtgt hFb z hz Fq hqsrc hqtgt hFq
      indices φ xi Fi planes M₀ hxi hFi hoff
      hφ ha hsum hcutoff
  change η ≤ 1 / 64 at hη
  change ηp ≤ 1 / 64 at hηp
  change Q (Fb z) ∈ Fb.target at hQb
  change Q (Fb z) ∈ Fq.target at hQq
  change riemannianEDistOf g (Fb z) (Q (Fb z)) ≤ ENNReal.ofReal (10 * s) at hQdist
  change ContDiffAt ℝ 1 Sb z at hSb
  change ‖Sb z - σb z‖ ≤ 20 * η * s at hvalue
  change ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ ≤
    ((1 + η) * (200 * K ^ 2 * s ^ 2) +
      2 * η * (1 + 2 * ηp / (1 - ηp))) / (1 - η) + 20 * η * M₀ at hderiv
  have hPC1 (i : α) (hi : i ∈ indices) (hqi : Fb z ∈ tsupport (φ i)) :
      ContMDiffAt I I 1 (P i) (Fb z) := by
    obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := hphysical i hi hqi
    exact hc.of_le (by norm_num)
  have hPdist (i : α) (hi : i ∈ indices) (hqi : Fb z ∈ tsupport (φ i)) :
      riemannianEDistOf g (Fb z) (P i (Fb z)) ≤ ENNReal.ofReal (10 * s) := by
    obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := hphysical i hi hqi
    exact hd.le
  have hVsource : (⟨Fb z, V (Fb z)⟩ : TangentBundle I M) ∈ Φ.source :=
    (norm_finite_log_average_frozen_error_le_on_uniform_ball_of_tsupport
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      indices φ P (Fb z) hq1 (10 * s) (by positivity) (by linarith)
      (fun i hi hqi => (hφ i hi hqi).mdifferentiableAt (by norm_num))
      (fun i hi hqi => (hPC1 i hi hqi).mdifferentiableAt (by norm_num))
      ha hsum hPdist).1
  have hpointRaw (i : α) (hi : i ∈ indices) (hqi : Fb z ∈ tsupport (φ i)) :
      (Fb z, P i (Fb z)) ∈ Φ.target := by
    rw [htarget]
    refine ⟨hq1.trans_le (ENNReal.ofReal_le_ofReal (by norm_num)),
      (hPdist i hi hqi).trans_lt ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 4 * ρ)).mpr
      (by linarith : 10 * s < 4 * ρ)
  have hQC1 : ContMDiffAt I I 1 Q (Fb z) :=
    (contMDiffAt_finite_log_average_of_tsupport g (n := 1) (by norm_num)
      Φ hforward L htotal indices φ P hφ hPC1 hpointRaw hVsource).2.1
  refine ⟨hq1, hzsource, hphysical, hQb, hqtgt ▸ hQq, hQdist, hQC1, hSb, ?_, ?_⟩
  · calc
      ‖Sb z - σb z‖ ≤ 20 * η * s := hvalue
      _ = 184320 * (K ^ 2 * s ^ 3) := by dsimp only [η]; ring
      _ ≤ 200000 * (K ^ 2 * s ^ 3) :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (sq_nonneg K) (pow_nonneg hs.le 3))
      _ = 200000 * K ^ 2 * s ^ 3 := by ring
  · have hEc : 200 * K ^ 2 * s ^ 2 = 200 * κ := by dsimp only [κ]; ring
    rw [hEc] at hderiv
    calc
      ‖fderiv ℝ Sb z - fderiv ℝ σb z‖
          ≤ ((1 + η) * (200 * κ) +
              2 * η * (1 + 2 * ηp / (1 - ηp))) / (1 - η) + 20 * η * M₀ := hderiv
      _ ≤ 200000 * (1 + M₀) * κ :=
        normal_patch_rational_error_le hκ hM hη₀ hη hηeq hηp₀ hηp
      _ = 200000 * (1 + M₀) * K ^ 2 * s ^ 2 := by dsimp only [κ]; ring

/-- A fixed patch, full finite weights, and retained normal affine projections
define one actual intrinsic map. Original geometry gives its uniform value
and derivative bounds at every closed-ball point, and C1 regularity on the
physical open patch. No auxiliary centered chart appears in the interface. -/
theorem finite_log_average_normal_patch_bounds_of_tsupport
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {c | c.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g c.1 c.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source, Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ c ∈ Φ.target,
        (⟨c.1, L c.1 c.2⟩ : TangentBundle I M) = Φ.symm c) →
      ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        ∀ {α : Type*} (indices : Finset α) (φ : α → M → ℝ) (xi : α → M)
          (Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
          (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)] (M₀ : ℝ),
          (∀ z ∈ closedBall (0 : E) s, ∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ z ∈ closedBall (0 : E) s, ∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            (Fi i).source = ball (0 : E) (2 * ρ) ∧
            (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
            (Fi i).toFun = framedExpMap g (xi i)) →
          (∀ z ∈ closedBall (0 : E) s, ∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ z ∈ closedBall (0 : E) s, ∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z)) →
          (∀ z ∈ closedBall (0 : E) s, ∀ i ∈ indices, Fb z ∈ tsupport (φ i) →
            0 ≤ φ i (Fb z)) →
          (∀ z ∈ closedBall (0 : E) s, ∑ i ∈ indices, φ i (Fb z) ≤ 1) →
          (∀ z ∈ closedBall (0 : E) s,
            s * (∑ i ∈ indices, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀) →
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ indices, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let Sb : E → E := fun w => Fb.symm (Q (Fb w))
          let σb : E → E := fun w => w + ∑ i ∈ indices,
            φ i (Fb w) • (Fb.symm (P i (Fb w)) - w)
          (∀ z ∈ closedBall (0 : E) s,
            let q := Fb z
            q ∈ riemannianBallOf g p 1 ∧ z ∈ Fb.source ∧
              (∀ i ∈ indices, q ∈ tsupport (φ i) →
                q ∈ (Fi i).target ∧ (Fi i).symm q ∈ (Fi i).source ∧
                piL i ((Fi i).symm q) ∈ (Fi i).source ∧
                P i q ∈ (Fi i).target ∧ P i q ∈ Fb.target ∧
                (Fi i).symm (P i q) = piL i ((Fi i).symm q) ∧
                ‖Fb.symm (P i q)‖ < 9 * s ∧
                riemannianEDistOf g q (P i q) < ENNReal.ofReal (10 * s) ∧
                ContMDiffAt I I ∞ (P i) q) ∧
              Q q ∈ Fb.target ∧ Q q ∈ riemannianBallOf g q (2 * ρ) ∧
              riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal (10 * s) ∧
              ContDiffAt ℝ 1 Sb z ∧
              ‖Sb z - σb z‖ ≤ 200000 * K ^ 2 * s ^ 3 ∧
              ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ ≤
                200000 * (1 + M₀) * K ^ 2 * s ^ 2) ∧
            ContDiffOn ℝ 1 Sb (ball (0 : E) s) ∧
            MapsTo Q (Fb '' ball (0 : E) s) Fb.target ∧
            ContMDiffOn I I 1 Q (Fb '' ball (0 : E) s) := by
  classical
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb s hs hsρ Fb hbsrc hbtgt hFb
    α indices φ xi Fi planes hplanes M₀ hxi hFi hoff hφ ha hsum hcutoff
  have hpoint (z : E) (hz : z ∈ closedBall (0 : E) s) :=
    finite_log_average_normal_patch_bounds_at_of_tsupport
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb s hs hsρ Fb hbsrc hbtgt hFb indices φ xi Fi planes M₀ z hz
      (hxi z hz) (hFi z hz) (hoff z hz) (hφ z hz) (ha z hz)
      (hsum z hz) (hcutoff z hz)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hq, hsrc, hactive, hQtgt, hQball, hdist, _, hSb, hv, hd⟩ := hpoint z hz
    exact ⟨hq, hsrc, hactive, hQtgt, hQball, hdist, hSb, hv, hd⟩
  · intro z hz
    obtain ⟨_, _, _, _, _, _, _, hSb, _, _⟩ := hpoint z (ball_subset_closedBall hz)
    exact hSb.contDiffWithinAt
  · rintro q ⟨z, hz, rfl⟩
    obtain ⟨_, _, _, hQtgt, _, _, _, _, _, _⟩ := hpoint z (ball_subset_closedBall hz)
    exact hQtgt
  · rintro q ⟨z, hz, rfl⟩
    obtain ⟨_, _, _, _, _, _, hQC1, _, _, _⟩ := hpoint z (ball_subset_closedBall hz)
    exact hQC1.contMDiffWithinAt

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
