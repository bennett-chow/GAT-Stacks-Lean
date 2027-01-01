/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicRadialCutoff
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import HarmonicMaps.Geometry.Riemannian.FramedExponentialNormBounds
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Normed.UniformPacking
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Bundle.PartialMfderiv.Composition
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Physical overlap and a retained-chart derivative budget

Supplied separated centers determine one physical cutoff family. A local
normal chart is used only to count closed supports through a query point.
Every supplied retained chart pulls back the same raw and normalized
weights. The bounds use no ambient-volume or total-cardinality estimate.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian
open NormalCoordinates Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem cutoff_uniform_normal_geometry
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    0 < ρ ∧ ρ ≤ 1 / 16 ∧ K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 64 ∧
      ∀ x ∈ riemannianBallOf g p (3 / 2),
        InjOn (framedExpMap g x) (Metric.ball (0 : E) (2 * ρ)) ∧
        ∀ y ∈ riemannianBallOf g x (2 * ρ), ∀ v w : TangentSpace I y,
          LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2 := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, hρ1, hgeo⟩ :=
    squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  change 0 < ρ at hρ
  change ρ ≤ 1 / 16 at hρ1
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 64 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  refine ⟨hρ, hρ1, hsmall, ?_⟩
  intro x hx
  refine ⟨injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g x
    (((ENNReal.ofReal_lt_ofReal_iff hι).mpr (by linarith : 2 * ρ < ι)).trans_le
      (hinj x hx)), ?_⟩
  intro y hy
  apply hsec y ((hgeo x hx).1 ?_)
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem cutoff_normal_chart_mfderiv_bound
    (g : SmoothRiemannianMetric I M) (x : M) {K R : ℝ} (hR : 0 < R)
    (hinj : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hsec : ∀ y ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2)
    (F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : F.source = Metric.ball (0 : E) R) (hF : F.toFun = framedExpMap g x)
    {z : E} (hz : z ∈ F.source) (w : E) :
    Real.sqrt (g.inner (F z) (mfderiv 𝓘(ℝ, E) I F z w)
      (mfderiv 𝓘(ℝ, E) I F z w)) ≤ (161 / 160 : ℝ) * ‖w‖ := by
  have hzn : ‖z‖ ≤ R := by
    have hzball : z ∈ Metric.ball (0 : E) R := hsrc ▸ hz
    exact (show ‖z‖ < R from by simpa only [Metric.mem_ball, dist_zero_right]
      using hzball).le
  have hδ : (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) ≤ 1 / 160 := by
    have hn := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg z) hR.le).mpr hzn) (sq_nonneg K)
    nlinarith
  have hb := (mfderiv_framedExpMap_norm_bounds_of_sectional_bound g x hinj
    (by linarith : K ^ 2 * R ^ 2 ≤ 1 / 2) hsec z (hsrc ▸ hz) w).2
  have hFeq : (F : E → M) = framedExpMap g x := hF
  rw [hFeq]
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem cutoff_chart_edist_bound
    (g : SmoothRiemannianMetric I M)
    (F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {R : ℝ}
    (hsrc : F.source = Metric.ball (0 : E) R)
    (hA : ∀ z ∈ F.source, ∀ w : E,
      Real.sqrt (g.inner (F z) (mfderiv 𝓘(ℝ, E) I F z w)
        (mfderiv 𝓘(ℝ, E) I F z w)) ≤ (161 / 160 : ℝ) * ‖w‖)
    {z w : E} (hz : z ∈ F.source) (hw : w ∈ F.source) :
    riemannianEDistOf g (F z) (F w) ≤ ENNReal.ofReal ((161 / 160 : ℝ) * dist z w) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hs : ∀ a ∈ F.source, ∀ v : E,
      ‖mfderivWithin 𝓘(ℝ, E) I F F.source a v‖ₑ ≤
        ENNReal.ofReal ((161 / 160 : ℝ) * ‖v‖) := by
    intro a ha v
    rw [mfderivWithin_of_mem_nhds (F.open_source.mem_nhds ha),
      ← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (hA a ha v)
  have hconv : Convex ℝ F.source := by rw [hsrc]; exact convex_ball _ _
  exact DifferentialGeometry.riemannianEDist_le_of_mfderivWithin_le
    (F.contMDiffOn_toFun.of_le (by norm_num)) (Subset.refl F.source) hs
    (hconv.segment_subset hz hw)

open Classical in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Genuine separation of the physical centers bounds the number of closed
supports through every ambient point. No finite covering or volume hypothesis
is required, and the empty active family is included. -/
theorem intrinsicRadialCutoff_overlap_le
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ r : ℝ, 0 < r → r ≤ ρ / 4 →
    ∀ {α : Type*} (J : Finset α) (xi : α → M),
      (∀ i ∈ J, xi i ∈ riemannianBallOf g p 1) →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        ENNReal.ofReal (r / 5) < riemannianEDistOf g (xi i) (xi j)) →
      ∀ q : M,
        ((J.filter (fun i => q ∈ tsupport (intrinsicRadialCutoff g (xi i) ρ r))).card : ℝ)
          ≤ (42 : ℝ) ^ Module.finrank ℝ E := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, hρ1, hsmall, hgeo⟩ := cutoff_uniform_normal_geometry g p hK hι hinj hsec
  change 0 < ρ at hρ
  change ρ ≤ 1 / 16 at hρ1
  dsimp only
  intro r hr hrρ α J xi hxi hsep q
  let A := J.filter (fun i => q ∈ tsupport (intrinsicRadialCutoff g (xi i) ρ r))
  change (A.card : ℝ) ≤ _
  by_cases hnonempty : A.Nonempty
  · obtain ⟨_, _, hb⟩ := exists_intrinsicRadialCutoff_uniform_bounds (I := I) (M := M)
    have hxi3 (i : α) (hi : i ∈ J) : xi i ∈ riemannianBallOf g p (3 / 2) :=
      (hxi i hi).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
    have hsupp (i : α) (hi : i ∈ A) :
        q ∈ riemannianClosedBallOf g (xi i) (4 * r) :=
      (hb g p hK hι hinj hsec r hr hrρ (xi i)
        (hxi3 i (Finset.mem_filter.mp hi).1)).2.2.1 (Finset.mem_filter.mp hi).2
    obtain ⟨i₀, hi₀⟩ := hnonempty
    have hq3 : q ∈ riemannianBallOf g p (3 / 2) := by
      calc riemannianEDistOf g p q
          ≤ riemannianEDistOf g p (xi i₀) + riemannianEDistOf g (xi i₀) q :=
            riemannianEDistOf_triangle g p (xi i₀) q
        _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (4 * r) :=
          ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsupp i₀ hi₀))
            (hxi i₀ (Finset.mem_filter.mp hi₀).1) (hsupp i₀ hi₀)
        _ = ENNReal.ofReal (1 + 4 * r) :=
          (ENNReal.ofReal_add zero_le_one (by positivity)).symm
        _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
    have hi := (hgeo q hq3).1
    have hk := (hgeo q hq3).2
    have hloc := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g q hi
      (show K ^ 2 * (2 * ρ) ^ 2 < (Real.pi / 2) ^ 2 from by
        nlinarith [Real.pi_gt_three]) hk
    obtain ⟨F, hsrc, htgt, hF, hnorm⟩ := exists_framedExpMap_partialDiffeomorph_on_ball
      g q (by positivity : 0 < 2 * ρ) hi hloc
    have hbound : ∀ z ∈ F.source, ∀ w : E,
        Real.sqrt (g.inner (F z) (mfderiv 𝓘(ℝ, E) I F z w)
          (mfderiv 𝓘(ℝ, E) I F z w)) ≤ (161 / 160 : ℝ) * ‖w‖ :=
      fun _ hz w => cutoff_normal_chart_mfderiv_bound g q (by positivity) hi hsmall hk
        F hsrc hF hz w
    let v : α → E := fun i => F.symm (xi i)
    have htarget (i : α) (hiA : i ∈ A) : xi i ∈ F.target := by
      rw [htgt]
      have hd : riemannianEDistOf g q (xi i) ≤ ENNReal.ofReal (4 * r) := by
        rw [riemannianEDistOf_comm g q (xi i)]
        exact hsupp i hiA
      exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr
        (by linarith : 4 * r < 2 * ρ))
    have hsource (i : α) (hiA : i ∈ A) : v i ∈ F.source := F.map_target (htarget i hiA)
    have hvnorm (i : α) (hiA : i ∈ A) : ‖v i‖ ≤ 4 * r := by
      have hball : xi i ∈ riemannianBallOf g q (2 * ρ) := htgt ▸ htarget i hiA
      rw [(hnorm (xi i) hball).1]
      apply (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt hball) (by positivity)).mp
      rw [riemannianEDistOf_comm g q (xi i)]
      exact hsupp i hiA
    have hvright (i : α) (hiA : i ∈ A) : F (v i) = xi i := F.right_inv (htarget i hiA)
    have hvinj : Set.InjOn v (A : Set α) := by
      intro i hiA j hjA hij
      by_contra hne
      have heq : xi i = xi j := (hvright i hiA).symm.trans
        ((congrArg F hij).trans (hvright j hjA))
      have hh := hsep i (Finset.mem_filter.mp hiA).1 j (Finset.mem_filter.mp hjA).1 hne
      rw [heq, riemannianEDistOf_self] at hh
      exact (not_lt_of_ge bot_le) hh
    have hcoordsep (i : α) (hiA : i ∈ A) (j : α) (hjA : j ∈ A) (hne : i ≠ j) :
        r / (5 * (161 / 160 : ℝ)) ≤ dist (v i) (v j) := by
      have hed := cutoff_chart_edist_bound g F hsrc hbound (hsource i hiA) (hsource j hjA)
      rw [hvright i hiA, hvright j hjA] at hed
      have hh := (hsep i (Finset.mem_filter.mp hiA).1 j
        (Finset.mem_filter.mp hjA).1 hne).trans_le hed
      have hh' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top).mpr hh
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 5),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (161 / 160 : ℝ) * dist (v i) (v j))]
        at hh'
      apply (div_le_iff₀ (by norm_num : 0 < 5 * (161 / 160 : ℝ))).mpr
      linarith
    have hpack := Finset.card_le_pow_of_separated_closedBall (A.image v) (0 : E)
      (R := 4 * r) (δ := r / (5 * (161 / 160 : ℝ))) (by positivity) (by positivity)
      (by
        intro z hz
        obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hz
        simpa only [dist_zero_right] using hvnorm i hiA)
      (by
        intro z hz w hw hne
        obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hw
        exact hcoordsep i hiA j hjA (fun hij => hne (congrArg v hij)))
    rw [Finset.card_image_of_injOn hvinj] at hpack
    have hc : 1 + 2 * (4 * r) / (r / (5 * (161 / 160 : ℝ))) = 165 / 4 := by
      field_simp [hr.ne']
      norm_num
    rw [hc] at hpack
    exact hpack.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    simp only [hA, Finset.card_empty, Nat.cast_zero]
    positivity

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [T2Space M] in
private theorem cutoff_pullback_derivative_bound
    (g : SmoothRiemannianMetric I M) (F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {z : E} (hz : z ∈ F.source) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (F z)) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hgrad : r * Real.sqrt (g.inner (F z) (gradFun g f (F z)) (gradFun g f (F z))) ≤ C)
    (hA : ∀ w : E, Real.sqrt (g.inner (F z) (mfderiv 𝓘(ℝ, E) I F z w)
      (mfderiv 𝓘(ℝ, E) I F z w)) ≤ (161 / 160 : ℝ) * ‖w‖) :
    r * ‖fderiv ℝ (fun w => f (F w)) z‖ ≤ (161 / 160 : ℝ) * C := by
  have hF := F.mdifferentiableAt (by simp) hz
  have hg : Real.sqrt (g.inner (F z) (gradFun g f (F z)) (gradFun g f (F z))) ≤ C / r :=
    (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hgrad)
  have hnorm : ‖fderiv ℝ (fun w => f (F w)) z‖ ≤ (161 / 160 : ℝ) * C / r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hc := hf.mvfderiv_comp_apply hF w
    rw [mvfderiv_eq_fderiv] at hc
    change fderiv ℝ (fun y => f (F y)) z w =
      mvfderiv I f (F z) (mfderiv 𝓘(ℝ, E) I F z w) at hc
    rw [Real.norm_eq_abs, hc, ← inner_gradientFun g f (F z)]
    calc
      |g.inner (F z) (gradientFun g f (F z)) (mfderiv 𝓘(ℝ, E) I F z w)|
          ≤ Real.sqrt (g.inner (F z) (gradFun g f (F z)) (gradFun g f (F z))) *
            Real.sqrt (g.inner (F z) (mfderiv 𝓘(ℝ, E) I F z w)
              (mfderiv 𝓘(ℝ, E) I F z w)) := abs_inner_le_sqrt_mul_sqrt g _ _ _
      _ ≤ (C / r) * ((161 / 160 : ℝ) * ‖w‖) :=
        mul_le_mul hg (hA w) (Real.sqrt_nonneg _) (by positivity)
      _ = ((161 / 160 : ℝ) * C / r) * ‖w‖ := by ring
  calc
    r * ‖fderiv ℝ (fun w => f (F w)) z‖ ≤ r * ((161 / 160 : ℝ) * C / r) :=
      mul_le_mul_of_nonneg_left hnorm hr.le
    _ = (161 / 160 : ℝ) * C := by field_simp [hr.ne']

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The metric-gradient constant of the original radial profile controls the
raw and normalized coordinate budgets of the same finite physical family.
The retained chart is supplied; it is never reconstructed or replaced. -/
theorem exists_intrinsicRadialCutoff_normal_chart_budget :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ},
        0 ≤ K → 0 < ι →
        (∀ y ∈ riemannianBallOf g p (3 / 2),
          ENNReal.ofReal ι ≤ framedInjRadius g y) →
        (∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
          LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) →
        let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
        ∀ r : ℝ, 0 < r → r ≤ ρ / 4 →
        ∀ {α : Type*} (J : Finset α) (xi : α → M),
          (∀ i ∈ J, xi i ∈ riemannianBallOf g p 1) →
          (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
            ENNReal.ofReal (r / 5) < riemannianEDistOf g (xi i) (xi j)) →
          ∀ b ∈ riemannianBallOf g p (3 / 2),
          ∀ F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
            F.source = Metric.ball (0 : E) (2 * ρ) →
            F.toFun = framedExpMap g b →
            let β := fun i => intrinsicRadialCutoff g (xi i) ρ r
            let φ := smoothNormalize J β (1 / 1000) (1 / 100)
            ∀ z ∈ F.source,
              r * (∑ i ∈ J, ‖fderiv ℝ (fun w => β i (F w)) z‖) ≤
                (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C ∧
              r * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (F w)) z‖) ≤
                200 * (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C := by
  classical
  obtain ⟨C, hC, hcut⟩ := exists_intrinsicRadialCutoff_uniform_bounds (I := I) (M := M)
  refine ⟨C, hC, ?_⟩
  intro g p K ι hK hι hinj hsec
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → _
  intro r hr hrρ α J xi hxi hsep b hb F hsrc hF
  let β := fun i => intrinsicRadialCutoff g (xi i) ρ r
  change ∀ z ∈ F.source, _
  intro z hz
  obtain ⟨hρ, _, hsmall, hgeo⟩ := cutoff_uniform_normal_geometry g p hK hι hinj hsec
  change 0 < ρ at hρ
  have hA : ∀ w : E, Real.sqrt (g.inner (F z) (mfderiv 𝓘(ℝ, E) I F z w)
      (mfderiv 𝓘(ℝ, E) I F z w)) ≤ (161 / 160 : ℝ) * ‖w‖ :=
    cutoff_normal_chart_mfderiv_bound g b (by positivity) (hgeo b hb).1 hsmall
      (hgeo b hb).2 F hsrc hF hz
  have hβ (i : α) (hi : i ∈ J) := hcut g p hK hι hinj hsec r hr hrρ (xi i)
    ((hxi i hi).trans_le (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hFdiff : MDifferentiableAt 𝓘(ℝ, E) I F z := F.mdifferentiableAt (by simp) hz
  have hβdiff (i : α) (hi : i ∈ J) : MDifferentiableAt I 𝓘(ℝ) (β i) (F z) :=
    (hβ i hi).1.mdifferentiable (by simp) (F z)
  have hcompdiff (i : α) (hi : i ∈ J) :
      DifferentiableAt ℝ (fun w => β i (F w)) z :=
    mdifferentiableAt_iff_differentiableAt.mp ((hβdiff i hi).comp z hFdiff)
  have hn (i : α) (hi : i ∈ J) : 0 ≤ β i (F z) := (hβ i hi).2.2.2.1 (F z) |>.1
  have hterm (i : α) (hi : i ∈ J) :
      r * ‖fderiv ℝ (fun w => β i (F w)) z‖ ≤ (161 / 160 : ℝ) * C :=
    cutoff_pullback_derivative_bound g F hz (hβdiff i hi) hr hC
      ((hβ i hi).2.2.2.2.2 (F z)) hA
  let A := J.filter (fun i => F z ∈ tsupport (β i))
  have hzero (i : α) (hnot : F z ∉ tsupport (β i)) :
      fderiv ℝ (fun w => β i (F w)) z = 0 := by
    have hgerm : β i =ᶠ[𝓝 (F z)] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcomp : (fun w => β i (F w)) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
      hgerm.comp_tendsto hFdiff.continuousAt
    simpa only [fderiv_const_apply] using hcomp.fderiv_eq (𝕜 := ℝ)
  have hreduce : (∑ i ∈ J, ‖fderiv ℝ (fun w => β i (F w)) z‖) =
      ∑ i ∈ A, ‖fderiv ℝ (fun w => β i (F w)) z‖ := by
    symm
    dsimp only [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : F z ∈ tsupport (β i)
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, hzero i hi, norm_zero]
  have hcard : (A.card : ℝ) ≤ (42 : ℝ) ^ Module.finrank ℝ E :=
    intrinsicRadialCutoff_overlap_le g p hK hι hinj hsec r hr hrρ J xi hxi hsep (F z)
  have hraw : r * (∑ i ∈ J, ‖fderiv ℝ (fun w => β i (F w)) z‖) ≤
      (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C := by
    calc
      _ = ∑ i ∈ A, r * ‖fderiv ℝ (fun w => β i (F w)) z‖ := by
        rw [hreduce, Finset.mul_sum]
      _ ≤ ∑ _i ∈ A, (161 / 160 : ℝ) * C :=
        Finset.sum_le_sum fun i hi => hterm i (Finset.mem_filter.mp hi).1
      _ = (A.card : ℝ) * ((161 / 160 : ℝ) * C) := by simp
      _ ≤ (42 : ℝ) ^ Module.finrank ℝ E * ((161 / 160 : ℝ) * C) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C := by ring
  refine ⟨hraw, ?_⟩
  change r * (∑ i ∈ J, ‖fderiv ℝ
    (smoothNormalize J (fun j w => β j (F w)) (1 / 1000) (1 / 100) i) z‖) ≤ _
  calc
    _ ≤ (2 / (1 / 100 : ℝ)) *
        ((161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C) :=
      mul_sum_norm_fderiv_smoothNormalize_le J (fun i w => β i (F w))
        (by norm_num) (by norm_num) hcompdiff hn hr.le hraw
    _ = 200 * (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C := by ring

end DifferentialGeometry.Geometry.Riemannian
end
