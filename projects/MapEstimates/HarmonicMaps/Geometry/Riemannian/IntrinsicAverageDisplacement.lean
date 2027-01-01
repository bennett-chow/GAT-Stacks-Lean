/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageClosedSupport
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartBounds
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphCorestriction
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import Mathlib.Geometry.Euclidean.Projection
import HarmonicMaps.Topology.MetricSpace.FrozenImage
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Original-metric displacement of the same full intrinsic average

Closed-active endpoint bounds control the original full logarithm average.
The normal-projection consumer derives those bounds from the actual native
affine residuals. Its raw logarithm window, projections and weights are supplied.
No cutoff derivative, transport choice or recursive image estimate is used.

The original extended-distance collar captures incoming points of the full image
when the same displacement bound holds on the entire old set.
Source: Chow--Jiang--Naber, Chapter6, retained full update, revision V205.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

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
/-- Value-only displacement of the full finite average from closed-active
endpoint distances. The supplied raw logarithm and every full sum are retained;
no regularity of the weights or endpoint maps is required. -/
theorem riemannianEDistOf_finite_log_average_le_of_tsupport
    (g : SmoothRiemannianMetric I M) (q : M) {U : Set M} {R ell : ℝ}
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hsource : Φ.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    (hq : q ∈ U)
    (Fq : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hqsrc : Fq.source = Metric.ball (0 : E) R)
    (hqtgt : Fq.target = riemannianBallOf g q R)
    (hFq : EqOn Fq (framedExpMap g q) Fq.source)
    (hell : 0 ≤ ell) (hellR : ell < R)
    {α : Type*} (indices : Finset α) (φ : α → M → ℝ) (P : α → M → M)
    (hφ : ∀ i ∈ indices, q ∈ tsupport (φ i) → 0 ≤ φ i q)
    (hsum : ∑ i ∈ indices, φ i q ≤ 1)
    (hdist : ∀ i ∈ indices, q ∈ tsupport (φ i) →
      riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ell) :
    let V : (x : M) → TangentSpace I x :=
      fun x => ∑ i ∈ indices, φ i x • L x (P i x)
    let Q : M → M := fun x => expMap (I := I) g x (V x)
    (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source ∧ V q ∈ expDomain g q ∧
      (q, Q q) ∈ Φ.target ∧ L q (Q q) = V q ∧
      riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell ∧
      (riemannianEDistOf g q (Q q)).toReal ≤ ell := by
  classical
  let J := indices.filter (fun i => q ∈ tsupport (φ i))
  let V : (x : M) → TangentSpace I x :=
    fun x => ∑ i ∈ indices, φ i x • L x (P i x)
  let VJ : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let QJ : M → M := fun x => expMap (I := I) g x (VJ x)
  obtain ⟨hV, hQ, _, hθ⟩ := finite_log_average_germs_filter_tsupport g L indices φ P q
  change (∀ᶠ x in 𝓝 q, V x = VJ x) at hV
  change Q =ᶠ[𝓝 q] QJ at hQ
  have hVq : V q = VJ q := hV.self_of_nhds
  have hQq : Q q = QJ q := hQ.eq_of_nhds
  have hθq : (∑ i ∈ indices, φ i q) = ∑ i ∈ J, φ i q := hθ.eq_of_nhds
  have hJsum : ∑ i ∈ J, φ i q ≤ 1 := by
    rw [← hθq]
    exact hsum
  have hJφ (i : α) (hi : i ∈ J) : 0 ≤ φ i q :=
    hφ i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hJdist (i : α) (hi : i ∈ J) :
      riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ell :=
    hdist i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hR : 0 < R := hell.trans_lt hellR
  have hPtarget (i : α) (hi : i ∈ J) : P i q ∈ Fq.target := by
    rw [hqtgt]
    exact (hJdist i hi).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hellR)
  obtain ⟨_, hbar, _, hVframe, hVdom, _, _, _, hQtgt, hLQ, hdQ, hdreal⟩ :=
    finite_weighted_log_average_in_framed_chart
      g q Φ hsource hforward L htotal hq Fq hqsrc hFq hell hellR
      J (fun i => φ i q) (fun i => P i q) hJφ hJsum hPtarget hJdist
  have hVsrc : (⟨q, VJ q⟩ : TangentBundle I M) ∈ Φ.source := by
    rw [hsource]
    refine ⟨hq, ?_⟩
    change Real.sqrt
      (g.inner q (∑ i ∈ J, φ i q • L q (P i q))
        (∑ i ∈ J, φ i q • L q (P i q))) < R
    rw [hVframe, normalFrame_sqrt]
    exact hbar.trans_lt hellR
  change VJ q ∈ expDomain g q at hVdom
  change (q, QJ q) ∈ Φ.target at hQtgt
  change L q (QJ q) = VJ q at hLQ
  change riemannianEDistOf g q (QJ q) ≤ ENNReal.ofReal ell at hdQ
  change (riemannianEDistOf g q (QJ q)).toReal ≤ ell at hdreal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source
    rw [hVq]
    exact hVsrc
  · change V q ∈ expDomain g q
    rw [hVq]
    exact hVdom
  · change (q, Q q) ∈ Φ.target
    rw [hQq]
    exact hQtgt
  · change L q (Q q) = V q
    rw [hQq, hVq]
    exact hLQ
  · change riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell
    rw [hQq]
    exact hdQ
  · change (riemannianEDistOf g q (Q q)).toReal ≤ ell
    rw [hQq]
    exact hdreal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianEDistOf_le_of_ambient_normal_chart
    (g : SmoothRiemannianMetric I M) (x : M)
    (F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {R K : ℝ}
    (hsrc : F.source = Metric.ball (0 : E) R)
    (hF : EqOn F (framedExpMap g x) F.source)
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hsec : ∀ y ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2)
    {z w : E} (hz : z ∈ F.source) (hw : w ∈ F.source) :
    riemannianEDistOf g (F z) (F w) ≤
      ENNReal.ofReal ((161 / 160 : ℝ) * dist z w) := by
  let U : TopologicalSpace.Opens M := ⊤
  have hU : Nonempty U := ⟨⟨x, by simp [U]⟩⟩
  obtain ⟨Ψ, hΨsrc, _, hΨval, _, _⟩ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.exists_corestrictOpen
      F U hU (by intro y _; simp [U])
  have hΨF : ∀ a ∈ Ψ.source, (Ψ a : M) = framedExpMap g x a := by
    intro a ha
    exact (hΨval a (hΨsrc ▸ ha)).trans (hF (hΨsrc ▸ ha))
  have hbound := riemannianEDistOf_le_of_open_normal_chart g x U Ψ
    (hΨsrc.trans hsrc) hΨF hsmall hsec (hΨsrc.symm ▸ hz) (hΨsrc.symm ▸ hw)
  have h := (DifferentialGeometry.riemannianEDistOf_le_restrictOpen
    g U (Ψ z) (Ψ w)).trans hbound
  rwa [hΨval z hz, hΨval w hw] at h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual native affine residuals bound displacement of the SAME full update.
Only closed-active charts need genuine inverse and projection domains. The
factor `161/160` is the native normal-chart metric distortion; no weight
derivative or transport hypothesis is used. -/
theorem riemannianEDistOf_finite_log_average_normal_projections_le_of_tsupport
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
      (∀ v ∈ Φ.source,
        Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ b ∈ Φ.target,
        (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b) →
      ∀ {α : Type*} (indices : Finset α) (φ : α → M → ℝ) (xi : α → M)
        (Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
        (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)]
        (q : M), q ∈ riemannianBallOf g p (3 / 2) →
        ∀ e : ℝ, 0 ≤ e → (161 / 160 : ℝ) * e < 4 * ρ →
        (∀ i ∈ indices, q ∈ tsupport (φ i) →
          xi i ∈ riemannianBallOf g p (3 / 2)) →
        (∀ i ∈ indices, q ∈ tsupport (φ i) →
          (Fi i).source = Metric.ball (0 : E) (2 * ρ) ∧
          EqOn (Fi i) (framedExpMap g (xi i)) (Fi i).source) →
        (∀ i ∈ indices, q ∈ tsupport (φ i) →
          q ∈ (Fi i).target ∧
          (EuclideanGeometry.orthogonalProjection (planes i) ((Fi i).symm q) : E) ∈
            (Fi i).source) →
        (∀ i ∈ indices, q ∈ tsupport (φ i) →
          Metric.infDist ((Fi i).symm q) (planes i : Set E) ≤ e) →
        (∀ i ∈ indices, q ∈ tsupport (φ i) → 0 ≤ φ i q) →
        (∑ i ∈ indices, φ i q ≤ 1) →
        let P : α → M → M := fun i x =>
          Fi i (EuclideanGeometry.orthogonalProjection (planes i) ((Fi i).symm x))
        let V : (x : M) → TangentSpace I x :=
          fun x => ∑ i ∈ indices, φ i x • L x (P i x)
        let Q : M → M := fun x => expMap (I := I) g x (V x)
        (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source ∧ V q ∈ expDomain g q ∧
          (q, Q q) ∈ Φ.target ∧ L q (Q q) = V q ∧
          riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ((161 / 160 : ℝ) * e) ∧
          (riemannianEDistOf g q (Q q)).toReal ≤ (161 / 160 : ℝ) * e := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource hforward htotal α indices φ xi Fi planes hplanes q hq e he heρ
    hxi hFi hdomain hresidual hφ hsum
  let P : α → M → M := fun i x =>
    Fi i (EuclideanGeometry.orthogonalProjection (planes i) ((Fi i).symm x))
  obtain ⟨hρ, _, hgeometry⟩ :=
    squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  change 0 < ρ at hρ
  have h4ρ : 0 < 4 * ρ := by positivity
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 64 := by
    have hs := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  have hinjq : InjOn (framedExpMap g q) (Metric.ball (0 : E) (4 * ρ)) :=
    injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g q
      (((ENNReal.ofReal_lt_ofReal_iff hι).mpr (by linarith : 4 * ρ < ι)).trans_le
        (hinj q hq))
  have hsmall4 : K ^ 2 * (4 * ρ) ^ 2 < (Real.pi / 2) ^ 2 := by
    nlinarith [Real.pi_gt_three]
  have hlocq : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g q) (Metric.ball (0 : E) (4 * ρ)) :=
    isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g q hinjq hsmall4
      (fun y hy => hsec y ((hgeometry q hq).1 hy))
  obtain ⟨Fq, hqsrc, hqtgt, hFq, _⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g q h4ρ hinjq hlocq
  have hdist (i : α) (hi : i ∈ indices) (hqi : q ∈ tsupport (φ i)) :
      riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ((161 / 160 : ℝ) * e) := by
    obtain ⟨hisrc, hiF⟩ := hFi i hi hqi
    obtain ⟨hqFi, hproject⟩ := hdomain i hi hqi
    have hseci : ∀ y ∈ riemannianBallOf g (xi i) (2 * ρ),
        ∀ v w : TangentSpace I y,
          LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2 := by
      intro y hy
      apply hsec y ((hgeometry (xi i) (hxi i hi hqi)).1 ?_)
      exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))
    have hd := riemannianEDistOf_le_of_ambient_normal_chart
      g (xi i) (Fi i) hisrc hiF hsmall hseci ((Fi i).map_target hqFi) hproject
    rw [(Fi i).right_inv hqFi] at hd
    have hnative : dist ((Fi i).symm q)
        (EuclideanGeometry.orthogonalProjection (planes i) ((Fi i).symm q) : E) ≤ e := by
      rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
      exact hresidual i hi hqi
    exact hd.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hnative (by norm_num : (0 : ℝ) ≤ 161 / 160)))
  exact riemannianEDistOf_finite_log_average_le_of_tsupport
    g q Φ hsource hforward L htotal hq Fq hqsrc hqtgt
    (fun z _ => congrFun hFq z) (by positivity) heρ indices φ P hφ hsum hdist

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Incoming points for the SAME original-metric update are captured by the
old-image collar. All hypotheses concern the original extended distance;
neither a compatible global metric instance nor finite global diameter is needed. -/
theorem image_inter_riemannianBallOf_eq_of_displacement_le
    (g : SmoothRiemannianMetric I M)
    {Q : M → M} {S : Set M} {b : M} {r R δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hmove : ∀ q ∈ S, riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal δ)
    (hmargin : r + δ ≤ R) :
    Q '' S ∩ riemannianBallOf g b r =
      Q '' (S ∩ riemannianBallOf g b R) ∩ riemannianBallOf g b r := by
  have hbudget : ENNReal.ofReal r + ENNReal.ofReal δ ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add hr hδ]
    exact ENNReal.ofReal_le_ofReal hmargin
  -- Pass this distance object explicitly; do not install its topology on M.
  let d : PseudoEMetricSpace M :=
    { edist := riemannianEDistOf g
      edist_self := riemannianEDistOf_self g
      edist_comm := riemannianEDistOf_comm g
      edist_triangle := riemannianEDistOf_triangle g }
  have h := @Set.image_inter_eball_eq_image_inter_eball_of_edist_le
    M d Q S b (ENNReal.ofReal r) (ENNReal.ofReal R) (ENNReal.ofReal δ)
    ENNReal.ofReal_ne_top hmove hbudget
  have hball (t : ℝ) : @Metric.eball M d.toEDist b (ENNReal.ofReal t) =
      riemannianBallOf g b t := by
    ext q
    change riemannianEDistOf g q b < ENNReal.ofReal t ↔
      riemannianEDistOf g b q < ENNReal.ofReal t
    rw [riemannianEDistOf_comm g q b]
  simpa only [hball r, hball R] using h

end DifferentialGeometry.Geometry.Riemannian

end
