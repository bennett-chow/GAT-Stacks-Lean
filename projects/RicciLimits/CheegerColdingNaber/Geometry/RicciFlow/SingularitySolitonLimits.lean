/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SingularityModel
import CheegerColdingNaber.Analysis.Asymptotics.UnboundedRatio
import CheegerColdingNaber.Geometry.RicciFlow.SteadyLimit
import CheegerColdingNaber.Geometry.RicciFlow.ShrinkerLimit

/-!
# Ricci-flat second blowups of actual singularity models

The failure of the steady or shrinking CFSZ growth bound produces actual
curvature-normalized rescalings with complete connected nonflat Ricci-flat
pointed limits and positive Euclidean volume growth. Scalar noncollapse is
proved from the original closed four-flow. No limiting manifold is input.

The shrinking parameter may be any positive real number. Normalize by σ g,
shift the potential using its actual Hamilton constant, and preserve the same
noncollapse constant. The returned metrics are still Q_i g in the original
units: |Rm_(σ g)|_i (σ g) = |Rm_g|_i g. The prescribed maps are preserved.
Source: CFSZ arXiv:1903.09181v2, Sections 2.4--2.5, Propositions 7--8.
ALE coordinates, a compact core and the corrected topological obstruction
remain separate mathematical obligations.
-/
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness.SmoothAncientBlowup
open Set Filter PDE.RicciFlow PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Integral.Measure Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology
universe uM uE' uH'
variable {E : Type uE'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH'} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [CompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  {Tmax : ℝ} {hTmax : 0 < Tmax}
  {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tmax hTmax)}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

omit [I.Boundaryless] in
private theorem canonical_data_withMetrics_of_eq
    {X : PointedRiemannianSeq.{uM, uE', uH'} I}
    {P : PointedRiemannianManifold.{uM, uE', uH'} I} {φ : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (g : ∀ i, SmoothRiemannianMetric I (X.obj i).M)
    (hg : ∀ i, g i = (X.obj i).metric) :
    ∃ C' : MetricConvergenceData (F.withMetrics g P.metric),
      ∀ i, C'.domain i = CanonicalMetricCompactness.canonicalSourceData
        (F.withMetrics g P.metric) i := by
  have heq : g = fun i => (X.obj i).metric := funext hg
  subst g
  exact ⟨C, hC⟩

private theorem quadratic_bound_pullback {X : Type*} (Q d : X → ℝ)
    (hd : ∀ z, 0 ≤ d z) (σ : ℝ) (hσ : 0 < σ)
    (h : ∃ C : ℝ, ∀ z, σ⁻¹ * Q z ≤ C * (Real.sqrt σ * d z + 1) ^ 2) :
    ∃ C : ℝ, ∀ z, Q z ≤ C * (d z + 1) ^ 2 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨σ * max C 0 * (Real.sqrt σ + 1) ^ 2, fun z => ?_⟩
  have hroot := Real.sqrt_nonneg σ
  have hdz := hd z
  have hweight : (Real.sqrt σ * d z + 1) ^ 2 ≤
      (Real.sqrt σ + 1) ^ 2 * (d z + 1) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [hd z]
  calc
    Q z = σ * (σ⁻¹ * Q z) := by field_simp
    _ ≤ σ * (max C 0 * (Real.sqrt σ * d z + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left ((hC z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) hσ.le
    _ ≤ σ * (max C 0 * ((Real.sqrt σ + 1) ^ 2 * (d z + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hweight (le_max_right _ _)) hσ.le
    _ = _ := by ring

/-- Unbounded curvature in an actual closed four-flow steady singularity model
gives complete nonflat Ricci-flat normalized blowups. Scalar noncollapse is derived. -/
theorem steady_exists_ricci_flat_blowup
    (B : SmoothAncientBlowup hTmax S) (hdim : Module.finrank ℝ E = 4)
    (f : C^∞⟮I, B.limit.M; ℝ⟯) (hsol : gradientRicciSoliton B.limit.metric f 0)
    (hunbounded : ¬ ∃ C : ℝ, ∀ x : B.limit.M,
      Real.sqrt (normSq0S B.limit.metric x 4 (metricRm04 B.limit.metric x)) ≤ C) :
    let g := B.limit.metric
    let Q : B.limit.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
    ∃ κ : ℝ, 0 < κ ∧ ∃ (x : ℕ → B.limit.M) (hx : ∀ n, 0 < Q (x n)),
      Pairwise (fun i j => 3 < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => Q (x n)) atTop atTop ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (P : PointedRiemannianManifold.{uM, uE', uH'} I)
        (F : PointedRiemannianConvergenceMaps
          ⟨fun i => { B.limit with
            metric := scaleMetric (Q (x i)) (hx i) g
            basepoint := x i }⟩ P ψ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf (scaleMetric (Q (x (ψ i))) (hx (ψ i)) g) (x (ψ i)) R ⊆
            F.target i) ∧
        (∀ z : P.M, metricRicciAt P.metric z = 0) ∧
        (∀ z : P.M, metricScalarAt P.metric z = 0) ∧
        Real.sqrt (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 ∧
        metricRm04At P.metric P.basepoint ≠ 0 ∧
        (∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ 4) ≤
          riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R)) ∧
        ¬ CompactSpace P.M := by
  let : ConnectedSpace B.limit.M := B.connected
  let g := B.limit.metric
  let Q : B.limit.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
  have hg : RiemannianMetricComplete g := by
    have hh := B.complete 0 le_rfl
    rwa [B.metric_zero] at hh
  obtain ⟨κ, hκ, hnc⟩ := B.scalar_noncollapse hdim
  have hnc0 : ∀ p r, 0 < r →
      (∀ z ∈ riemannianBallOf g p r, metricScalarAt g z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I B.limit.M g (riemannianBallOf g p r) := by
    simpa only [B.metric_zero, hdim] using hnc 0 le_rfl
  obtain ⟨y, hy, hlim, _hratio⟩ :=
    exists_sequence_of_unbounded_weighted_ratio Q (fun _ => 1) (fun _ => le_rfl)
      (by simpa only [mul_one] using hunbounded)
  have hblowup := steadyRicciSoliton_exists_complete_nonflat_ricci_flat_blowup g f hg hsol
    (by omega) B.limit.basepoint y hy hlim hκ hnc0
  obtain ⟨_φ, x, hx, _hφ, hsep, hscale, _hmove, ψ, hψ, P, F, C,
    hC, hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact⟩ := hblowup
  let gseq (i : ℕ) := scaleMetric (Q (x i)) (hx i) g
  have hgseq (i : ℕ) : gseq i =
      ((canonicalRescaledPointedFlowSeq g f 0 le_rfl hg hsol
        x (fun n => Q (x n)) hx).atZero.obj i).metric :=
    (canonicalRescaledPointedFlowSeq_metric_zero g f 0 le_rfl hg hsol
      x (fun n => Q (x n)) hx i).symm
  obtain ⟨C', hC'⟩ := canonical_data_withMetrics_of_eq F C hC gseq hgseq
  refine ⟨κ, hκ, x, hx, hsep, hscale, ψ, hψ, P, F.withMetrics gseq P.metric, C',
    hC', hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, ?_, hnoncompact⟩
  simpa only [hdim] using hvol
/-- The normalized shrinking step, with canonical maps for the literal
curvature-scaled terminal metrics. Scalar noncollapse is still an input here. -/
private theorem normalized_shrinker_plain_limit
    (P0 : PointedRiemannianManifold.{uM, uE', uH'} I) [ConnectedSpace P0.M]
    (hdim : Module.finrank ℝ E = 4)
    (f : C^∞⟮I, P0.M; ℝ⟯) (hsol : normalizedGradientRicciSoliton P0.metric f)
    (κ : ℝ) (hκ : 0 < κ)
    (hnc0 : ∀ p r, 0 < r →
      (∀ z ∈ riemannianBallOf P0.metric p r, metricScalarAt P0.metric z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I P0.M P0.metric (riemannianBallOf P0.metric p r))
    (o : P0.M) (hunbounded : ¬ ∃ C : ℝ, ∀ x : P0.M,
      Real.sqrt (normSq0S P0.metric x 4 (metricRm04 P0.metric x)) ≤
        C * ((riemannianEDistOf P0.metric o x).toReal + 1) ^ 2) :
    let g := P0.metric
    let Q : P0.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
    ∃ (x : ℕ → P0.M) (hx : ∀ n, 0 < Q (x n)),
      Pairwise (fun i j => 3 < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => Q (x n)) atTop atTop ∧
      Tendsto (fun n => ((riemannianEDistOf g o (x n)).toReal + 1) ^ 2 / Q (x n))
        atTop (𝓝 0) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (P : PointedRiemannianManifold.{uM, uE', uH'} I)
        (F : PointedRiemannianConvergenceMaps
          ⟨fun i => { P0 with
            metric := scaleMetric (Q (x i)) (hx i) g
            basepoint := x i }⟩ P ψ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf (scaleMetric (Q (x (ψ i))) (hx (ψ i)) g) (x (ψ i)) R ⊆
            F.target i) ∧
        (∀ z : P.M, metricRicciAt P.metric z = 0) ∧
        (∀ z : P.M, metricScalarAt P.metric z = 0) ∧
        Real.sqrt (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 ∧
        metricRm04At P.metric P.basepoint ≠ 0 ∧
        (∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ 4) ≤
          riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R)) ∧
        ¬ CompactSpace P.M := by
  let g := P0.metric
  let Q : P0.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
  obtain ⟨y, hy, _hlim, hratio⟩ :=
    exists_sequence_of_unbounded_weighted_ratio Q
      (fun x => ((riemannianEDistOf g o x).toReal + 1) ^ 2)
      (fun x => by nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf g o x)])
      hunbounded
  have hblowup := normalizedShrinker_exists_complete_nonflat_ricci_flat_blowup hsol
    (by omega) o y hy hratio hκ hnc0
  obtain ⟨_φ, x, hx, _hφ, hsep, hscale, hselectedRatio, _hmove, ψ, hψ, P, F, C,
    hC, hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact⟩ := hblowup
  let gseq (i : ℕ) := scaleMetric (Q (x i)) (hx i) g
  have hgseq (i : ℕ) : gseq i =
      ((canonicalRescaledPointedFlowSeq g f 1 zero_le_one hsol.1 hsol.2.1
        x (fun n => Q (x n)) hx).atZero.obj i).metric :=
    (canonicalRescaledPointedFlowSeq_metric_zero g f 1 zero_le_one hsol.1 hsol.2.1
      x (fun n => Q (x n)) hx i).symm
  obtain ⟨C', hC'⟩ := canonical_data_withMetrics_of_eq F C hC gseq hgseq
  refine ⟨x, hx, hsep, hscale, hselectedRatio, ψ, hψ, P, F.withMetrics gseq P.metric, C',
    hC', hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, ?_, hnoncompact⟩
  simpa only [hdim] using hvol

private theorem shrinker_normalization_data
    {P : PointedRiemannianManifold.{uM, uE', uH'} I} [ConnectedSpace P.M]
    (g : SmoothRiemannianMetric I P.M) (hg : RiemannianMetricComplete g)
    (f : C^∞⟮I, P.M; ℝ⟯) (σ : ℝ) (hσ : 0 < σ)
    (hsol : gradientRicciSoliton g f σ) (o : P.M)
    (hunbounded : ¬ ∃ C : ℝ, ∀ x : P.M,
      Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤
        C * ((riemannianEDistOf g o x).toReal + 1) ^ 2) :
    ∃ fN : C^∞⟮I, P.M; ℝ⟯,
      normalizedGradientRicciSoliton (scaleMetric σ hσ g) fN ∧
      ¬ ∃ C : ℝ, ∀ x : P.M,
        Real.sqrt (normSq0S (scaleMetric σ hσ g) x 4
          (metricRm04 (scaleMetric σ hσ g) x)) ≤
          C * ((riemannianEDistOf (scaleMetric σ hσ g) o x).toReal + 1) ^ 2 := by
  obtain ⟨A, hA⟩ := gradientRicciSoliton_exists_normalized hg hsol hσ
  refine ⟨_, hA, ?_⟩
  rintro ⟨C, hC⟩
  apply hunbounded
  apply quadratic_bound_pullback
    (fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z)))
    (fun z => (riemannianEDistOf g o z).toReal)
    (fun _ => ENNReal.toReal_nonneg) σ hσ
  refine ⟨C, fun z => ?_⟩
  simpa only [metricRm_norm_scale, edistOf_scale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hC z

/-- Failure of quadratic curvature growth in a shrinking singularity
model gives complete nonflat Ricci-flat blowups. Noncollapse is inherited from
the actual original closed four-flow. -/
theorem shrinker_exists_ricci_flat_blowup
    (B : SmoothAncientBlowup hTmax S) (hdim : Module.finrank ℝ E = 4)
    (f : C^∞⟮I, B.limit.M; ℝ⟯) (σ : ℝ) (hσ : 0 < σ)
    (hsol : gradientRicciSoliton B.limit.metric f σ)
    (o : B.limit.M) (hunbounded : ¬ ∃ C : ℝ, ∀ x : B.limit.M,
      Real.sqrt (normSq0S B.limit.metric x 4 (metricRm04 B.limit.metric x)) ≤
        C * ((riemannianEDistOf B.limit.metric o x).toReal + 1) ^ 2) :
    let g := B.limit.metric
    let Q : B.limit.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
    ∃ κ : ℝ, 0 < κ ∧ ∃ (x : ℕ → B.limit.M) (hx : ∀ n, 0 < Q (x n)),
      Pairwise (fun i j => 3 / Real.sqrt σ < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => Q (x n)) atTop atTop ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (P : PointedRiemannianManifold.{uM, uE', uH'} I)
        (F : PointedRiemannianConvergenceMaps
          ⟨fun i => { B.limit with
            metric := scaleMetric (Q (x i)) (hx i) g
            basepoint := x i }⟩ P ψ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf (scaleMetric (Q (x (ψ i))) (hx (ψ i)) g) (x (ψ i)) R ⊆
            F.target i) ∧
        (∀ z : P.M, metricRicciAt P.metric z = 0) ∧
        (∀ z : P.M, metricScalarAt P.metric z = 0) ∧
        Real.sqrt (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 ∧
        metricRm04At P.metric P.basepoint ≠ 0 ∧
        (∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ 4) ≤
          riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R)) ∧
        ¬ CompactSpace P.M := by
  let : ConnectedSpace B.limit.M := B.connected
  let g := B.limit.metric
  let Q : B.limit.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
  have hg : RiemannianMetricComplete g := by
    have hh := B.complete 0 le_rfl
    rwa [B.metric_zero] at hh
  let gN := scaleMetric σ hσ g
  let QN : B.limit.M → ℝ := fun z => Real.sqrt (normSq0S gN z 4 (metricRm04 gN z))
  have hQN (z : B.limit.M) : QN z = σ⁻¹ * Q z := metricRm_norm_scale σ hσ g z
  have hQ (z : B.limit.M) : Q z = σ * QN z := by
    calc
      Q z = σ * (σ⁻¹ * Q z) := by field_simp
      _ = σ * QN z := congrArg (fun a : ℝ => σ * a) (hQN z).symm
  have hd (p q : B.limit.M) : (riemannianEDistOf gN p q).toReal =
      Real.sqrt σ * (riemannianEDistOf g p q).toReal := by
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  obtain ⟨fN, hsolN, hbadN⟩ :=
    shrinker_normalization_data (P := B.limit) g hg f σ hσ hsol o hunbounded
  obtain ⟨κ, hκ, hnc⟩ := B.scalar_noncollapse hdim
  have hnc0 : ∀ p r, 0 < r →
      (∀ z ∈ riemannianBallOf g p r, metricScalarAt g z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I B.limit.M g (riemannianBallOf g p r) := by
    simpa only [B.metric_zero, hdim] using hnc 0 le_rfl
  have hncN := scalar_noncollapse_scaleMetric g κ hnc0 σ hσ
  obtain ⟨x, hxN, hsep, hscale, _hselectedRatio, ψ, hψ, P, F, C,
    hC, hPc, hconn, _hcapture, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact⟩ :=
    normalized_shrinker_plain_limit { B.limit with metric := gN } hdim fN hsolN
      κ hκ hncN o hbadN
  have hx (i : ℕ) : 0 < Q (x i) := lt_of_lt_of_eq (mul_pos hσ (hxN i)) (hQ (x i)).symm
  have hsep0 : Pairwise (fun i j =>
      3 / Real.sqrt σ < (riemannianEDistOf g (x i) (x j)).toReal) := by
    intro i j hij
    have hh := hsep hij
    change 3 < (riemannianEDistOf gN (x i) (x j)).toReal at hh
    rw [hd] at hh
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr hσ)).mpr (by simpa only [mul_comm] using hh)
  have hscale0 : Tendsto (fun i => Q (x i)) atTop atTop := by
    have hh : Tendsto (fun i => σ * QN (x i)) atTop atTop :=
      hscale.const_mul_atTop hσ
    simpa only [← hQ] using hh
  let gseq (i : ℕ) := scaleMetric (Q (x i)) (hx i) g
  have hmetrics (i : ℕ) : gseq i = scaleMetric (QN (x i)) (hxN i) gN := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    change Q (x i) * g.inner z v w = QN (x i) * (σ * g.inner z v w)
    rw [hQ]
    ring
  obtain ⟨C', hC'⟩ := canonical_data_withMetrics_of_eq F C hC gseq hmetrics
  let F0 := F.withMetrics gseq P.metric
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hcapture0 := fun R hR => F0.eventually_closedBall_subset_target C' hC' hPc
    (R := R) hR
  refine ⟨κ, hκ, x, hx, hsep0, hscale0, ψ, hψ, P, F.withMetrics gseq P.metric, C',
    hC', hPc, hconn, hcapture0, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact⟩
end DifferentialGeometry.CheegerGromovCompactness.SmoothAncientBlowup
