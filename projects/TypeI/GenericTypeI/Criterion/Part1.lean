module

public import GenericTypeI.Criterion.Defs
public import GenericTypeI.Criterion.PointPicking
public import GenericTypeI.Criterion.Eternal
public import GenericTypeI.Criterion.Cylinder
public import GenericTypeI.Blackbox.Brendle
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import GenericTypeI.Statements.Section01
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Equivalence
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
public import DifferentialGeometry.Geometry.Neck.LocalMetricComparison
public import DifferentialGeometry.Geometry.Neck.NeckCurvatureNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Restriction
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Curvature.CrossModelCurvatureTransport
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-!
# Proof of Theorem `thm:criterion` Part 1

This file proves the first part of Theorem `thm:criterion` of
`paper/generic-type-i.tex` (Section 2, lines 371-406): for a closed smooth three-manifold,
a finite first singularity has a Bryant blow-up if and only if it is Type II.

The forward implication (`HasBryantBlowUp → HasTypeIISingularity`) is proved unconditionally in
this file.  The point-picking step is `GenericTypeI/Criterion/PointPicking.lean`; the packaging
step `hasBryantBlowUp_of_bryantLimitAlong` and the empty-manifold lemma are also here.

The converse is *not* proved in this file.  It is reduced in `Criterion/Extraction.lean` and
`Criterion/Exclusion.lean` to the single extraction hypothesis `eternalExtraction`: given the
eternal limit of the rescaled flows, the compact-limit exclusion
(`EternalLimit.not_compactSpace`), Brendle's classification (`EternalLimit.bryant_isometry`,
using `GenericTypeI.Blackbox.brendle_thm13`), the shrinking-cylinder exclusion
(`no_cylindrical_eternal_limit`) and the comparison transport
(`MetricComparisonOn.transport_isometry`, `bryantLimitAlong_of_limitN`) give `HasBryantBlowUp`.
The endpoint there is `thmCriterionPart1_of_eternalExtraction`, which still carries that
hypothesis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Criterion (E3 I3)

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Neck
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u

/-- Curvature-norm invariance for `PartialDiffeomorph.pullbackMetricOn`, in the
universe-polymorphic form needed when the target manifold lives in a higher universe than the
model `E3`. -/
theorem rmNormSq_pullbackMetricOn
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [T2Space M]
    (F : PartialDiffeomorph I3 I3 E3 M ∞)
    (U : TopologicalSpace.Opens E3) (hU : (U : Set E3) ⊆ F.source)
    (g : SmoothRiemannianMetric I3 M) (y : U) :
    normSq0S (PartialDiffeomorph.pullbackMetricOn F U hU g) y 4
        (metricRm04At (PartialDiffeomorph.pullbackMetricOn F U hU g) y) =
      normSq0S g ((F : E3 → M) (y : E3)) 4
        (metricRm04At g ((F : E3 → M) (y : E3))) := by
  classical
  set W' : TopologicalSpace.Opens M :=
    ⟨(F : E3 → M) '' (U : Set E3), image_opens_isOpen F hU⟩ with hW'
  set Phi := PartialDiffeomorph.toOpensDiffeo F hU with hPhi
  obtain ⟨basis, hON⟩ :=
    exists_orthonormal_basis (PartialDiffeomorph.pullbackMetricOn F U hU g) y
  have hval : ((Phi y : W') : M) = (F : E3 → M) (y : E3) := rfl
  have hT : ∀ slots : Fin 4 → TangentSpace I3 y,
      metricRm04At (PartialDiffeomorph.pullbackMetricOn F U hU g) y slots =
        metricRm04At (g.restrictOpen W') (Phi y)
          (fun q : Fin 4 => mfderiv I3 I3 (Phi : U → W') y (slots q)) := by
    intro slots
    have hs : slots = vec4 (I := I3) (slots 0) (slots 1) (slots 2) (slots 3) := by
      funext i
      fin_cases i <;> rfl
    have hs' : (fun q : Fin 4 => mfderiv I3 I3 (Phi : U → W') y (slots q)) =
        vec4 (I := I3) (mfderiv I3 I3 (Phi : U → W') y (slots 0))
          (mfderiv I3 I3 (Phi : U → W') y (slots 1))
          (mfderiv I3 I3 (Phi : U → W') y (slots 2))
          (mfderiv I3 I3 (Phi : U → W') y (slots 3)) := by
      funext i
      fin_cases i <;> rfl
    rw [hs', hs]
    exact metricRm04Standard_pullback (g.restrictOpen W') Phi y
      (slots 0) (slots 1) (slots 2) (slots 3)
  have h1 : normSq0S (PartialDiffeomorph.pullbackMetricOn F U hU g) y 4
        (metricRm04At (PartialDiffeomorph.pullbackMetricOn F U hU g) y) =
      normSq0S (g.restrictOpen W') (Phi y) 4
        (metricRm04At (g.restrictOpen W') (Phi y)) :=
    DifferentialGeometry.CheegerGromovCompactness.normSq0S_pullback_eval_of_orthonormal
      (M := U) (N := W') (g.restrictOpen W') Phi y 4 basis hON
      (metricRm04At (PartialDiffeomorph.pullbackMetricOn F U hU g) y)
      (metricRm04At (g.restrictOpen W') (Phi y)) hT
  rw [h1, rmNormSq_restrictOpen g W' (Phi y), hval]

/-- A curvature bound on a sequence of pulled-back metrics passes to the limit of a
`MetricComparisonOn` tower.  This is the technical heart of the forward implication of
Theorem `thm:criterion`(1): the rescaled flows converge smoothly to the Bryant soliton flow,
so the Type I bound on their curvature passes to every time slice of the soliton. -/
theorem normSq_steadyFlow_le_of_comparisons
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
    (h : SmoothRiemannianMetric I3 E3)
    (f : C^∞⟮I3, E3; ℝ⟯)
    (hB : IsSteadyGradientRicciSoliton h f)
    (g : ℕ → ℝ → SmoothRiemannianMetric I3 M)
    (F : ℕ → PartialDiffeomorph I3 I3 E3 M ∞)
    (y : E3) {s B : ℝ} (hs : s < 0)
    (hcmp : ∀ ε > 0, ∀ᶠ i in atTop,
      Metric.closedBall y 1 ⊆ (F i).source ∧
        Nonempty (MetricComparisonOn (fun r => steadyFlow h f hB r) (g i) (F i)
          (Metric.closedBall y 1) (Icc (-(max 1 (-s))) 0) 2 ε))
    (hbound : ∀ᶠ i in atTop,
      normSq0S (g i s) ((F i) y) 4 (metricRm04At (g i s) ((F i) y)) ≤ B) :
    normSq0S (steadyFlow h f hB s) y 4
      (metricRm04At (steadyFlow h f hB s) y) ≤ B := by
  classical
  let K : Set E3 := Metric.closedBall y 1
  let U : TopologicalSpace.Opens E3 := ⟨interior K, isOpen_interior⟩
  have hyK : y ∈ K := by
    dsimp [K]
    exact Metric.mem_closedBall_self (by norm_num)
  have hyU : y ∈ U := by
    change y ∈ interior (Metric.closedBall y 1)
    rw [interior_closedBall y (by norm_num)]
    exact Metric.mem_ball_self (by norm_num)
  have hUK : (U : Set E3) ⊆ K := interior_subset
  let hU : SmoothRiemannianMetric I3 U := (steadyFlow h f hB s).restrictOpen U
  let G : ℕ → SmoothRiemannianMetric I3 U := fun i =>
    if hsub : (U : Set E3) ⊆ (F i).source then
      PartialDiffeomorph.pullbackMetricOn (F i) U hsub (g i s)
    else hU
  have hsIcc : s ∈ Icc (-(max 1 (-s))) 0 := by
    constructor
    · have : -s ≤ max 1 (-s) := le_max_right _ _
      linarith
    · linarith
  have hconv : MetricCPConvergenceOn ({⟨y, hyU⟩} : Set U) 2 G hU hU := by
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hcmp (ε / 2) (by positivity))
    refine ⟨N, fun k hk => ?_⟩
    have hKsub : K ⊆ (F k).source := (hN k hk).1
    have hUk : (U : Set E3) ⊆ (F k).source := fun z hz => hKsub (hUK hz)
    let C : MetricComparisonOn (fun r => steadyFlow h f hB r) (g k) (F k) K
        (Icc (-(max 1 (-s))) 0) 2 (ε / 2) := Classical.choice (hN k hk).2
    have hG : G k =
        PartialDiffeomorph.pullbackMetricOn (F k) U hUk (g k s) := by
      simp only [G, dite_eq_left hUk]
    have hpt : ∀ a ≤ 2, metricDerivNorm a (G k) hU hU ⟨y, hyU⟩ ≤ ε / 2 := by
      intro a ha
      rw [hG]
      rw [C.metricDerivNorm_of_local_metric U hUK s
        (PartialDiffeomorph.pullbackMetricOn (F k) U hUk (g k s))
        (fun z v w => PartialDiffeomorph.pullbackMetricOn_inner
          (F k) U hUk (g k s) z v w) a ⟨y, hyU⟩]
      exact C.close a 0 (by omega) s hsIcc y hyK
    have hsup : metricDerivNormSupOn ({⟨y, hyU⟩} : Set U) 2 (G k) hU hU ≤ ε / 2 := by
      rw [metricDerivNormSupOn]
      apply Real.sSup_le
      · rintro r ⟨a, ha, x, hx, rfl⟩
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hpt a ha
      · positivity
    linarith
  have hboundG : ∀ᶠ k in atTop,
      normSq0S (G k) ⟨y, hyU⟩ 4 (metricRm04At (G k) ⟨y, hyU⟩) ≤ B := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hcmp 1 (by norm_num))
    filter_upwards [hbound, Filter.eventually_ge_atTop N] with k hkB hk
    have hKsub : K ⊆ (F k).source := (hN k hk).1
    have hUk : (U : Set E3) ⊆ (F k).source := fun z hz => hKsub (hUK hz)
    have hG : G k =
        PartialDiffeomorph.pullbackMetricOn (F k) U hUk (g k s) := by
      simp only [G, dite_eq_left hUk]
    rw [hG]
    rw [rmNormSq_pullbackMetricOn
      (F k) U hUk (g k s) ⟨y, hyU⟩]
    exact hkB
  have hlim := hconv.normSq_metricRm04At_le (K := ({⟨y, hyU⟩} : Set U))
    (x := ⟨y, hyU⟩) isCompact_singleton (by simp) hboundG
  rwa [Geometry.Neck.rmNormSq_restrictOpen] at hlim

/-- On a compact manifold, the curvature norm at every point is bounded by `curvatureMax`,
without needing a global `Nonempty M` instance. -/
theorem curvatureNormAt_le_curvatureMax_of_compact
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric I3 M) (t : ℝ) (x : M) :
    curvatureNormAt g0 t x ≤ curvatureMax g0 t := by
  unfold curvatureMax
  exact le_csSup (isCompact_range (continuous_curvatureNormAt g0 t)).bddAbove
    (Set.mem_range_self x)

/-- The rescaled Type I curvature bound is eventually bounded by `(C / (-s)) ^ 2`.  This is
the computation `|Rm_{Q_i g(t_i + s/Q_i)}| ≤ C / (Q_i (T - t_i) - s) ≤ C / (-s)` of
`paper/generic-type-i.tex`, lines 374-376. -/
theorem scaled_curvature_eventually_le
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric I3 M)
    {C : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → t < (maximalTime g0).toReal →
      ((maximalTime g0).toReal - t) * curvatureMax g0 t ≤ C)
    (hCnonneg : 0 ≤ C)
    (t : ℕ → ℝ) (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (φ : ℕ → PartialDiffeomorph I3 I3 E3 M ∞)
    (x : E3) {s : ℝ} (hs : s < 0)
    (htime : ∀ᶠ i in atTop,
      Icc (t i - (max 1 (-s)) / Q i) (t i) ⊆ Ico 0 (maximalTime g0).toReal)
    (htT : ∀ i, t i < (maximalTime g0).toReal) :
    ∀ᶠ i in atTop,
      normSq0S (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
        ((φ i) x) 4
        (metricRm04At (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
          ((φ i) x)) ≤ (C / (-s)) ^ 2 := by
  have htime' : ∀ᶠ i in atTop, 0 ≤ t i + s / Q i ∧
      t i + s / Q i < (maximalTime g0).toReal := by
    filter_upwards [htime] with i hi
    have hAs : -(max 1 (-s)) ≤ s := by
      have hle : -s ≤ max 1 (-s) := le_max_right _ _
      linarith
    have hmem : t i + s / Q i ∈ Icc (t i - (max 1 (-s)) / Q i) (t i) := by
      constructor
      · have hdiv : (-(max 1 (-s))) / Q i ≤ s / Q i :=
          div_le_div_of_nonneg_right hAs (hQ i).le
        calc t i - (max 1 (-s)) / Q i = t i + (-(max 1 (-s)) / Q i) := by ring
          _ = t i + (-(max 1 (-s))) / Q i := by rw [neg_div]
          _ ≤ t i + s / Q i := by linarith
      · have hneg : s / Q i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.le (hQ i).le
        linarith
    exact ⟨(hi hmem).1, (hi hmem).2⟩
  filter_upwards [htime'] with i hi
  obtain ⟨hu0, huT⟩ := hi
  have hden : 0 < (maximalTime g0).toReal - (t i + s / Q i) := by linarith
  have hmax : curvatureNormAt g0 (t i + s / Q i) ((φ i) x) ≤
      curvatureMax g0 (t i + s / Q i) :=
    curvatureNormAt_le_curvatureMax_of_compact g0 (t i + s / Q i) ((φ i) x)
  have hdiv : curvatureNormAt g0 (t i + s / Q i) ((φ i) x) ≤
      C / ((maximalTime g0).toReal - (t i + s / Q i)) := by
    rw [le_div_iff₀ hden]
    calc curvatureNormAt g0 (t i + s / Q i) ((φ i) x) *
          ((maximalTime g0).toReal - (t i + s / Q i))
        ≤ curvatureMax g0 (t i + s / Q i) *
          ((maximalTime g0).toReal - (t i + s / Q i)) :=
          mul_le_mul_of_nonneg_right hmax hden.le
      _ = ((maximalTime g0).toReal - (t i + s / Q i)) *
          curvatureMax g0 (t i + s / Q i) := by ring
      _ ≤ C := hC (t i + s / Q i) hu0 huT
  have hsqrt : Real.sqrt
      (normSq0S (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
        ((φ i) x) 4
        (metricRm04 (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
          ((φ i) x))) =
      (Q i)⁻¹ * curvatureNormAt g0 (t i + s / Q i) ((φ i) x) := by
    rw [sqrt_normSq0S_metricRm04_scaleMetric]
    rfl
  have hqden : 0 < Q i * ((maximalTime g0).toReal - (t i + s / Q i)) := by
    have hqeq : Q i * ((maximalTime g0).toReal - (t i + s / Q i)) =
        Q i * ((maximalTime g0).toReal - t i) - s := by
      field_simp [ne_of_gt (hQ i)]
      ring
    rw [hqeq]
    have hqT : 0 ≤ Q i * ((maximalTime g0).toReal - t i) :=
      mul_nonneg (hQ i).le (by linarith [htT i])
    linarith
  have hsqrt_le : Real.sqrt
      (normSq0S (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
        ((φ i) x) 4
        (metricRm04 (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
          ((φ i) x))) ≤ C / (-s) := by
    rw [hsqrt]
    calc (Q i)⁻¹ * curvatureNormAt g0 (t i + s / Q i) ((φ i) x)
        ≤ (Q i)⁻¹ * (C / ((maximalTime g0).toReal - (t i + s / Q i))) :=
          mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (hQ i).le)
      _ = C / (Q i * ((maximalTime g0).toReal - (t i + s / Q i))) := by
          field_simp [ne_of_gt (hQ i)]
      _ ≤ C / (-s) := by
          apply div_le_div_of_nonneg_left hCnonneg (by linarith : 0 < -s)
          have hqeq : Q i * ((maximalTime g0).toReal - (t i + s / Q i)) =
              Q i * ((maximalTime g0).toReal - t i) - s := by
            field_simp [ne_of_gt (hQ i)]
            ring
          rw [hqeq]
          have hqT : 0 ≤ Q i * ((maximalTime g0).toReal - t i) :=
            mul_nonneg (hQ i).le (by linarith [htT i])
          linarith
  have hBnonneg : 0 ≤ C / (-s) := div_nonneg hCnonneg (by linarith)
  have hsq := (Real.sqrt_le_left hBnonneg).mp hsqrt_le
  simpa only [metricRm04_apply] using hsq

/-- The time slice of the canonical steady soliton flow is the pullback of the soliton metric,
so the curvature norm at `Φ_s⁻¹ y` is the curvature norm of `h` at `y`, independent of `s`. -/
theorem steadyFlow_normSq_symm
    (h : SmoothRiemannianMetric I3 E3)
    (f : C^∞⟮I3, E3; ℝ⟯)
    (hB : IsSteadyGradientRicciSoliton h f)
    (y : E3) (s : ℝ) :
    normSq0S (steadyFlow h f hB s) ((steadyFlowDiffeomorph h f hB s).symm y) 4
      (metricRm04At (steadyFlow h f hB s) ((steadyFlowDiffeomorph h f hB s).symm y)) =
    normSq0S h y 4 (metricRm04At h y) := by
  let Φ := steadyFlowDiffeomorph h f hB s
  have hsf : steadyFlow h f hB s = Diffeomorph.pullbackMetric h Φ :=
    steadyFlow_eq_pullback h f hB s
  rw [hsf]
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric h Φ]
  rw [metricRmNormSq_pullbackCross h Φ (Φ.symm y)]
  rw [Diffeomorph.apply_symm_apply]

/-- Forward implication of Theorem `thm:criterion`(1): a Bryant blow-up at a finite first
singular time forces the singularity to be Type II.  This is the proof of
`paper/generic-type-i.tex`, lines 373-378. -/
theorem hasTypeIISingularity_of_hasBryantBlowUp
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric I3 M)
    (hbu : HasBryantBlowUp g0) :
    HasTypeIISingularity g0 := by
  rcases hbu with
    ⟨hfin, h, f, hB, _p, t, x, Q, hQ, φ, ht, _htLim, _hQLim, _hExh, _hp, hConv⟩
  rw [hasTypeII_iff_not_hasTypeI g0 hfin]
  intro hI
  rcases hI with ⟨_, C, hC⟩
  have hTpos : 0 < (maximalTime g0).toReal := by
    have hpos : 0 < maximalTime g0 := maximalTime_pos g0
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have hCnonneg : 0 ≤ C := by
    have h0 := hC 0 le_rfl (by simpa using hTpos)
    have hK0 : 0 ≤ curvatureMax g0 0 := curvatureMax_nonneg g0 0
    nlinarith
  have hnotflat : ¬ IsFlatMetric h := hB.2.2.2
  have hnotflat' : ∃ y : E3, metricRm04At h y ≠ 0 := by
    by_contra h
    apply hnotflat
    intro y
    by_contra hy
    exact h ⟨y, hy⟩
  obtain ⟨y0, hy0⟩ := hnotflat'
  have hpos : 0 < normSq0S h y0 4 (metricRm04At h y0) := by
    have hne : normSq0S h y0 4 (metricRm04At h y0) ≠ 0 := by
      intro hzero
      exact hy0 ((normSq0S_eq_zero_iff h y0 4 _).mp hzero)
    exact lt_of_le_of_ne (normSq0S_nonneg h y0 4 _) (Ne.symm hne)
  let c0 : ℝ := Real.sqrt (normSq0S h y0 4 (metricRm04At h y0))
  have hc0 : 0 < c0 := Real.sqrt_pos.mpr hpos
  let s : ℝ := -(C / c0 + 1)
  have hs : s < 0 := by
    dsimp [s]
    have : 0 ≤ C / c0 := div_nonneg hCnonneg hc0.le
    linarith
  have htT : ∀ i, t i < (maximalTime g0).toReal := by
    intro i
    have hlt := (ht i).2
    rw [← ENNReal.ofReal_toReal hfin.ne] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hTpos).mp hlt
  have htime : ∀ᶠ i in atTop,
      Icc (t i - (max 1 (-s)) / Q i) (t i) ⊆ Ico 0 (maximalTime g0).toReal := by
    have h := hConv (Metric.closedBall y0 1) (isCompact_closedBall y0 1)
      (max 1 (-s)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 2 1 (by norm_num)
    filter_upwards [h] with i hi
    exact hi.1
  let Φ := steadyFlowDiffeomorph h f hB.1 s
  let y : E3 := Φ.symm y0
  have hcmp : ∀ ε > 0, ∀ᶠ i in atTop,
      Metric.closedBall y 1 ⊆ (φ i).source ∧
        Nonempty (MetricComparisonOn (fun r => steadyFlow h f hB.1 r)
          (fun r => scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + r / Q i)))
          (φ i) (Metric.closedBall y 1) (Icc (-(max 1 (-s))) 0) 2 ε) := by
    intro ε hε
    have h := hConv (Metric.closedBall y 1) (isCompact_closedBall y 1)
      (max 1 (-s)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 2 ε hε
    filter_upwards [h] with i hi
    exact ⟨hi.2.1, hi.2.2⟩
  have hbound : ∀ᶠ i in atTop,
      normSq0S (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
        ((φ i) y) 4
        (metricRm04At (scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
          ((φ i) y)) ≤ (C / (-s)) ^ 2 :=
    scaled_curvature_eventually_le g0 hC hCnonneg t Q hQ φ y hs htime htT
  have hlim := normSq_steadyFlow_le_of_comparisons h f hB.1
    (fun i r => scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + r / Q i)))
    φ y hs hcmp hbound
  have hEq := steadyFlow_normSq_symm h f hB.1 y0 s
  have hle : c0 ≤ C / (-s) := by
    have hsq : c0 ^ 2 ≤ (C / (-s)) ^ 2 := by
      have hc0sq : c0 ^ 2 = normSq0S h y0 4 (metricRm04At h y0) := by
        dsimp [c0]
        rw [Real.sq_sqrt (normSq0S_nonneg h y0 4 _)]
      rw [hc0sq, ← hEq]
      exact hlim
    have hBnonneg : 0 ≤ C / (-s) := div_nonneg hCnonneg (by linarith)
    have habs : |c0| ≤ |C / (-s)| := (sq_le_sq).mp hsq
    simpa [abs_of_nonneg hc0.le, abs_of_nonneg hBnonneg] using habs
  have hlt : C / (-s) < c0 := by
    have hden : 0 < -s := by linarith
    rw [div_lt_iff₀ hden]
    have hmul : c0 * (-s) = C + c0 := by
      dsimp [s]
      field_simp [hc0.ne']
    rw [hmul]
    linarith
  linarith


/-- For every positive `T` there is a sequence of regular times `T j = T - T/(j+1)` that is
nonnegative, strictly below `T`, and tends to `T`.  This is the sequence `T j ↑ T` used in the
point-picking step of `paper/generic-type-i.tex`, line 381. -/
theorem exists_regularTimes {T : ℝ} (hT : 0 < T) :
    ∃ Tj : ℕ → ℝ, (∀ j, 0 ≤ Tj j ∧ Tj j < T) ∧ Tendsto Tj atTop (𝓝 T) := by
  have hdiv : ∀ j : ℕ, 0 < T / ((j : ℝ) + 1) := fun j =>
    div_pos hT (by positivity)
  have hle : ∀ j : ℕ, T / ((j : ℝ) + 1) ≤ T := by
    intro j
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, hT.le]
  have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun j : ℕ => T - T * ((1 : ℝ) / ((j : ℝ) + 1)))
      atTop (𝓝 (T - T * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
  refine ⟨fun j : ℕ => T - T / ((j : ℝ) + 1), fun j => ⟨?_, ?_⟩, ?_⟩
  · exact sub_nonneg.mpr (hle j)
  · exact sub_lt_self T (hdiv j)
  · simpa [div_eq_mul_inv] using h2

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold I3 ∞ M] [IsManifold I3 1 M] [CompactSpace M] [T2Space M]

/-- The numerical and curvature conclusions of the Type II point-picking step
(`paper/generic-type-i.tex`, lines 382-389) for a fixed sequence `T j ↑ T`.

Besides the defining relations `Q j = |Rm|(p j, t j)` and `A j = (T j - t j) Q j`, this records
the limits `T j → T`, `Q j → ∞`, `A j → ∞`, `t j → T`, `Q j * t j → ∞` and the rescaled
curvature bound `|Rm_{Q j g(t j + s/Q j)}| ≤ A j/(A j - s)` of equation `eq:pick`. -/
def PointPickingData (g0 : SmoothRiemannianMetric I3 M) (Tj : ℕ → ℝ)
    (p : ℕ → M) (t Q A : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ Tj j ∧ Tj j < (maximalTime g0).toReal) ∧
    Tendsto Tj atTop (𝓝 (maximalTime g0).toReal) ∧
    (∀ j, 0 ≤ t j ∧ t j ≤ Tj j) ∧
    (∀ j, Q j = curvatureNormAt g0 (t j) (p j)) ∧
    (∀ j, A j = (Tj j - t j) * Q j) ∧
    (∀ j, 0 ≤ Q j) ∧
    Tendsto Q atTop atTop ∧
    Tendsto A atTop atTop ∧
    Tendsto t atTop (𝓝 (maximalTime g0).toReal) ∧
    Tendsto (fun j => Q j * t j) atTop atTop ∧
    ∀ j, ∀ s : ℝ, -Q j * t j ≤ s → s < A j →
      (Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) (p j) ≤ A j / (A j - s)

omit [CompactSpace M] in
/-- The scales of a point-picking datum are eventually positive, because `Q → ∞`. -/
theorem PointPickingData.eventually_scale_pos
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingData g0 Tj p t Q A) : ∀ᶠ j in atTop, 0 < Q j := by
  obtain ⟨-, -, -, -, -, -, hQlim, -, -, -, -⟩ := hpp
  exact hQlim.eventually (eventually_gt_atTop 0)

omit [CompactSpace M] in
/-- Reindexing a point-picking datum along `j ↦ j + N` gives another point-picking datum; this
is how the eventually positive scales become everywhere positive scales. -/
theorem PointPickingData.shift
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingData g0 Tj p t Q A) (N : ℕ) :
    PointPickingData g0 (fun j => Tj (j + N)) (fun j => p (j + N))
      (fun j => t (j + N)) (fun j => Q (j + N)) (fun j => A (j + N)) := by
  obtain ⟨hTj, hTjlim, ht0, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp
  have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop := tendsto_add_atTop_nat N
  exact ⟨fun j => hTj (j + N), hTjlim.comp hshift, fun j => ht0 (j + N),
    fun j => hQdef (j + N), fun j => hAdef (j + N), fun j => hQnn (j + N),
    hQlim.comp hshift, hAlim.comp hshift, htlim.comp hshift, hQtlim.comp hshift,
    fun j s hs hs' => hbound (j + N) s hs hs'⟩

omit [CompactSpace M] in
/-- Reindexing a point-picking datum along a strictly monotone subsequence gives another
point-picking datum. -/
theorem PointPickingData.comp
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingData g0 Tj p t Q A) {f : ℕ → ℕ} (hf : StrictMono f) :
    PointPickingData g0 (Tj ∘ f) (p ∘ f) (t ∘ f) (Q ∘ f) (A ∘ f) := by
  obtain ⟨hTj, hTjlim, ht0, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp
  have hf_top : Tendsto f atTop atTop := hf.tendsto_atTop
  exact ⟨fun j => hTj (f j), hTjlim.comp hf_top, fun j => ht0 (f j),
    fun j => hQdef (f j), fun j => hAdef (f j), fun j => hQnn (f j),
    hQlim.comp hf_top, hAlim.comp hf_top, htlim.comp hf_top, hQtlim.comp hf_top,
    fun j s hs hs' => hbound (f j) s hs hs'⟩

/-- The conclusion of the eternal-limit analysis: along the point-picking basepoints, the
parabolically rescaled flows converge smoothly to the steady Ricci flow of a Bryant soliton.
This is the data required by `HasBryantBlowUp`, with the times `t j` and scales `Q j` fixed by
the point-picking step. -/
def BryantLimitAlong (g0 : SmoothRiemannianMetric I3 M) (p : ℕ → M) (t Q : ℕ → ℝ)
    (hQ : ∀ j, 0 < Q j) : Prop :=
  ∃ (h : SmoothRiemannianMetric I3 E3) (f : C^∞⟮I3, E3; ℝ⟯) (hB : IsBryantSoliton h f)
    (p₀ : E3) (φ : ℕ → PartialDiffeomorph I3 I3 E3 M ∞),
    (∀ j, p₀ ∈ (φ j).source ∧ φ j p₀ = p j) ∧
      ExhaustsByOpen (fun j => (φ j).source) ∧
      ∀ (K : Set E3), IsCompact K → ∀ A : ℝ, 0 < A → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
        ∀ᶠ j in atTop, K ⊆ (φ j).source ∧
          Nonempty (MetricComparisonOn (fun s => steadyFlow h f hB.1 s)
            (fun s => scaleMetric (Q j) (hQ j) (maximalFlowMetric g0 (t j + s / Q j)))
            (φ j) K (Icc (-A) 0) k η)

/-- **The isolated eternal-limit bridge** (`paper/generic-type-i.tex`, lines 384-406).

For every finite-time Type II singularity, every sequence `T j ↑ T`, and every point-picking
datum, the parabolically rescaled flows converge smoothly to a Bryant steady soliton flow along
the point-picking basepoints.

This bridge is derived from the single extraction hypothesis `eternalExtraction` of
`Criterion/Extraction.lean` (`eternalLimitBridge_of_eternalExtraction`).  That file proves the
compact-limit exclusion on the arbitrary limit manifold (`EternalLimit.not_compactSpace`), the
Brendle classification step (`EternalLimit.bryant_isometry`, using
`GenericTypeI.Blackbox.brendle_thm13`), the shrinking-cylinder exclusion
(`no_cylindrical_eternal_limit`), and the transport of the `MetricComparisonOn` witnesses across
`Φ : E3 ≃ₘ N` (`bryantLimitAlong_of_limitN`).  The endpoint is
`thmCriterionPart1_of_eternalExtraction`. -/
def eternalLimitBridge : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [Nonempty M]
    (g0 : SmoothRiemannianMetric I3 M),
    HasTypeIISingularity g0 →
      ∀ (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ),
        PointPickingData g0 Tj p t Q A → ∀ hQ : ∀ j, 0 < Q j,
          ∃ (f : ℕ → ℕ), StrictMono f ∧
            BryantLimitAlong g0 (p ∘ f) (t ∘ f) (Q ∘ f) (fun j => hQ (f j))

/-- The packaging step: smooth convergence of the rescaled flows to a Bryant steady flow along
the point-picking data yields `HasBryantBlowUp` (`BlowUp.lean`), because the point-picking
limits supply the remaining requirements on the times and scales. -/
theorem hasBryantBlowUp_of_bryantLimitAlong
    (g0 : SmoothRiemannianMetric I3 M) (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ)
    (hpp : PointPickingData g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j)
    (hfin : maximalTime g0 < ⊤)
    (hlim : BryantLimitAlong g0 p t Q hQ) :
    HasBryantBlowUp g0 := by
  obtain ⟨h, f, hB, p₀, φ, hpφ, hexh, hconv⟩ := hlim
  obtain ⟨hTj, hTjlim, ht0, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp
  have hTpos : 0 < (maximalTime g0).toReal :=
    ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  refine ⟨hfin, h, f, hB, p₀, t, p, Q, hQ, φ, ?_, htlim, hQlim, hexh, hpφ, ?_⟩
  · intro j
    refine ⟨(ht0 j).1, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hTpos).mpr
      (lt_of_le_of_lt (ht0 j).2 (hTj j).2)
  · intro K hK A hA k η hη
    have hAQ : Tendsto (fun j => A / Q j) atTop (𝓝 0) := by
      have hinv : Tendsto (fun j => (Q j)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hQlim
      have hmul : Tendsto (fun j => A * (Q j)⁻¹) atTop (𝓝 (A * 0)) :=
        tendsto_const_nhds.mul hinv
      simpa [div_eq_mul_inv] using hmul
    have hsub : Tendsto (fun j => t j - A / Q j) atTop
        (𝓝 ((maximalTime g0).toReal - 0)) := htlim.sub hAQ
    have hpos : ∀ᶠ j in atTop, 0 < t j - A / Q j :=
      hsub.eventually (eventually_gt_nhds (by simpa using hTpos))
    filter_upwards [hconv K hK A hA k η hη, hpos] with j hj hlow
    refine ⟨?_, hj.1, hj.2⟩
    intro x hx
    exact ⟨le_trans hlow.le hx.1,
      lt_of_le_of_lt hx.2 (lt_of_le_of_lt (ht0 j).2 (hTj j).2)⟩

omit [CompactSpace M] in
/-- On an empty closed three-manifold the curvature maximum vanishes, so a Type II singularity
cannot exist (the Type II condition would ask for `0 < 0`). -/
theorem not_hasTypeIISingularity_of_isEmpty (hE : IsEmpty M)
    (g0 : SmoothRiemannianMetric I3 M) :
    ¬ HasTypeIISingularity g0 := by
  rintro ⟨-, h⟩
  obtain ⟨t, -, -, hlt⟩ := h 0
  have hK : curvatureMax g0 t = 0 := by
    unfold curvatureMax
    have hrange : Set.range (curvatureNormAt g0 t) = ∅ := by
      ext y
      constructor
      · rintro ⟨x, -⟩
        exact hE.false x
      · intro hy
        exact absurd hy (by simp)
    rw [hrange, Real.sSup_empty]
  rw [hK, mul_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Type II singularities produce a Bryant blow-up under the eternal-limit bridge
(`paper/generic-type-i.tex`, lines 380-406). -/
theorem hasBryantBlowUp_of_hasTypeIISingularity_of_bridge [Nonempty M]
    (hbr : eternalLimitBridge.{u}) (g0 : SmoothRiemannianMetric I3 M)
    (hII : HasTypeIISingularity g0) :
    HasBryantBlowUp g0 := by
  have hfin : maximalTime g0 < ⊤ := hII.1
  have hTpos : 0 < (maximalTime g0).toReal :=
    ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  obtain ⟨Tj, hTj, hTjlim⟩ := exists_regularTimes hTpos
  obtain ⟨p, t, Q, A, ht, hQdef, hAdef, _hmax, hQnn, hQlim, hAlim, htlim, hQtlim,
    hbound⟩ :=
    typeII_point_picking (M := M) g0 hII Tj (fun j => (hTj j).1)
      (fun j => (hTj j).2) hTjlim
  have hpp : PointPickingData g0 Tj p t Q A :=
    ⟨hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (PointPickingData.eventually_scale_pos hpp)
  have hpp' : PointPickingData g0 (fun j => Tj (j + N)) (fun j => p (j + N))
      (fun j => t (j + N)) (fun j => Q (j + N)) (fun j => A (j + N)) := hpp.shift N
  have hQ' : ∀ j, 0 < Q (j + N) := fun j => hN (j + N) (by omega)
  obtain ⟨f, hf, hlim⟩ := hbr (M := M) g0 hII _ _ _ _ _ hpp' hQ'
  exact hasBryantBlowUp_of_bryantLimitAlong g0 (fun j => Tj (f j + N)) (fun j => p (f j + N))
    (fun j => t (f j + N)) (fun j => Q (f j + N)) (fun j => A (f j + N))
    (hpp'.comp hf) (fun j => hQ' (f j)) hfin hlim

/-- Point-picking data always exist for a nonempty finite-time Type II singularity. -/
theorem exists_pointPickingData [Nonempty M] (g0 : SmoothRiemannianMetric I3 M)
    (hII : HasTypeIISingularity g0) :
    ∃ (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ), PointPickingData g0 Tj p t Q A := by
  have hfin : maximalTime g0 < ⊤ := hII.1
  have hTpos : 0 < (maximalTime g0).toReal :=
    ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  obtain ⟨Tj, hTj, hTjlim⟩ := exists_regularTimes hTpos
  obtain ⟨p, t, Q, A, ht, hQdef, hAdef, _hmax, hQnn, hQlim, hAlim, htlim, hQtlim,
    hbound⟩ :=
    typeII_point_picking (M := M) g0 hII Tj (fun j => (hTj j).1) (fun j => (hTj j).2) hTjlim
  exact ⟨Tj, p, t, Q, A, hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim,
    hbound⟩

/-- Theorem `thm:criterion`(1) under the eternal-limit bridge, including the empty manifold
case (where both sides are false). -/
theorem hasTypeIISingularity_iff_hasBryantBlowUp_of_bridge
    (hbr : eternalLimitBridge.{u}) (g0 : SmoothRiemannianMetric I3 M) :
    HasBryantBlowUp g0 ↔ HasTypeIISingularity g0 := by
  constructor
  · exact hasTypeIISingularity_of_hasBryantBlowUp g0
  · intro hII
    rcases isEmpty_or_nonempty M with hE | hN
    · exact absurd hII (not_hasTypeIISingularity_of_isEmpty hE g0)
    · exact letI : Nonempty M := hN
        hasBryantBlowUp_of_hasTypeIISingularity_of_bridge hbr g0 hII

/-- Theorem `thm:criterion`(1) (`paper/generic-type-i.tex`, line 335) follows from the
eternal-limit bridge. -/
theorem thmCriterionPart1_of_eternalLimitBridge (hbr : eternalLimitBridge.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    ThmCriterionPart1Statement M := by
  unfold ThmCriterionPart1Statement
  intro g
  exact hasTypeIISingularity_iff_hasBryantBlowUp_of_bridge hbr g.toMetric



end GenericTypeI
