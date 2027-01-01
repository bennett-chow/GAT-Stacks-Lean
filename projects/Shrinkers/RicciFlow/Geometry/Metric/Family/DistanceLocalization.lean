/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.SpacetimeDistance
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Topology.FiberBundle.Separation

/-!
# Localization by the actual evolving distance

Continuous profiles and shifts preserve closed-slab continuity. A C1 profile
and a locally Lipschitz shift preserve chartwise local Lipschitz regularity on
any time subset. A nonnegative shift and a profile vanishing at arguments at
least two put all spatial supports in one explicit initial-metric ball.

Completeness of a reference slice makes the corresponding ball compact and
also makes every bounded closed moving-ball tube compact. Its radius may
depend on this family's comparison constant; no uniform bound over a sequence
is asserted or needed. Preconnectedness prevents infinite distance from being
mistaken for zero after taking real values.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M] [RegularSpace M]

/-- Continuous profiles and time shifts preserve the actual joint distance continuity,
including both endpoints of the closed time slab. -/
theorem continuousOn_distance_profile
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (p : M) {φ σ : ℝ → ℝ} (hφ : Continuous φ) (hσ : ContinuousOn σ (Icc a b))
    (scale : ℝ) :
    ContinuousOn (fun z : ℝ × M =>
      φ (((riemannianEDistOf (g z.1) p z.2).toReal + σ z.1) / scale))
      (Icc a b ×ˢ univ) := by
  have hd := continuousOn_spacetime_distance_of_exp_comparison g hab hK hcmp p
  have hs : ContinuousOn (fun z : ℝ × M => σ z.1) (Icc a b ×ˢ univ) :=
    hσ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  exact hφ.comp_continuousOn ((hd.add hs).div_const scale)

/-- A C1 profile and a locally Lipschitz time shift preserve chartwise local Lipschitz
regularity of actual distance on any subset of the comparison slab. -/
theorem locallyLipschitzOn_chart_distance_profile
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (p : M) {φ σ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {J : Set ℝ} (hJ : J ⊆ Icc a b) (hσ : LocallyLipschitzOn J σ)
    (scale : ℝ) (α : M) :
    LocallyLipschitzOn (J ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E =>
        φ (((riemannianEDistOf (g z.1) p ((extChartAt I α).symm z.2)).toReal + σ z.1) /
          scale)) := by
  have hd := (locallyLipschitzOn_chart_distance_of_exp_comparison g hab hK hcmp p α).mono
    (show J ×ˢ (extChartAt I α).target ⊆ Icc a b ×ˢ (extChartAt I α).target from
      fun _ hz => ⟨hJ hz.1, hz.2⟩)
  have hs : LocallyLipschitzOn (J ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E => σ z.1) :=
    hσ.comp LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn (fun _ hz => hz.1)
  have hF : ContDiff ℝ 1 (fun z : ℝ × ℝ => φ ((z.1 + z.2) / scale)) :=
    hφ.comp ((contDiff_fst.add contDiff_snd).div_const scale)
  exact hF.locallyLipschitz.locallyLipschitzOn.comp (hd.prodMk hs) (mapsTo_univ _ _)

/-- A nonnegative shift cannot enlarge the support of a distance profile. Exponential
comparison places every time slice in one explicit initial-metric closed ball. -/
theorem distance_profile_tsupport_subset_initial_ball
    (g : ℝ → SmoothRiemannianMetric I M) {a b K scale : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hscale : 0 < scale)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (p : M) {φ σ : ℝ → ℝ} (hφzero : ∀ s, 2 ≤ s → φ s = 0)
    (hσ : ∀ t ∈ Icc a b, 0 ≤ σ t) {t : ℝ} (ht : t ∈ Icc a b) :
    tsupport (fun x => φ (((riemannianEDistOf (g t) p x).toReal + σ t) / scale)) ⊆
      riemannianClosedBallOf (g a) p (Real.exp (K * (b - a)) * (2 * scale)) := by
  have hclosed : IsClosed
      (riemannianClosedBallOf (g a) p (Real.exp (K * (b - a)) * (2 * scale))) := by
    let : PseudoMetricSpace M := (g a).toPseudoMetricSpace
    change IsClosed {x : M | edist p x ≤ ENNReal.ofReal (Real.exp (K * (b - a)) * (2 * scale))}
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  apply closure_minimal ?_ hclosed
  intro x hx
  have harg : ((riemannianEDistOf (g t) p x).toReal + σ t) / scale < 2 := by
    by_contra hn
    exact hx (hφzero _ (le_of_not_gt hn))
  have hd : (riemannianEDistOf (g t) p x).toReal ≤ 2 * scale := by
    have h := (div_lt_iff₀ hscale).mp harg
    linarith only [h, hσ t ht]
  have htime : |a - t| ≤ b - a := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
    linarith only [ht.2]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime hK)
  have hcmp' : (riemannianEDistOf (g a) p x).toReal ≤
      Real.exp (K * |a - t|) * (riemannianEDistOf (g t) p x).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top (g t) p x))
      (hcmp a ⟨le_rfl, hab⟩ t ht p x)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hreal : (riemannianEDistOf (g a) p x).toReal ≤
      Real.exp (K * (b - a)) * (2 * scale) :=
    hcmp'.trans ((mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le))
  change riemannianEDistOf (g a) p x ≤ ENNReal.ofReal _
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g a) p x)]
  exact ENNReal.ofReal_le_ofReal hreal

omit [RegularSpace M] in
/-- Completeness of the initial slice makes the same explicit support ball compact.
Completeness of other slices is unnecessary for this support conclusion. -/
theorem distance_profile_uniform_compact_support
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b K scale : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hscale : 0 < scale)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (hg : RiemannianMetricComplete (g a)) (p : M)
    {φ σ : ℝ → ℝ} (hφzero : ∀ s, 2 ≤ s → φ s = 0)
    (hσ : ∀ t ∈ Icc a b, 0 ≤ σ t) :
    let C := riemannianClosedBallOf (g a) p (Real.exp (K * (b - a)) * (2 * scale))
    IsCompact C ∧ ∀ t ∈ Icc a b,
      tsupport (fun x => φ (((riemannianEDistOf (g t) p x).toReal + σ t) / scale)) ⊆ C := by
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  exact ⟨hg.closedEBall_isCompact p _, fun _ ht =>
    distance_profile_tsupport_subset_initial_ball g hab hK hscale hcmp p hφzero hσ ht⟩

omit [RegularSpace M] in
/-- A bounded closed moving-distance tube is compact when one reference slice is
complete and the actual distances have a uniform exponential comparison. -/
theorem isCompact_moving_closed_ball_of_exp_comparison
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R τ : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hτ : τ ∈ Icc a b)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (hg : RiemannianMetricComplete (g τ)) (p : M) :
    IsCompact {z : ℝ × M | z.1 ∈ Icc a b ∧ (riemannianEDistOf (g z.1) p z.2).toReal ≤ R} := by
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hc := continuousOn_spacetime_distance_of_exp_comparison g hab hK hcmp p
  have hclosed : IsClosed
      {z : ℝ × M | z.1 ∈ Icc a b ∧ (riemannianEDistOf (g z.1) p z.2).toReal ≤ R} := by
    convert hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
      (isClosed_Iic (a := R)) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Iic]
  refine ((isCompact_Icc : IsCompact (Icc a b)).prod
    (hg.closedEBall_isCompact p (Real.exp (K * (b - a)) * R))).of_isClosed_subset hclosed ?_
  intro z hz
  refine ⟨hz.1, ?_⟩
  have htime : |τ - z.1| ≤ b - a := by
    rw [abs_sub_le_iff]
    constructor <;> linarith only [hτ.1, hτ.2, hz.1.1, hz.1.2]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime hK)
  have hcmp' : (riemannianEDistOf (g τ) p z.2).toReal ≤
      Real.exp (K * |τ - z.1|) * (riemannianEDistOf (g z.1) p z.2).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top (g z.1) p z.2))
      (hcmp τ hτ z.1 hz.1 p z.2)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hreal : (riemannianEDistOf (g τ) p z.2).toReal ≤ Real.exp (K * (b - a)) * R :=
    hcmp'.trans ((mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le))
  change riemannianEDistOf (g τ) p z.2 ≤ ENNReal.ofReal _
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g τ) p z.2)]
  exact ENNReal.ofReal_le_ofReal hreal

end RicciFlow.Geometry.Metric
