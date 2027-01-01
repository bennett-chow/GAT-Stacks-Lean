/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetGram

/-! # The coefficients of the rescaled equation

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. With `Φ_n = blowupChart p L τ_n`, `s_n(σ) = t - τ_n (T₀ + σ)`, the
rescaled density `w_n(σ, z) = u_n(T₀ + σ, z)` solves `∂_σ w = Δ_{B_n(σ)} w + c_n w`, where

* `blowupMetric … n σ z = τ_n⁻¹ Φ_n^* g(s_n(σ))` at `z` (the coordinate metric `B_n`);
* `blowupPotential … n (σ, z) = τ_n · ½ tr ∂_t g (s_n(σ), Φ_n z)` (the potential `c_n`).

Here we prove the coefficient hypotheses of the Euclidean interior estimate
`EuclideanParabolicInteriorStatement` on the window `(-η, η) × B(0, R)`:

* `blowupMetric_uniformlySmooth`: `(σ, z, u, u') ↦ B_n(σ, z)(u, u')` is eventually uniformly
  smooth, since it equals `H((τ_n, √τ_n), σ, z, u, u')` for the fixed smooth function
  `H = blowupGramParam` (`blowupChart_pullback_eq`), and `(τ_n, √τ_n) → 0`;
* `blowupPotential_uniformlySmooth`: likewise for `c_n`;
* `eventually_blowupMetric_elliptic`: eventually `B_n(σ, z)(w, w) ≥ ½ ‖w‖²` on the window,
  since `B_n(σ, z) → ⟪·, ·⟫` uniformly (`blowupGram_centre` and continuity of the chart Gram
  entries at `(t, e(p))`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis chartGramMatrix)
open DifferentialGeometry.Geometry.Operator (chartGramOnE)
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Topology Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

section Coeff

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

/-- **The rescaled coordinate metric** `B_n(σ, z) = τ_n⁻¹ Φ_n^* g(t - τ_n (T₀ + σ))`. -/
def blowupMetric (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (t : ℝ) (τs : ℕ → ℝ)
    (T₀ : ℝ) (n : ℕ) (σ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (τs n)⁻¹ • pullbackMetricCoefficients (g (t - τs n * (T₀ + σ))) (blowupChart p L (τs n)) z

/-- **The potential of the rescaled equation** `c_n(σ, z) = τ_n · ½ tr ∂_t g`. -/
def blowupPotential (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (t : ℝ) (τs : ℕ → ℝ)
    (T₀ : ℝ) (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  τs n * ((1 / 2) * traceTimeDerivMetric (𝓡 m) g (t - τs n * (T₀ + q.1))
    (blowupChart p L (τs n) q.2))

/-- **The shifted rescaled density** `w_n(σ, z) = u_n(T₀ + σ, z)`. -/
def blowupShifted (p : M) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : ℝ → M → ℝ) (t : ℝ) (τs : ℕ → ℝ) (T₀ : ℝ) (n : ℕ)
    (q : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  blowupRescaled p L v t τs n (T₀ + q.1) q.2

/-- The coordinate metric as a fixed function of the parameters `(a, b) = (τ, √τ)`. -/
def blowupGramParam (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (t T₀ : ℝ)
    (x : (ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m)) : ℝ :=
  blowupGram g p (t - x.1.1 * (T₀ + x.2.1), extChartAt (𝓡 m) p p + x.1.2 • L.symm x.2.2.1,
    L.symm x.2.2.2.1, L.symm x.2.2.2.2)

/-- The potential as a fixed function of the parameters `(a, b) = (τ, √τ)`. -/
def blowupTraceParam (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (t T₀ : ℝ)
    (x : (ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  x.1.1 * ((1 / 2) * traceTimeDerivMetric (𝓡 m) g (t - x.1.1 * (T₀ + x.2.1))
    ((extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + x.1.2 • L.symm x.2.2)))

omit [IsManifold (𝓡 m) ∞ M] in
/-- Small parameters move the time and the chart point little, on a bounded window. -/
theorem blowup_window_small (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (T₀ η R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b σ : ℝ, ∀ z : EuclideanSpace ℝ (Fin m), |a| ≤ ε → |b| ≤ ε →
      |σ| < η → ‖z‖ < R → |a * (T₀ + σ)| < δ ∧ ‖b • L.symm z‖ < δ := by
  set CL := ‖(L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ with hCL
  set K₁ := |T₀| + |η| + 1 with hK₁
  set K₂ := (CL + 1) * (|R| + 1) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨δ / (K₁ + K₂), by positivity, fun a b σ z ha hb hσ hz => ⟨?_, ?_⟩⟩
  · have h1 : |T₀ + σ| ≤ K₁ := by
      have := abs_add_le T₀ σ
      linarith [le_abs_self η]
    rw [abs_mul]
    calc |a| * |T₀ + σ| ≤ δ / (K₁ + K₂) * K₁ := mul_le_mul ha h1 (abs_nonneg _) (by positivity)
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  · have h2 : ‖L.symm z‖ ≤ K₂ := by
      have h := (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).le_opNorm z
      have hz' : ‖z‖ ≤ |R| + 1 := by linarith [le_abs_self R]
      calc ‖L.symm z‖ ≤ CL * ‖z‖ := by simpa using h
        _ ≤ K₂ := mul_le_mul (by linarith) hz' (norm_nonneg _) (by positivity)
    rw [norm_smul, Real.norm_eq_abs]
    calc |b| * ‖L.symm z‖ ≤ δ / (K₁ + K₂) * K₂ := mul_le_mul hb h2 (norm_nonneg _) (by positivity)
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

omit [IsManifold (𝓡 m) ∞ M] in
/-- Small parameters keep the time in `(c, d)` and the chart point in the chart target. -/
theorem blowup_window_mem {c d t : ℝ} (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (T₀ η R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b σ : ℝ, ∀ z : EuclideanSpace ℝ (Fin m), |a| ≤ ε → |b| ≤ ε →
      |σ| < η → ‖z‖ < R → t - a * (T₀ + σ) ∈ Ioo c d ∧
        extChartAt (𝓡 m) p p + b • L.symm z ∈ (extChartAt (𝓡 m) p).target := by
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓡 m) p)
    (extChartAt (𝓡 m) p p) (mem_extChartAt_target p)
  set δ := min (min (t - c) (d - t)) r with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) hr
  obtain ⟨ε, hε, hsmall⟩ := blowup_window_small L T₀ η R hδ0
  refine ⟨ε, hε, fun a b σ z ha hb hσ hz => ?_⟩
  obtain ⟨h1, h2⟩ := hsmall a b σ z ha hb hσ hz
  have h1' := abs_lt.mp h1
  have hδ1 : δ ≤ t - c := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ d - t := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨⟨by linarith [h1'.2], by linarith [h1'.1]⟩, hrt ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact h2.trans_le (min_le_right _ _)

omit [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] in
/-- The parameters `(τ_n, √τ_n)` tend to `0`. -/
theorem tendsto_blowupParam {τs : ℕ → ℝ} (hτs : Tendsto τs atTop (𝓝 0)) :
    Tendsto (fun n => (τs n, Real.sqrt (τs n))) atTop (𝓝 (0 : ℝ × ℝ)) := by
  have hsq : Tendsto (fun n => Real.sqrt (τs n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hτs
    rw [Real.sqrt_zero] at h
    exact h
  exact hτs.prodMk_nhds hsq

omit [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] in
/-- Coordinates of a point of the closed `ε`-ball in `ℝ × ℝ`. -/
theorem abs_le_of_mem_closedBall_zero {x : ℝ × ℝ} {ε : ℝ} (hx : x ∈ closedBall (0 : ℝ × ℝ) ε) :
    |x.1| ≤ ε ∧ |x.2| ≤ ε := by
  rw [mem_closedBall_zero_iff] at hx
  exact ⟨le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le x) hx,
    le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le x) hx⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] in
/-- Eventually both parameters are at most `ε`. -/
theorem eventually_blowupParam_le {τs : ℕ → ℝ} (hτs : Tendsto τs atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, |τs n| ≤ ε ∧ |Real.sqrt (τs n)| ≤ ε :=
  ((tendsto_blowupParam hτs).eventually (Metric.closedBall_mem_nhds _ hε)).mono fun _ hn =>
    abs_le_of_mem_closedBall_zero hn

/-- **The coordinate metrics are eventually uniformly smooth on the window.** -/
theorem blowupMetric_uniformlySmooth {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) (T₀ η R : ℝ) :
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (ball (0 : EuclideanSpace ℝ (Fin m)) R ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))))
      (fun n (q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin m)) => blowupMetric g p L t τs T₀ n q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨ε, hε, hwin⟩ := blowup_window_mem hct htd p L T₀ η R
  set W := Ioo (-η) η ×ˢ (ball (0 : EuclideanSpace ℝ (Fin m)) R ×ˢ
    (univ : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))) with hWdef
  have hW : IsOpen W := isOpen_Ioo.prod (isOpen_ball.prod isOpen_univ)
  set V : Set ((ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m)) :=
    (fun x => t - x.1.1 * (T₀ + x.2.1)) ⁻¹' Ioo c d ∩
      (fun x => extChartAt (𝓡 m) p p + x.1.2 • L.symm x.2.2.1) ⁻¹' (extChartAt (𝓡 m) p).target
    with hVdef
  have hV : IsOpen V :=
    (isOpen_Ioo.preimage (by fun_prop)).inter
      ((isOpen_extChartAt_target p).preimage (by fun_prop))
  have hH : ContDiffOn ℝ ∞ (blowupGramParam g p L t T₀) V := by
    refine (contDiffOn_blowupGram hsm p).comp (by fun_prop) ?_
    exact fun x hx => ⟨hx.1, hx.2, mem_univ _⟩
  have hmem : ∀ x : (ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m), |x.1.1| ≤ ε → |x.1.2| ≤ ε → x.2 ∈ W → x ∈ V := by
    intro x h1 h2 hx
    obtain ⟨hs, hy⟩ := hwin x.1.1 x.1.2 x.2.1 x.2.2.1 h1 h2 (abs_lt.mpr ⟨hx.1.1, hx.1.2⟩)
      (mem_ball_zero_iff.mp hx.2.1)
    exact ⟨hs, hy⟩
  have hpar := eventuallyUniformlySmoothOnVec_param hW hV hH (tendsto_blowupParam hτs)
    ((eventually_blowupParam_le hτs hε).mono fun n hn x hx => hmem _ hn.1 hn.2 hx)
    (fun Q _ hQW => ⟨ε, hε, fun x hx =>
      hmem x (abs_le_of_mem_closedBall_zero hx.1).1 (abs_le_of_mem_closedBall_zero hx.1).2
        (hQW hx.2)⟩)
  refine EventuallyUniformlySmoothOnVec.congr hW hpar ?_
  filter_upwards [eventually_blowupParam_le hτs hε] with n hn q hq
  obtain ⟨-, hy⟩ := hwin _ _ q.1 q.2.1 hn.1 hn.2 (abs_lt.mpr ⟨hq.1.1, hq.1.2⟩)
    (mem_ball_zero_iff.mp hq.2.1)
  simp only [blowupMetric, smul_apply, smul_eq_mul]
  exact blowupChart_pullback_eq g p L (hτs0 n) _ hy _ _

/-- **The potentials are eventually uniformly smooth on the window.** -/
theorem blowupPotential_uniformlySmooth {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τs : ℕ → ℝ}
    (hτs : Tendsto τs atTop (𝓝 0)) (T₀ η R : ℝ) :
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R)
      (blowupPotential g p L t τs T₀) := by
  obtain ⟨ε, hε, hwin⟩ := blowup_window_mem hct htd p L T₀ η R
  set W := Ioo (-η) η ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R with hWdef
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_ball
  set V : Set ((ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m)) :=
    (fun x => t - x.1.1 * (T₀ + x.2.1)) ⁻¹' Ioo c d ∩
      (fun x => extChartAt (𝓡 m) p p + x.1.2 • L.symm x.2.2) ⁻¹' (extChartAt (𝓡 m) p).target
    with hVdef
  have hV : IsOpen V :=
    (isOpen_Ioo.preimage (by fun_prop)).inter
      ((isOpen_extChartAt_target p).preimage (by fun_prop))
  have hH : ContDiffOn ℝ ∞ (blowupTraceParam g p L t T₀) V := by
    have htr := contDiffOn_traceTimeDeriv_chart hsm p
    have hcomp := htr.comp (s := V)
      (f := fun x : (ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m) =>
        (t - x.1.1 * (T₀ + x.2.1), extChartAt (𝓡 m) p p + x.1.2 • L.symm x.2.2))
      (by fun_prop) (fun x hx => ⟨hx.1, hx.2⟩)
    exact (contDiff_fst.comp contDiff_fst).contDiffOn.mul (contDiffOn_const.mul hcomp)
  have hmem : ∀ x : (ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m),
      |x.1.1| ≤ ε → |x.1.2| ≤ ε → x.2 ∈ W → x ∈ V := by
    intro x h1 h2 hx
    obtain ⟨hs, hy⟩ := hwin x.1.1 x.1.2 x.2.1 x.2.2 h1 h2 (abs_lt.mpr ⟨hx.1.1, hx.1.2⟩)
      (mem_ball_zero_iff.mp hx.2)
    exact ⟨hs, hy⟩
  have hpar := eventuallyUniformlySmoothOnVec_param hW hV hH (tendsto_blowupParam hτs)
    ((eventually_blowupParam_le hτs hε).mono fun n hn x hx => hmem _ hn.1 hn.2 hx)
    (fun Q _ hQW => ⟨ε, hε, fun x hx =>
      hmem x (abs_le_of_mem_closedBall_zero hx.1).1 (abs_le_of_mem_closedBall_zero hx.1).2
        (hQW hx.2)⟩)
  exact EventuallyUniformlySmoothOnVec.congr hW hpar
    (Eventually.of_forall fun n q _ => rfl)

/-- **Eventual ellipticity of the coordinate metrics on the window.** -/
theorem eventually_blowupMetric_elliptic {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) (T₀ η R : ℝ) :
    ∀ᶠ n in atTop, ∀ σ : ℝ, |σ| < η → ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ < R →
      ∀ w : EuclideanSpace ℝ (Fin m), (1 / 2) * ‖w‖ ^ 2 ≤ blowupMetric g p L t τs T₀ n σ z w w := by
  set b := chartModelBasis (EuclideanSpace ℝ (Fin m)) with hb
  set ep := extChartAt (𝓡 m) p p with hep
  set k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) → ℝ := fun i =>
    ‖(LinearMap.toContinuousLinearMap (b.coord i)).comp
      (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ with hk
  set κ := ∑ i, ∑ j, k i * k j with hκ
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set ε₀ := 1 / (2 * (κ + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hκε : κ * ε₀ ≤ 1 / 2 := by
    rw [hε₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcont : ∀ i j, ContinuousAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) => chartGramOnE (g q.1) p i j q.2) (t, ep) :=
    fun i j => (contDiffOn_chartGramOnE_family hsm p i j).continuousOn.continuousAt
      (prod_mem_nhds (Ioo_mem_nhds hct htd) (extChartAt_target_mem_nhds p))
  have hev : ∀ᶠ q in 𝓝 (t, ep), ∀ i j,
      |chartGramOnE (g q.1) p i j q.2 - chartGramOnE (g t) p i j ep| < ε₀ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact ((hcont i j).eventually (Metric.ball_mem_nhds _ hε₀0)).mono fun q hq => by
      simpa [Real.dist_eq] using hq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  obtain ⟨ε, hε, hwin⟩ := blowup_window_mem hct htd p L T₀ η R
  obtain ⟨ε', hε', hsmall⟩ := blowup_window_small L T₀ η R hδ
  filter_upwards [eventually_blowupParam_le hτs (lt_min hε hε')] with n hn σ hσ z hz w
  have hn1 := hn.1.trans (min_le_left _ _)
  have hn2 := hn.2.trans (min_le_left _ _)
  have hn1' := hn.1.trans (min_le_right _ _)
  have hn2' := hn.2.trans (min_le_right _ _)
  obtain ⟨-, hy⟩ := hwin _ _ σ z hn1 hn2 hσ hz
  obtain ⟨h1, h2⟩ := hsmall _ _ σ z hn1' hn2' hσ hz
  set s := t - τs n * (T₀ + σ) with hs
  set x := ep + Real.sqrt (τs n) • L.symm z with hx
  have hq : (s, x) ∈ ball (t, ep) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
    constructor
    · rw [hs, show t - τs n * (T₀ + σ) - t = -(τs n * (T₀ + σ)) by ring, abs_neg]
      exact h1
    · rw [hx, add_sub_cancel_left]
      exact h2
  have hG := hball hq
  simp only [blowupMetric, smul_apply, smul_eq_mul]
  rw [blowupChart_pullback_eq g p L (hτs0 n) _ hy]
  have hcen := blowupGram_centre g p t L hL w
  have hr : ∀ i, |b.repr (L.symm w) i| ≤ k i * ‖w‖ := fun i => by
    have := ((LinearMap.toContinuousLinearMap (b.coord i)).comp
      (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))).le_opNorm w
    simpa [hk, Real.norm_eq_abs] using this
  have hdiff : |blowupGram g p (s, x, L.symm w, L.symm w) -
      blowupGram g p (t, ep, L.symm w, L.symm w)| ≤ κ * ε₀ * ‖w‖ ^ 2 := by
    simp only [blowupGram, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, |∑ j, (b.repr (L.symm w) i * b.repr (L.symm w) j *
            chartGramOnE (g s) p i j x - b.repr (L.symm w) i * b.repr (L.symm w) j *
            chartGramOnE (g t) p i j ep)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |b.repr (L.symm w) i * b.repr (L.symm w) j *
            chartGramOnE (g s) p i j x - b.repr (L.symm w) i * b.repr (L.symm w) j *
            chartGramOnE (g t) p i j ep| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, (k i * ‖w‖) * (k j * ‖w‖) * ε₀ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [← mul_sub, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hr i) (hr j) (abs_nonneg _) (by positivity))
            (hG i j).le (abs_nonneg _) (by positivity)
      _ = κ * ε₀ * ‖w‖ ^ 2 := by
          rw [hκ, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hlow := (abs_le.mp hdiff).1
  rw [hcen] at hlow
  nlinarith [mul_nonneg (sub_nonneg.mpr hκε) (sq_nonneg ‖w‖)]

end Coeff

end RicciFlow.Bamler.Structure
