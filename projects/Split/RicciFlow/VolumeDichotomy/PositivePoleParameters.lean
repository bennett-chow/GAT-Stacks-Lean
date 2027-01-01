/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole
import RicciFlow.VolumeDichotomy.CenteredSpacetimeValues

/-! # Quantitative normalization at the shifted conjugate heat-kernel pole -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem scaledCanonicalPotential_derivative
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) (x : M) :
    HasDerivAt (fun v => scalarCanonicalPotential hn (v / Q) x)
      (-(1 - s / Q) * metricScalarAt (localSignScaledMetric hn Q hQ s) x) s := by
  have h := (localSign_scalarPotential_time_derivative hn ((div_lt_one hQ).mpr hs) x).comp s
    ((hasDerivAt_id s).div_const Q)
  convert h using 1
  · rfl
  unfold localSignScaledMetric
  rw [metricScalarAt_scaleMetric]
  change _ = (-(1 - s / Q) * metricScalarAt (scalarCanonicalMetric hn (s / Q)) x) * (1 / Q)
  ring

namespace CenteredSmoothFlowChart
variable [NeZero (Module.finrank ℝ E)] (hn : normalizedGradientRicciSoliton g f)
  {x : ℕ → M} {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
  (hh : 0 < h) (hsmall : h < m / 4)
  (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
    (-h) h (by linarith) r R)

include hsmall in
/-- The dimensional potential at the shifted pole changes by a uniformly
bounded amount. This estimate uses the actual scalar on the entire center worldline. -/
theorem shifted_pole_potential_bounded_change :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a ∈ Icc 0 (h / 2), let z := x (c.seq n)
      |scalarCanonicalPotential hn (a / metricScalarAt g z) z - f z| ≤ C := by
  obtain ⟨C,hC⟩ := c.exists_scalar_bound_on_worldline hh c.domain.basepoint
  refine ⟨max C 0 * (h / 2), ?_⟩
  filter_upwards [hC] with n hCn
  let z := x (c.seq n)
  let Q := metricScalarAt g z
  let P := fun t => scalarCanonicalPotential hn (t / Q) z
  let D := fun t => -(1 - t / Q) * metricScalarAt
    (localSignScaledMetric hn Q (hm.trans_le (hfloor (c.seq n))) t) z
  have hQ : 0 < Q := hm.trans_le (hfloor _)
  have hlt (s : ℝ) (hs : s ∈ Icc 0 (h / 2)) : s < Q := by
    have hl : m ≤ Q := hfloor _
    linarith [hs.2]
  have hd (s : ℝ) (hs : s ∈ Icc 0 (h / 2)) : HasDerivAt P (D s) s :=
    scaledCanonicalPotential_derivative hn hQ (hlt s hs) z
  have hb (s : ℝ) (hs : s ∈ Icc 0 (h / 2)) : ‖D s‖ ≤ max C 0 := by
    have hc := hCn s ⟨by linarith [hs.1], hs.2⟩
    rw [c.center_eq] at hc
    have hθ : 0 ≤ 1 - s / Q := sub_nonneg.mpr ((div_le_one hQ).mpr (hlt s hs).le)
    have hθ' : 1 - s / Q ≤ 1 := by linarith [div_nonneg hs.1 hQ.le]
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hθ]
    exact (mul_le_mul_of_nonneg_right hθ' (abs_nonneg _)).trans
      ((one_mul _).le.trans (hc.trans (le_max_left _ _)))
  have h₀ : P 0 = f z := by simp [P, scalarCanonicalPotential, canonicalPotential_zero]
  intro a ha
  have hosc := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := P) (f' := D) (fun s hs => (hd s hs).hasDerivWithinAt) hb
    (left_mem_Icc.mpr (half_pos hh).le) ha
  rw [h₀, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ha.1] at hosc
  exact hosc.trans (mul_le_mul_of_nonneg_left ha.2 (le_max_right _ _))

include hsmall in
/-- The value of the centered heat coordinate at any selected positive pole
in the smaller slab tends to zero; all centers are the actual row centers. -/
theorem shifted_pole_centered_value_zero
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Icc 0 (h / 2)) :
    Tendsto (fun n => let z := x (c.seq n)
      localSignCenteredPotential hn (metricScalarAt g z) (f z) (a n) z) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε / (1 + h)
  have hd : 0 < d := div_pos hε (by linarith)
  have hder := c.centered_time_derivative_uniform_on_worldline hn hm hfloor hh hsmall hf hq
    c.domain.basepoint hd
  filter_upwards [hder] with n hn'
  let z := x (c.seq n)
  let u := fun s => c.rowPotential hn n s c.domain.basepoint
  have hu (s : ℝ) : u s = localSignCenteredPotential hn (metricScalarAt g z) (f z) s z := by
    change localSignCenteredPotential hn _ _ s (c.chartMap n c.domain.basepoint) = _
    rw [c.center_eq]
  have hh₀ : u 0 = 0 := by
    rw [hu, localSign_centered_value hn (hm.trans_le (hfloor _))]
    simp [scalarCanonicalPotential, canonicalPotential_zero]
  let J := Icc (-(h / 2)) (h / 2)
  have hdiff (s : ℝ) (hs : s ∈ J) : DifferentiableAt ℝ u s :=
    (localSign_centered_time_derivative hn (hm.trans_le (hfloor (c.seq n)))
      (by linarith [hs.2, hfloor (c.seq n)]) _ _).differentiableAt
  have hosc := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u) (f' := deriv u) (fun s hs => (hdiff s hs).hasDerivAt.hasDerivWithinAt)
    (fun s hs => (hn' s hs).le) (x := 0) (y := a n)
    ⟨by linarith, by linarith⟩ ⟨by linarith [(ha n).1], (ha n).2⟩
  simp only [hh₀, sub_zero, Real.norm_eq_abs, abs_of_nonneg (ha n).1] at hosc
  rw [Real.dist_eq, sub_zero, ← hu]
  apply hosc.trans_lt
  calc d * a n < d * (1 + h) := mul_lt_mul_of_pos_left (by linarith [(ha n).2]) hd
    _ = ε := div_mul_cancel₀ _ (by linarith : (1 : ℝ) + h ≠ 0)

include hsmall in
/-- The normalization factor tends to one and the transported pole still
escapes with vanishing scalar-to-potential ratio. -/
theorem shifted_pole_parameters
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Icc 0 (h / 2)) :
    let z := fun n => x (c.seq n)
    let Q := fun n => metricScalarAt g (z n)
    let F := fun n => scalarCanonicalPotential hn (a n / Q n) (z n)
    let p := fun n => canonicalPoleDiffeomorph hn (a n / Q n) (z n)
    Tendsto (fun n => F n / f (z n)) atTop (𝓝 1) ∧
      Tendsto (fun n => f (p n)) atTop atTop ∧
      Tendsto (fun n => metricScalarAt g (p n) / f (p n)) atTop (𝓝 0) := by
  intro z Q F p
  have hfu := hf.comp c.seq_strict.tendsto_atTop
  have hqu := hq.comp c.seq_strict.tendsto_atTop
  have hU := c.shifted_pole_centered_value_zero hn hm hfloor hh hsmall hf hq a ha
  obtain ⟨C,hC⟩ := c.exists_scalar_bound_on_worldline hh c.domain.basepoint
  have hfr : Tendsto (fun n => F n / f (z n)) atTop (𝓝 1) := by
    apply centeredLimit_canonical_potential_ratio_one hn Q (fun n => f (z n)) a z hm
      (fun n => hfloor (c.seq n)) (hfu.eventually_gt_atTop 0) hfu (C := 1) (L := h / 2)
    · exact (hU.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1))
    · exact Eventually.of_forall fun n => (abs_of_nonneg (ha n).1).trans_le (ha n).2
  refine ⟨hfr, ?_⟩
  apply localSign_canonical_recenter_sequence hn Q (fun n => f (z n)) a z hm
    (half_pos hh).le (le_max_right C 0) (fun n => hfloor (c.seq n))
    (hfu.eventually_gt_atTop 0) (fun n => (abs_of_nonneg (ha n).1).trans_le (ha n).2)
    (fun n => by linarith [(ha n).2]) hfu hqu hfr
  filter_upwards [hC] with n hb
  have hx := hb (a n) ⟨by linarith [(ha n).1], (ha n).2⟩
  rw [c.center_eq] at hx
  exact (le_abs_self _).trans (hx.trans (le_max_left _ _))

end CenteredSmoothFlowChart
end RicciFlow.VolumeDichotomy
