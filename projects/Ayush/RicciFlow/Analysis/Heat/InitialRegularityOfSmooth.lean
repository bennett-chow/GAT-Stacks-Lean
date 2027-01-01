/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.InitialRegularity

/-!
# The named analytic statement follows from smoothness up to the initial time

`RicciFlow.Analysis.Heat.HeatInitialRegularity` (the per-flow form of the named analytic
statement `LocalInitialRegularity`) asks for two consequences, (C1) and (C2), of regularity up to
the initial time. This file shows that they follow from the classical conclusion of local
parabolic regularity, "`W` is `C²` up to `t₀`": in the chart at `z`, `W` is, at times `≥ t₀`,
the restriction of a `C²` function on a full neighbourhood of `(t₀, e z)`.

## Main results

- `exists_initialRegularity_bounds_of_contDiffOn`: for a `C²` function `w` near `(t₀, y₀)` in
  `ℝ × E` (`E` finite-dimensional), the spatial differential is jointly continuous and the time
  derivative is Lipschitz in space, uniformly in time.
- `IsC2UpToInitialAt`: `W` is `C²` up to `t₀` near `z` (one-sided restriction of a `C²`
  function in the chart at `z`).
- `heatInitialRegularity_of_forall_isC2UpToInitialAt`: if every `W` satisfying the hypotheses of
  `HeatInitialRegularity g t₀ b` is `C²` up to `t₀` near every point, then
  `HeatInitialRegularity g t₀ b` holds. So `LocalInitialRegularity` is implied by the textbook
  statement of local parabolic regularity up to the initial time, together with a
  Seeley/Whitney-type extension across `t = t₀` (see `IsC2UpToInitialAt`).
-/

open Set Filter Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(C1) and (C2) for a `C²` function in coordinates.** If `w` is `C²` on an open set
`U ∋ (t₀, y₀)` of `ℝ × E`, then on `(t₀ - ε, t₀ + ε) × B(y₀, ε)` the spatial differential
`D(s, y)` of `w(s, ·)` exists and is jointly continuous, and `y ↦ ∂_s w(s, y)` is `L`-Lipschitz
for every `s`. -/
theorem exists_initialRegularity_bounds_of_contDiffOn {w : ℝ × E → ℝ} {U : Set (ℝ × E)}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) {t₀ : ℝ} {y₀ : E} (h0 : (t₀, y₀) ∈ U) :
    ∃ ε > 0, ∃ L : ℝ, ∃ D : ℝ → E → StrongDual ℝ E,
      ContinuousOn (fun q : ℝ × E => D q.1 q.2) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ ball y₀ ε) ∧
      (∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ y ∈ ball y₀ ε,
        HasFDerivAt (fun y' => w (s, y')) (D s y) y) ∧
      ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ y ∈ ball y₀ ε, ∀ y' ∈ ball y₀ ε,
        |deriv (fun r => w (r, y)) s - deriv (fun r => w (r, y')) s| ≤ L * ‖y - y'‖ := by
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hU (t₀, y₀) h0
  set ε := ε₁ / 2 with hεdef
  have hε : 0 < ε := half_pos hε₁
  set K := closedBall (t₀, y₀) ε with hK
  have hKU : K ⊆ U := fun q hq => hball (lt_of_le_of_lt (mem_closedBall.1 hq) (half_lt_self hε₁))
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hbox : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ y ∈ ball y₀ ε, (s, y) ∈ K := by
    intro s hs y hy
    rw [hK, mem_closedBall, Prod.dist_eq, Real.dist_eq]
    refine max_le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) ?_
    exact (mem_ball.1 hy).le
  have hdiff : ∀ q ∈ U, DifferentiableAt ℝ w q := fun q hq =>
    (hw.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hq)
  -- the time derivative `G q = Dw(q)(1, 0)` is `C¹`
  set G : ℝ × E → ℝ := fun q => fderiv ℝ w q (1, 0) with hG
  have hG1 : ContDiffOn ℝ 1 G U :=
    (hw.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hGd : ∀ q ∈ U, DifferentiableAt ℝ G q := fun q hq =>
    (hG1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hq)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    ((hG1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  have hderivt : ∀ s y, (s, y) ∈ U → deriv (fun r => w (r, y)) s = G (s, y) := by
    intro s y hq
    have h := (hdiff (s, y) hq).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    exact h.deriv
  refine ⟨ε, hε, C, fun s y => (fderiv ℝ w (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E),
    ?_, ?_, ?_⟩
  · refine ContinuousOn.clm_comp ?_ continuousOn_const
    exact ((hw.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono
      (fun q hq => hKU (hbox q.1 hq.1 q.2 hq.2)))
  · intro s hs y hy
    exact (hdiff (s, y) (hKU (hbox s hs y hy))).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
  · intro s hs y hy y' hy'
    rw [hderivt s y (hKU (hbox s hs y hy)), hderivt s y' (hKU (hbox s hs y' hy'))]
    have hlip := (convex_ball y₀ ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y'' => G (s, y''))
      (f' := fun y'' => (fderiv ℝ G (s, y'')).comp (ContinuousLinearMap.inr ℝ ℝ E)) (C := C)
      (fun y'' hy'' => ((hGd (s, y'') (hKU (hbox s hs y'' hy''))).hasFDerivAt.comp y''
        (hasFDerivAt_prodMk_right s y'')).hasFDerivWithinAt)
      (fun y'' hy'' => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)).trans
          (hC _ (hbox s hs y'' hy''))))
      hy' hy
    rw [Real.norm_eq_abs] at hlip
    exact hlip

end Coordinates

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **`W` is `C²` up to the initial time `t₀` near `z`**: in the extended chart `e` at `z`, for
times `s ∈ [t₀, t₀ + η)` and `y ∈ B(e z, η)`, `W(s, e⁻¹ y) = w(s, y)` for a function `w` that is
`C²` on an open neighbourhood of `(t₀, e z)` in `ℝ × ℝⁿ`. This is the classical conclusion of
local parabolic regularity up to the initial time (with `C²` in place of `C^∞`), up to one
step: `w` is `C²` on both sides of `t₀`, while the textbook conclusion gives smoothness of `W`
only for times `≥ t₀`. Passing from the one-sided statement to this one also uses a
Seeley/Whitney-type extension lemma across `t = t₀`, which is elementary and standard. -/
def IsC2UpToInitialAt (W : ℝ → M → ℝ) (t₀ : ℝ) (z : M) : Prop :=
  ∃ (U : Set (ℝ × EuclideanSpace ℝ (Fin n))) (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ),
    IsOpen U ∧ (t₀, extChartAt (𝓡 n) z z) ∈ U ∧ ContDiffOn ℝ 2 w U ∧ 0 < η ∧
      ∀ s ∈ Ico t₀ (t₀ + η), ∀ y ∈ ball (extChartAt (𝓡 n) z z) η,
        W s ((extChartAt (𝓡 n) z).symm y) = w (s, y)

omit [IsManifold (𝓡 n) ∞ M] in
/-- **The conclusion of `HeatInitialRegularity` at one point follows from `C²` regularity up to
the initial time there.** -/
theorem exists_initialRegularity_bounds_of_isC2UpToInitialAt {W : ℝ → M → ℝ} {t₀ : ℝ} {z : M}
    (hW : IsC2UpToInitialAt (n := n) W t₀ z) :
    ∃ δ > 0, ∃ ε > 0, ∃ L : ℝ,
      ∃ D : ℝ → EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      ball (extChartAt (𝓡 n) z z) ε ⊆ (extChartAt (𝓡 n) z).target ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => D q.1 q.2)
        (Ico t₀ (t₀ + δ) ×ˢ ball (extChartAt (𝓡 n) z z) ε) ∧
      (∀ s ∈ Ico t₀ (t₀ + δ), ∀ y ∈ ball (extChartAt (𝓡 n) z z) ε,
        HasFDerivAt (fun y' => W s ((extChartAt (𝓡 n) z).symm y')) (D s y) y) ∧
      ∀ s ∈ Ioo t₀ (t₀ + δ), ∀ y ∈ ball (extChartAt (𝓡 n) z z) ε,
        ∀ y' ∈ ball (extChartAt (𝓡 n) z z) ε,
          |deriv (fun r => W r ((extChartAt (𝓡 n) z).symm y)) s -
            deriv (fun r => W r ((extChartAt (𝓡 n) z).symm y')) s| ≤ L * ‖y - y'‖ := by
  obtain ⟨U, w, η, hU, h0, hw, hη, hWw⟩ := hW
  set y₀ := extChartAt (𝓡 n) z z with hy₀
  obtain ⟨ε₁, hε₁, L, D, hDc, hDd, hLip⟩ := exists_initialRegularity_bounds_of_contDiffOn hU hw h0
  obtain ⟨ε₂, hε₂, hε₂t⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 n) z) y₀
    (mem_extChartAt_target z)
  set ε := min (min ε₁ ε₂) η with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hη
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : ε ≤ η := min_le_right _ _
  have hs : ∀ s ∈ Ico t₀ (t₀ + ε), s ∈ Ioo (t₀ - ε₁) (t₀ + ε₁) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hb1 : ball y₀ ε ⊆ ball y₀ ε₁ := ball_subset_ball hε1
  have hbη : ball y₀ ε ⊆ ball y₀ η := ball_subset_ball hεη
  refine ⟨ε, hε, ε, hε, L, D, (ball_subset_ball hε2).trans hε₂t, ?_, ?_, ?_⟩
  · exact hDc.mono (prod_mono (fun s hs' => hs s hs') hb1)
  · intro s hs' y hy
    refine (hDd s (hs s hs') y (hb1 hy)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    exact hWw s ⟨hs'.1, hs'.2.trans_le (by linarith)⟩ y' (hbη hy')
  · intro s hs' y hy y' hy'
    have hev : ∀ y'' ∈ ball y₀ ε, (fun r => W r ((extChartAt (𝓡 n) z).symm y'')) =ᶠ[𝓝 s]
        fun r => w (r, y'') := by
      intro y'' hy''
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      exact hWw r ⟨hr.1.le, hr.2.trans_le (by linarith)⟩ y'' (hbη hy'')
    rw [(hev y hy).deriv_eq, (hev y' hy').deriv_eq]
    exact hLip s (hs s ⟨hs'.1.le, hs'.2⟩) y (hb1 hy) y' (hb1 hy')

/-- **`HeatInitialRegularity` from the classical statement.** If every `W` satisfying the
hypotheses of `HeatInitialRegularity g t₀ b` is `C²` up to `t₀` near every point (the textbook
conclusion of local parabolic regularity up to the initial time), then
`HeatInitialRegularity g t₀ b` holds. -/
theorem heatInitialRegularity_of_forall_isC2UpToInitialAt
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {t₀ b : ℝ}
    (h : ∀ W : ℝ → M → ℝ,
      (∀ c d (hcd : c ≤ d), t₀ < c → d < b →
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) W) →
      ContinuousOn (fun q : ℝ × M => W q.1 q.2) (Ico t₀ b ×ˢ univ) →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (W t₀) → ∀ z : M, IsC2UpToInitialAt (n := n) W t₀ z) :
    HeatInitialRegularity g t₀ b :=
  fun W hheat hcont hsmooth z =>
    exists_initialRegularity_bounds_of_isC2UpToInitialAt (h W hheat hcont hsmooth z)

end Manifold

end RicciFlow.Analysis.Heat

end
