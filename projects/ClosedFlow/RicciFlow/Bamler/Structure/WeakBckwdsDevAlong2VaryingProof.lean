/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureSliceAnchorAlong2
import RicciFlow.Bamler.Structure.LimitRowFloorPointsCloseProof
import RicciFlow.Bamler.Structure.LimitRowVaryingTimeTools
import RicciFlow.Geometry.ChartBallCaptureProof

/-! # The two varying-age children of the capture′′

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.10 and the `W₁`-monotonicity of
conjugate heat flows; Bamler, HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`,
`Cor_P_sub_Pvar`(b).

`limitRowFloorPointsCloseVarying` proves `LimitRowFloorPointsCloseVaryingStatement`
(`WeakBckwdsDevCaptureSliceAnchorAlong2.lean`) with no children, by the argument of the proved
fixed-age `limitRowFloorPointsClose'`. The ages enter only through the window of good times
`[-a - 3θ/4, -a - θ/2]`: once `|s k - a| < θ/4`, it lies above `-s k - θ` and below `-s k`, so
the `W₁` monotonicity down to `-s k - θ` and `limitRow_slab_edist_lt_of_floor` at the time
`-s k` apply exactly as before.

`limitRowSpacetimeMapsSliceCaptureVarying` proves
`LimitRowSpacetimeMapsSliceCaptureVaryingStatement` with no children (Bamler II,
`Thm_smooth_convergence` (a), (c), at varying times). Let `c'` be the chart of the carrier at
`q₀`, `z₀ = c' q₀`, `w₀ = (t₀, z₀)`, and `k₀` with `c(q₀, t₀) ∈ U_{k₀}` (`exhausts`). The chart
region of the open `U_{k₀}`, cut down to `c'⁻¹ z ∈ V'` (`V' ⊆ V` open), contains a ball
`B(w₀, 2ε)`. For large `k`: the chart field of `D` (`LimitRowSpacetimeMapsAlong'.chartField`,
from `time_vector` and `joint_metric`, in `LimitRowVaryingTimeTools.lean`) with `δ = 1/2` and its
integral curve from `w₀` (`iws_worldline_of_small_field`) give `z'` with `|z' - z₀| ≤ ε/6` and
`ψ c(c'⁻¹ z', τ k) = ψ c(q₀, t₀)`; the pulled back metrics at time `τ k` are `≥ λ |v|²` on
`B̄(z', ε/2) ⊆ B(z₀, ε)` (`LimitRowSpacetimeMapsAlong'.chartLower`); and the ball capture
`chartBallCapture'` centred at `z'` writes `x k = ψ c(c'⁻¹ y, τ k)` with `|y - z₀| < ε`, so
`c'⁻¹ y ∈ V' ⊆ V`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Floor points with a common limit are close, varying ages, with no children.**
`LimitRowFloorPointsCloseVaryingStatement` by the floor route of `limitRowFloorPointsClose'`,
with the window of good times fixed at `[-a - 3θ/4, -a - θ/2]` and the ages `s k` within
`θ/4` of `a`. -/
theorem limitRowFloorPointsCloseVarying : LimitRowFloorPointsCloseVaryingStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a ha ρ hρ κ hκ s hs s' x' x p hsev hx hx'p hxp r hr
  obtain ⟨A', hA'1, hB⟩ := limitRow_slab_edist_lt_of_floor.{u} (E := E)
  have hA'pos : 0 < A' := one_pos.trans hA'1
  set m : ℝ := min (min (ρ / 2) r) 1 with hm
  have hmpos : 0 < m := lt_min (lt_min (half_pos hρ) hr) one_pos
  set r₀ : ℝ := m / A' with hr₀
  have hr₀pos : 0 < r₀ := div_pos hmpos hA'pos
  have hAr₀ : A' * r₀ = m := by
    rw [hr₀]
    field_simp
  have hmρ : m ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hmr : m ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  have hr₀1 : r₀ ≤ 1 := by
    have : r₀ ≤ A' * r₀ := le_mul_of_one_le_left hr₀pos.le hA'1.le
    linarith
  set θ : ℝ := r₀ ^ 2 with hθ
  have hθpos : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    nlinarith
  -- the slabs start below `-a - 2`, and the ages are eventually within `θ/4` of `a`
  have hstart : ∀ᶠ i in atTop, (Z (φ (κ i))).shiftStart ≤ -a - 2 :=
    limitRow_eventually_shiftStart_le htol (hZ.1.comp hκ) (-a - 2)
  have hsnear : ∀ᶠ i in atTop, s i ∈ Ioo (a - θ / 4) (a + θ / 4) :=
    hs.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  -- unpack the two convergences
  obtain ⟨xs, hxs, hcx⟩ := hxp
  obtain ⟨xs', hxs', hcx'⟩ := hx'p
  obtain ⟨hT, hker⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx
  obtain ⟨-, hker'⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx'
  have hT' : Tendsto (fun i => ((xs i).time : ℝ)) atTop (𝓝 (p.time : ℝ)) := hT
  have hxt : (fun i => ((xs i).time : ℝ)) = fun i => -s i := funext fun i => (hxs i).1
  rw [hxt] at hT'
  have hpt : (p.time : ℝ) = -a := tendsto_nhds_unique hT' hs.neg
  -- the window of good times
  set a₁ : ℝ := -a - 3 * θ / 4 with ha₁
  set b₁ : ℝ := -a - θ / 2 with hb₁
  have hab₁ : a₁ < b₁ := by rw [ha₁, hb₁]; linarith
  have hwin : ∀ τ ∈ Icc a₁ b₁, τ ∈ R.times ∧ τ < (p.time : ℝ) := fun τ hτ => by
    rw [hpt, hZ.2.1, mem_Iic]
    constructor <;> linarith [hτ.2]
  have hwin0 : ∀ τ ∈ Icc a₁ b₁, τ ∈ Iic (0 : ℝ) := fun τ hτ => by
    rw [mem_Iic]
    linarith [hτ.2]
  have hconv := hker a₁ b₁ fun τ hτ => ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩
  have hconv' := hker' a₁ b₁ fun τ hτ => ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal ((b₁ - a₁) / 2) :=
    ENNReal.ofReal_pos.2 (by linarith)
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (r₀ / 3) := ENNReal.ofReal_pos.2 (by positivity)
  have hev := hconv.eventually_exceptional hδ hε
  have hev' := hconv'.eventually_exceptional hδ hε
  filter_upwards [hev, hev', hstart, hsnear, hsev] with i ⟨E₁, hE₁, hg₁⟩ ⟨E₂, hE₂, hg₂⟩ hsi
    hsni hs'i
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := MetricFlow.exists_mem_Icc_not_mem_of_volume_lt hab₁ hE₁ hE₂
  obtain ⟨hn₁, h0₁, hc₁, hw₁⟩ := hg₁ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₁
  obtain ⟨hn₂, h0₂, hc₂, hw₂⟩ := hg₂ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₂
  have key := MetricFlow.wassersteinOnePrimal_le_of_map_le
    (e := C.embedding (some (κ i)) ⟨τ, hc₁.1⟩) (e' := C.embedding none ⟨τ, hc₁.2⟩) _ _ _
    (C.isometry_embedding _ _) (C.isometry_embedding _ _) hw₂ hw₁
  -- (C2) monotonicity down to `-s i - θ`, then from the support flow to the slab flow
  have hT₁ : ((xs i).time : ℝ) = -s i := (hxs i).1
  have hT₂ : ((xs' i).time : ℝ) = -s i := (hxs' i).1.trans hs'i
  have hs₀mem : -s i - θ ∈ Icc (Z (φ (κ i))).shiftStart 0 :=
    ⟨by linarith [hsni.2], by linarith [hsni.1, hτ.1, hτ.2]⟩
  let s₀ : Icc (Z (φ (κ i))).shiftStart 0 := ⟨-s i - θ, hs₀mem⟩
  let τI : Icc (Z (φ (κ i))).shiftStart 0 := ⟨τ, hn₁.1⟩
  have hs₀τ : s₀ ≤ τI := show -s i - θ ≤ τ by linarith [hτ.1, hsni.1]
  have hτT₁ : τI ≤ (xs i).time := show τ ≤ ((xs i).time : ℝ) by
    rw [hT₁]
    linarith [hτ.2, hsni.2]
  have hτT₂ : τI ≤ (xs' i).time := show τ ≤ ((xs' i).time : ℝ) by
    rw [hT₂]
    linarith [hτ.2, hsni.2]
  have hmono := MetricFlow.wassersteinOnePrimal_kernelProbability_mono
    (Z (φ (κ i))).slabPair.flow (xs' i).point (xs i).point s₀ τI hs₀τ hτT₂ hτT₁
  have hval := MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_kernel_val_le
    (Z (φ (κ i))).slabConjugate (hs₀τ.trans hτT₂) (hs₀τ.trans hτT₁)
    (xs' i).point (xs i).point
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (r₀ / 3) < ENNReal.ofReal r₀ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀pos).2 (by linarith)
  have hW : wassersteinOnePrimal
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs i).time
        (hs₀τ.trans hτT₁) (xs i).point.val)
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs' i).time
        (hs₀τ.trans hτT₂) (xs' i).point.val) < ENNReal.ofReal r₀ := by
    rw [wassersteinOnePrimal_comm]
    exact ((hval.trans hmono).trans key).trans_lt h2
  -- (C3) the floor at `x i`
  have hfl : ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (κ i))).S (xs i).point.val
      ((Z (φ (κ i))).T + ((xs i).time : ℝ)) := by
    rw [hT₁, (hxs i).2, ← sub_eq_add_neg]
    exact (hx i).1
  have hAr : A' * r₀ ≤ ρ / 2 := by
    rw [hAr₀]
    exact hmρ
  have hd := hB (Z (φ (κ i))) ρ r₀ hρ hr₀pos hAr (xs i).time (xs' i).time s₀
    (hT₂.trans hT₁.symm) (show -s i - θ = ((xs i).time : ℝ) - r₀ ^ 2 by rw [hT₁])
    (hs₀τ.trans hτT₁) (hs₀τ.trans hτT₂) (xs i).point.val (xs' i).point.val hfl hW
  rw [← (hxs i).2, ← (hxs' i).2, sub_eq_add_neg, ← hT₁]
  refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [hAr₀]
  exact hmr

open Metric DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence

/-- **Glued maps capture nearby row points at varying times, with no children**
(`LimitRowSpacetimeMapsSliceCaptureVaryingStatement`; see the module docstring). -/
theorem limitRowSpacetimeMapsSliceCaptureVarying :
    LimitRowSpacetimeMapsSliceCaptureVaryingStatement.{u} E := by
  intro _ Y Z φ R C M w hI hIn hcompat κ D c q₀ t₀ ht₀ hP κ' hκ' τ hτ x hx V hV
  classical
  set P₀ := c.toSpaceTime (q₀, ⟨t₀, interior_subset ht₀⟩) with hP₀
  obtain ⟨k0, hk0⟩ := (D.exhausts {P₀} isCompact_singleton
    (singleton_subset_iff.mpr hP)).exists
  have hk0' : P₀ ∈ D.domain k0 := hk0 rfl
  have hn : c.dim = Module.finrank ℝ E := D.dim_eq c _ hP
  obtain ⟨V', hV'V, hV'o, hq₀V'⟩ := mem_nhds_iff.mp hV
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  have hsrc : q₀ ∈ c'.source := mem_chart_source _ q₀
  set z₀ : EuclideanSpace ℝ (Fin c.dim) := c' q₀ with hz₀
  set w₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) := (t₀, z₀) with hw₀
  set O : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := lrstChartRegion₀ c c' (D.domain k0) ∩
    Prod.snd ⁻¹' (c'.target ∩ c'.symm ⁻¹' V') with hO
  have hOo : IsOpen O :=
    (isOpen_lrstChartRegion₀ c c' (D.domain_open k0)).inter
      ((c'.isOpen_inter_preimage_symm hV'o).preimage continuous_snd)
  have hw₀O : w₀ ∈ O := by
    refine ⟨⟨ht₀, c'.map_source hsrc, fun h => ?_⟩, c'.map_source hsrc, ?_⟩
    · rw [c'.left_inv hsrc]
      exact hk0'
    · rw [mem_preimage, c'.left_inv hsrc]
      exact hq₀V'
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.mp hOo w₀ hw₀O
  set ε₀ : ℝ := r₁ / 2 with hε₀def
  have hε₀ : 0 < ε₀ := half_pos hr₁
  have h2ε : 2 * ε₀ = r₁ := by rw [hε₀def]; ring
  have hball : Metric.ball w₀ (2 * ε₀) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M w hI hIn hcompat) := by
    intro q hq
    rw [h2ε] at hq
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hr₁O hq
    exact ⟨h1, h2, fun h => D.domain_subset k0 (h3 h)⟩
  obtain ⟨lam, hlam, k₁, hlower⟩ := D.chartLower c hc' w₀ hε₀ hball
  have hrad : 0 < Real.sqrt lam * (ε₀ / 2) :=
    mul_pos (Real.sqrt_pos.mpr hlam) (half_pos hε₀)
  have hτev : ∀ᶠ k in atTop, τ k ∈ Metric.closedBall t₀ (ε₀ / 4) :=
    hτ.eventually (Metric.closedBall_mem_nhds t₀ (by positivity))
  filter_upwards [hκ'.tendsto_atTop.eventually
      (D.chartField c hc' w₀ hε₀ hball (δ := 1 / 2) (by norm_num)),
    eventually_ge_atTop (max k0 k₁), hτev, hx _ hrad] with k hkF hk hτk hxk
  obtain ⟨Xf, Kf, hXL, hX⟩ := hkF
  have hj : max k0 k₁ ≤ κ' k := hk.trans (hκ'.id_le k)
  have hj0 : k0 ≤ κ' k := (le_max_left _ _).trans hj
  have hj1 : k₁ ≤ κ' k := (le_max_right _ _).trans hj
  have hτk' : |τ k - t₀| ≤ ε₀ / 4 := by
    rw [← Real.dist_eq]
    exact Metric.mem_closedBall.1 hτk
  -- the worldline from `w₀` to the time `τ k`
  obtain ⟨z', -, hz'd, hΨz'⟩ := iws_worldline_of_small_field hε₀ (by norm_num) le_rfl hXL hX
    (Metric.mem_ball_self (half_pos hε₀)) hτk'
  have e : w₀.1 + (τ k - t₀) = τ k := by rw [hw₀]; ring
  rw [e] at hΨz'
  have hz'd' : dist z' z₀ ≤ ε₀ / 6 := by
    have : dist z' w₀.2 ≤ 1 / 2 * (ε₀ / 3) := hz'd
    rw [hw₀] at this
    linarith
  -- points `(τ k, y)` with `y ∈ B(z₀, ε₀)` lie in `O`
  have hinO : ∀ y ∈ Metric.ball z₀ ε₀, ((τ k, y) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ O := by
    intro y hy
    apply hr₁O
    rw [Metric.mem_ball, Prod.dist_eq, hw₀, Real.dist_eq]
    refine max_lt (by linarith) ?_
    have := Metric.mem_ball.1 hy
    linarith
  have hτc : τ k ∈ c.times := interior_subset (hinO z₀ (Metric.mem_ball_self hε₀)).1.1
  have hcen : lrstSliceRead (D.map (κ' k)) c c' (τ k) hτc z' = D.map (κ' k) P₀ := by
    have h1 := hΨz'
    rw [iws_read _ _ c c' hτc, hw₀, iws_read _ _ c c' (interior_subset ht₀),
      c'.left_inv hsrc] at h1
    exact h1
  have hsub : Metric.closedBall z' (ε₀ / 2) ⊆ Metric.ball z₀ ε₀ := by
    intro y hy
    rw [Metric.mem_ball]
    have := Metric.mem_closedBall.1 hy
    linarith [dist_triangle y z' z₀]
  have hsm : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (lrstSliceRead (D.map (κ' k)) c c' (τ k) hτc)
      (Metric.ball z₀ ε₀) :=
    (D.slice_smooth c (κ' k) (τ k) hτc).comp
      (contMDiffOn_chart_symm.mono fun y hy => (hinO y hy).2.1)
      fun y hy => D.domain_mono hj0 ((hinO y hy).1.2.2 hτc)
  have hlow : ∀ y ∈ Metric.closedBall z' (ε₀ / 2), ∀ v,
      lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients
        ((Z (φ (κ (κ' k)))).S.base.metric ((Z (φ (κ (κ' k)))).T + τ k))
        (lrstSliceRead (D.map (κ' k)) c c' (τ k) hτc) y v v := by
    intro y hy v
    refine hlower (κ' k) hj1 (τ k, y) ?_ hτc v
    rw [Metric.mem_closedBall, Prod.dist_eq, hw₀, Real.dist_eq]
    have := Metric.mem_closedBall.1 hy
    refine max_le (by linarith) ?_
    linarith [dist_triangle y z' z₀]
  obtain ⟨y, hy, hyx⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E c.dim
    (Z (φ (κ (κ' k)))).M ((Z (φ (κ (κ' k)))).S.base.metric ((Z (φ (κ (κ' k)))).T + τ k))
    (lrstSliceRead (D.map (κ' k)) c c' (τ k) hτc) (Metric.ball z₀ ε₀) z' (ε₀ / 2) lam hn
    Metric.isOpen_ball hsm hlam hsub hlow (x k) (by rw [hcen]; exact hxk)
  exact ⟨c'.symm y, hV'V (hinO y (hsub hy)).2.2, hτc, hyx.symm⟩

end RicciFlow.Bamler.Structure
