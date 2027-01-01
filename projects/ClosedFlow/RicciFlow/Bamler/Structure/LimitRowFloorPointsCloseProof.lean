/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Bamler.Structure.RowSliceGoodPointsFloorRoute
import RicciFlow.Bamler.MetricFlow.RicciFlowOnKernelCloseEdist

/-! # Floor points with a common limit are close, along limit rows

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.10 (kernel form of the convergence
of points) and the `W₁`-monotonicity of conjugate heat flows; Bamler, HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b).

`limitRowFloorPointsClose'` proves the frozen `LimitRowFloorPointsCloseStatement'`
(`CodimTwoWindowCapturePrime.lean`) with no children. It is the limit-row port of
`rowSliceGoodPointsCloseStatementGen'_floorRoute` (`RowSliceGoodPointsFloorRoute.lean`):

* (C1) both backward kernels converge within `C` to the kernel of `p`, so at a common good time
  `τ ∈ [-a - 3θ/4, -a - θ/2]` the two row kernels are `2r₀/3`-close;
* (C2) `W₁` monotonicity down to the slab time `-a - θ`, which lies in the slab once
  `shiftStart = -tolerance⁻¹ ≤ -a - 1` (tolerance `→ 0`);
* (C3) `limitRow_slab_edist_lt_of_floor`: the generic
  `Bamler.SmoothFlow.metricFlowOfRicciFlowOn_edist_lt_of_ricci_le`
  (`RicciFlowOnKernelCloseEdist.lean`) on the translated slab, with the Ricci bound from the
  floor `r_Rm ≥ ρ` at the original time `T - a` (`floorRoute_sqrt_ricci_le`).

The times `s k` of `x'` equal `-a` from some index on, which is all that is used of them.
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

/-- The translated row metric is the row metric at the untranslated time. -/
theorem limitRow_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- **(C3) on a limit-row slab: the curvature floor and `Cor_P_sub_Pvar`(b).** There is
`A' > 1`, depending only on `n`, such that for every limit row, every `ρ, r > 0` with
`A' r ≤ ρ/2`, and points `x, x'` at slab times `T₂ = T₁` with `r_Rm(x, T + T₁) ≥ ρ`: if the
`W₁`-distance of their backward slab kernels at `T₁ - r²` is `< r`, then
`d_{T + T₁}(x', x) < A' r`. -/
theorem limitRow_slab_edist_lt_of_floor [NeZero (Module.finrank ℝ E)] :
    ∃ A' : ℝ, 1 < A' ∧ ∀ {Y : ℝ} (Z : LimitRow.{u} E Y) (ρ r : ℝ), 0 < ρ → 0 < r →
      A' * r ≤ ρ / 2 →
      ∀ (T₁ T₂ s : Icc Z.shiftStart 0), (T₂ : ℝ) = T₁ → (s : ℝ) = T₁ - r ^ 2 →
      ∀ (hs₁ : s ≤ T₁) (hs₂ : s ≤ T₂) (x x' : Z.M),
      ENNReal.ofReal ρ ≤ curvatureRadius Z.S x (Z.T + T₁) →
      wassersteinOnePrimal (Z.slabFlow.kernelProbability s T₁ hs₁ x)
        (Z.slabFlow.kernelProbability s T₂ hs₂ x') < ENNReal.ofReal r →
      riemannianEDistOf (Z.S.base.metric (Z.T + T₁)) x' x < ENNReal.ofReal (A' * r) := by
  obtain ⟨A', hA'1, hB⟩ := metricFlowOfRicciFlowOn_edist_lt_of_ricci_le.{u} (E := E)
  refine ⟨A', hA'1, ?_⟩
  intro Y Z ρ r hρ hr hAr T₁ T₂ s hT hs hs₁ hs₂ x x' hfloor hW
  have hrA : r ≤ A' * r := le_mul_of_one_le_left hr.le hA'1.le
  have hrρ : r ≤ ρ / 2 := hrA.trans hAr
  have hrad : IsCurvatureRadius Z.S x (Z.T + T₁) (ρ / 2) :=
    isCurvatureRadius_of_lt Z.S (half_pos hρ)
      (((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ)).trans_le hfloor)
  have hd := hB Z.shift_isRicciFlowOn Z.shift_isEvolvingHeatKernelOn Z.shiftStart_lt r hr
    T₁ T₂ s hT hs hs₁ hs₂ x x' ?_ hW
  · rw [limitRow_shiftMetric_eq] at hd
    exact hd
  intro τ hτ hτ1 hτ2 z hz
  rw [limitRow_shiftMetric_eq] at hz ⊢
  have hτD : Z.T + τ ∈ Z.D.carrier := by
    have h := Z.shift_slab_subset hτ
    rw [Set.mem_preimage, div_one] at h
    exact h
  have hr2 : r ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ hr.le hrρ 2
  have hst : |(Z.T + τ) - (Z.T + T₁)| ≤ (ρ / 2) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hy : riemannianEDistOf (Z.S.base.metric (Z.T + T₁)) x z < ENNReal.ofReal (ρ / 2) :=
    hz.trans_le (ENNReal.ofReal_le_ofReal hAr)
  calc
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 :=
      floorRoute_sqrt_ricci_le Z.S hrad hτD hst hy
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith

/-- Along a strictly increasing reindexing of limit rows with tolerances tending to zero, the
translated slabs eventually start at or below any given time. -/
theorem limitRow_eventually_shiftStart_le {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) (b : ℝ) : ∀ᶠ i in atTop, (Z (ψ i)).shiftStart ≤ b := by
  have hc : 0 < |b| + 1 := by positivity
  have hev : ∀ᶠ j in atTop, (Z j).tolerance ≤ (|b| + 1)⁻¹ :=
    htol.eventually (ge_mem_nhds (inv_pos.2 hc))
  filter_upwards [hψ.tendsto_atTop.eventually hev] with i hi
  have htp := (Z (ψ i)).tolerance_mem.1
  have h1 : |b| + 1 ≤ (Z (ψ i)).tolerance⁻¹ := by
    rw [le_inv_comm₀ hc htp]
    exact hi
  have h2 : -|b| ≤ b := neg_abs_le b
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one]
  linarith

/-- **Floor points with a common limit are close, along limit rows, with no children.**
`LimitRowFloorPointsCloseStatement'` by the floor route: (C1) a common good time
`τ ∈ [-a - 3θ/4, -a - θ/2]` where both row kernels are `W₁`-close to the kernel of `p`;
(C2) `W₁` monotonicity down to `-a - θ` and from the support flow to the slab flow;
(C3) `limitRow_slab_edist_lt_of_floor`. Only the curvature floor at `x` is used. -/
theorem limitRowFloorPointsClose' : LimitRowFloorPointsCloseStatement'.{u} E := by
  intro _ Y Z htol φ R C hZ a ha ρ hρ κ hκ σ hσ s x' x p hsev hx hx'p hxp r hr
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
  -- the slabs start below `-a - 1`, and the times of `x'` are eventually `-a`
  have hstart : ∀ᶠ i in atTop, (Z (φ (κ (σ i)))).shiftStart ≤ -a - 1 :=
    limitRow_eventually_shiftStart_le htol (hZ.1.comp (hκ.comp hσ)) (-a - 1)
  have hsσ : ∀ᶠ i in atTop, s (σ i) = -a := hσ.tendsto_atTop.eventually hsev
  -- unpack the two convergences
  obtain ⟨xs, hxs, hcx⟩ := hxp
  obtain ⟨xs', hxs', hcx'⟩ := hx'p
  obtain ⟨hT, hker⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx
  obtain ⟨-, hker'⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx'
  have hT' : Tendsto (fun i => ((xs i).time : ℝ)) atTop (𝓝 (p.time : ℝ)) := hT
  have hxt : (fun i => ((xs i).time : ℝ)) = fun _ => -a := funext fun i => (hxs i).1
  rw [hxt] at hT'
  have hpt : (p.time : ℝ) = -a := tendsto_nhds_unique hT' tendsto_const_nhds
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
  have hev' := hσ.tendsto_atTop.eventually (hconv'.eventually_exceptional hδ hε)
  filter_upwards [hev, hev', hstart, hsσ] with i ⟨E₁, hE₁, hg₁⟩ ⟨E₂, hE₂, hg₂⟩ hsi hsσi
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := MetricFlow.exists_mem_Icc_not_mem_of_volume_lt hab₁ hE₁ hE₂
  obtain ⟨hn₁, h0₁, hc₁, hw₁⟩ := hg₁ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₁
  obtain ⟨hn₂, h0₂, hc₂, hw₂⟩ := hg₂ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₂
  have key := MetricFlow.wassersteinOnePrimal_le_of_map_le
    (e := C.embedding (some (κ (σ i))) ⟨τ, hc₁.1⟩) (e' := C.embedding none ⟨τ, hc₁.2⟩) _ _ _
    (C.isometry_embedding _ _) (C.isometry_embedding _ _) hw₂ hw₁
  -- (C2) monotonicity down to `-a - θ`, then from the support flow to the slab flow
  have hT₁ : ((xs i).time : ℝ) = -a := (hxs i).1
  have hT₂ : ((xs' (σ i)).time : ℝ) = -a := (hxs' (σ i)).1.trans hsσi
  have hs₀mem : -a - θ ∈ Icc (Z (φ (κ (σ i)))).shiftStart 0 :=
    ⟨by linarith, by linarith⟩
  let s₀ : Icc (Z (φ (κ (σ i)))).shiftStart 0 := ⟨-a - θ, hs₀mem⟩
  let τI : Icc (Z (φ (κ (σ i)))).shiftStart 0 := ⟨τ, hn₁.1⟩
  have hs₀τ : s₀ ≤ τI := show -a - θ ≤ τ by linarith [hτ.1]
  have hτT₁ : τI ≤ (xs i).time := show τ ≤ ((xs i).time : ℝ) by
    rw [hT₁]
    linarith [hτ.2]
  have hτT₂ : τI ≤ (xs' (σ i)).time := show τ ≤ ((xs' (σ i)).time : ℝ) by
    rw [hT₂]
    linarith [hτ.2]
  have hmono := MetricFlow.wassersteinOnePrimal_kernelProbability_mono
    (Z (φ (κ (σ i)))).slabPair.flow (xs' (σ i)).point (xs i).point s₀ τI hs₀τ hτT₂ hτT₁
  have hval := MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_kernel_val_le
    (Z (φ (κ (σ i)))).slabConjugate (hs₀τ.trans hτT₂) (hs₀τ.trans hτT₁)
    (xs' (σ i)).point (xs i).point
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (r₀ / 3) < ENNReal.ofReal r₀ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀pos).2 (by linarith)
  have hW : wassersteinOnePrimal
      ((Z (φ (κ (σ i)))).slabFlow.kernelProbability s₀ (xs i).time
        (hs₀τ.trans hτT₁) (xs i).point.val)
      ((Z (φ (κ (σ i)))).slabFlow.kernelProbability s₀ (xs' (σ i)).time
        (hs₀τ.trans hτT₂) (xs' (σ i)).point.val) < ENNReal.ofReal r₀ := by
    rw [wassersteinOnePrimal_comm]
    exact ((hval.trans hmono).trans key).trans_lt h2
  -- (C3) the floor at `x i`
  have hfl : ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (κ (σ i)))).S (xs i).point.val
      ((Z (φ (κ (σ i)))).T + ((xs i).time : ℝ)) := by
    rw [hT₁, (hxs i).2, ← sub_eq_add_neg]
    exact (hx i).1
  have hAr : A' * r₀ ≤ ρ / 2 := by
    rw [hAr₀]
    exact hmρ
  have hd := hB (Z (φ (κ (σ i)))) ρ r₀ hρ hr₀pos hAr (xs i).time (xs' (σ i)).time s₀
    (hT₂.trans hT₁.symm) (show -a - θ = ((xs i).time : ℝ) - r₀ ^ 2 by rw [hT₁])
    (hs₀τ.trans hτT₁) (hs₀τ.trans hτT₂) (xs i).point.val (xs' (σ i)).point.val hfl hW
  rw [← (hxs i).2, ← (hxs' (σ i)).2, sub_eq_add_neg, ← hT₁]
  refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [hAr₀]
  exact hmr

end RicciFlow.Bamler.Structure
