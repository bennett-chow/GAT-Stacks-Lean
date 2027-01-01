/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitDefectBoundsSplit
import RicciFlow.Bamler.Structure.Thm1569KernelWeakSmallLeaves
import RicciFlow.Bamler.Structure.Thm1569LimitCutoffProof
import RicciFlow.Bamler.Structure.Thm1569SlabChartCurvatureBoundProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # Theorem 15.69, (L-bd): the potential gradient bound (bd-f) (J782)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, (15.70) (l.5585–5586) and
(15.72) (l.5612). Research note
the project notes, §2 (L-bd), fourth
item.

## Result

`thm1569PotentialGradientBound : Thm1569PotentialGradientBoundStatement E` (child (bd-f) of
J772's split `thm1569LimitDefectBounds_of_children`), proved. In a regular chart at a time
`s ≤ s₁ < 0`, with `τ = -s ≥ τ₁ = -s₁`:

* the trace of the first line of (15.70) (`thm1569PotentialTrace`) gives `R + Δf = n / (2τ)`;
* inserted in the second line (`Thm1569ScalarEq`) it gives `τ (|∇f|² + R) = f - W`;
* so `|∇f|² ≤ max(f, 0) / τ₁ + |W| / τ₁ + |R|` and `|R| ≤ n² |Rm| ≤ n² r̃⁻⁴`
  (`scalar_abs_le_rm`, `Thm1569RadiusCurvatureBound`);
* hence `|∇f| ≤ Cf (1 + √f + r̃⁻¹)` with `Cf = τ₁^{-1/2} + (|W| / τ₁)^{1/2} + n`.

If the slice potential is not smooth, `funDerivNorm` is `0` and the bound is trivial.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The elementary inequality behind (bd-f): if `τ₁ ≤ τ`, `τ G = f - W - τ R`,
`|R| ≤ (d ρ)²` with `d, ρ ≥ 0`, then
`√G ≤ (τ₁^{-1/2} + (|W| / τ₁)^{1/2} + d) (1 + √f + ρ)`. -/
theorem thm1569_sqrt_grad_le_of_trace {τ₁ τ G f W Rs d ρ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ)
    (hG : τ * G = f - W - τ * Rs) (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hR : |Rs| ≤ (d * ρ) ^ 2) :
    Real.sqrt G ≤ (Real.sqrt τ₁⁻¹ + Real.sqrt (|W| / τ₁) + d) * (1 + Real.sqrt f + ρ) := by
  have hτpos : 0 < τ := hτ₁.trans_le hτ
  set a := Real.sqrt τ₁⁻¹
  set b := Real.sqrt (|W| / τ₁)
  set q := Real.sqrt f
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = τ₁⁻¹ := Real.sq_sqrt (inv_nonneg.2 hτ₁.le)
  have hb2 : b ^ 2 = |W| / τ₁ := Real.sq_sqrt (div_nonneg (abs_nonneg _) hτ₁.le)
  have hq2 : f ≤ q ^ 2 := by
    rcases le_or_gt 0 f with hf | hf
    · exact (Real.sq_sqrt hf).ge
    · nlinarith [sq_nonneg q]
  have hq2' : 0 ≤ q ^ 2 := sq_nonneg q
  -- `τ G ≤ τ (a² q² + b² + (d ρ)²)`.
  have hmain : G ≤ a ^ 2 * q ^ 2 + b ^ 2 + (d * ρ) ^ 2 := by
    rw [ha2, hb2]
    have h1 : f ≤ τ * (τ₁⁻¹ * q ^ 2) := by
      have : τ * (τ₁⁻¹ * q ^ 2) = q ^ 2 * (τ / τ₁) := by field_simp
      rw [this]
      have : 1 ≤ τ / τ₁ := (one_le_div hτ₁).2 hτ
      nlinarith
    have h2 : -W ≤ τ * (|W| / τ₁) := by
      have : τ * (|W| / τ₁) = |W| * (τ / τ₁) := by field_simp
      rw [this]
      have : 1 ≤ τ / τ₁ := (one_le_div hτ₁).2 hτ
      nlinarith [neg_le_abs W, abs_nonneg W]
    have h3 : -(τ * Rs) ≤ τ * (d * ρ) ^ 2 := by
      have := neg_abs_le Rs
      nlinarith
    have : τ * G ≤ τ * (τ₁⁻¹ * q ^ 2 + |W| / τ₁ + (d * ρ) ^ 2) := by
      rw [hG]; nlinarith
    exact le_of_mul_le_mul_left this hτpos
  have hS : 0 ≤ a * q + b + d * ρ := by positivity
  calc Real.sqrt G ≤ Real.sqrt ((a * q + b + d * ρ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_nonneg ha hq, mul_nonneg hd hρ, mul_nonneg (mul_nonneg ha hq) hb,
          mul_nonneg (mul_nonneg ha hq) (mul_nonneg hd hρ), mul_nonneg hb (mul_nonneg hd hρ)]
    _ = a * q + b + d * ρ := Real.sqrt_sq hS
    _ ≤ (a + b + d) * (1 + q + ρ) := by
        nlinarith [mul_nonneg ha hρ, mul_nonneg hb hq, mul_nonneg hb hρ, mul_nonneg hd hq,
          mul_nonneg ha hq, mul_nonneg hd hρ]

/-- `|R| ≤ (N ρ)²` from `|Rm| ≤ ρ²` in dimension `d = N` (`scalar_abs_le_rm`). -/
theorem thm1569_abs_scalar_le_of_rm {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (y : M) {N ρ : ℝ} (hN : (d : ℝ) = N)
    (h : Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ ρ ^ 2) :
    |metricScalarAt g y| ≤ (N * ρ) ^ 2 := by
  have h1 := scalar_abs_le_rm g y
  have hfr : Module.finrank ℝ (TangentSpace (𝓡 d) y) = d := finrank_euclideanSpace_fin
  rw [hfr, hN] at h1
  calc |metricScalarAt g y| ≤ N ^ 2 * ρ ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_left h (sq_nonneg N))
    _ = (N * ρ) ^ 2 := by ring

variable (E) in
/-- **(bd-f) `Thm1569PotentialGradientBoundStatement`, proved** (trace of (15.70)): in a regular
chart at a time `s ≤ s₁ < 0`, `τ (|∇f|² + R) = f - W` (`thm1569PotentialTrace` inserted in
`Thm1569ScalarEq`), `|R| ≤ n² |Rm| ≤ n² r̃⁻⁴`, so `|∇f| ≤ Cf (1 + √f + r̃⁻¹)` with
`Cf = (-s₁)^{-1/2} + (|W| / (-s₁))^{1/2} + n`. -/
theorem thm1569PotentialGradientBound : Thm1569PotentialGradientBoundStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc s₁ hs₁ hI hIn hcompat Rad hRad
  have hτ₁ : 0 < -s₁ := by rw [hx₀] at hs₁; linarith
  refine ⟨Real.sqrt (-s₁)⁻¹ + Real.sqrt (|W| / (-s₁)) + (Module.finrank ℝ E : ℝ),
    by positivity, ?_⟩
  rintro ψ ⟨c, rfl⟩ y s hs
  have hsO : (s : ℝ) ∈ c.openTimes := s.2
  have hsx : (s : ℝ) < x₀.time := by rw [hx₀]; linarith
  have hs0 : (s : ℝ) < 0 := by linarith
  have hRt : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ t : ℝ, t ≤ 0 → t ∈ R.times := fun t ht => by rw [hRt]; exact ht
  have hint : (s : ℝ) ∈ interior c.times :=
    RegularChart.mem_interior_times_of_mem_openTimes c hI (hmem _ (by linarith))
      (hmem 0 le_rfl) (by linarith : (s : ℝ) - 1 < s) hs0 hsO
  set f : c.Carrier → ℝ := fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
    (c.toSpaceTime (q, ⟨s, hsO.1⟩)) with hf_def
  have hpb : c.toRegularPartChart.pullback (fun z : R.flow.regularPart =>
      thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) s = f := by
    funext q
    exact c.toRegularPartChart.pullback_of_mem _ s.2 q
  set ρ : ℝ := (Rad (c.toRegularPartChart (y, s)).val).toReal⁻¹ with hρ_def
  have hρ : 0 ≤ ρ := inv_nonneg.2 ENNReal.toReal_nonneg
  change _root_.Bamler.StdParabolic.funDerivNorm (c.metric s) 1
      (c.toRegularPartChart.pullback (fun z : R.flow.regularPart =>
        thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) s) y ≤
    (Real.sqrt (-s₁)⁻¹ + Real.sqrt (|W| / (-s₁)) + (Module.finrank ℝ E : ℝ)) *
      (1 + Real.sqrt (f y) + ρ)
  rw [hpb]
  have hRHS : 0 ≤ (Real.sqrt (-s₁)⁻¹ + Real.sqrt (|W| / (-s₁)) + (Module.finrank ℝ E : ℝ)) *
      (1 + Real.sqrt (f y) + ρ) := by positivity
  by_cases hsm : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ f
  swap
  · have h0 : _root_.Bamler.StdParabolic.funDerivNorm (c.metric s) 1 f y = 0 := by
      unfold _root_.Bamler.StdParabolic.funDerivNorm
      simp [hsm]
    rw [h0]; exact hRHS
  refine (_root_.Bamler.StdParabolic.funDerivNorm_one (c.metric s) hsm y).trans_le ?_
  have hd : c.dim = Module.finrank ℝ E :=
    (limitRowSliceEngine (E := E) Y Z hlim φ R C hZ c s (interior_subset hint) hs0).1 ⟨y⟩
  have hd' : (c.dim : ℝ) = Module.finrank ℝ E := by exact_mod_cast hd
  have htr : metricScalarAt (c.metric s) y +
      laplacian (LeviCivita (c.metric s)) (c.metric s) f y =
      (Module.finrank ℝ E : ℝ) / (2 * ((x₀.time : ℝ) - s)) :=
    thm1569PotentialTrace (E := E) Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c s hint hsx y
  have hsc' : perelmanDifferentialBracket (c.metric s) ((x₀.time : ℝ) - s) f y = W :=
    hsc c s hsO hsx y
  simp only [perelmanDifferentialBracket, finrank_euclideanSpace_fin] at hsc'
  have hτ : -s₁ ≤ (x₀.time : ℝ) - s := by rw [hx₀]; linarith
  have hτpos : 0 < (x₀.time : ℝ) - s := hτ₁.trans_le hτ
  have h' : (metricScalarAt (c.metric s) y +
      laplacian (LeviCivita (c.metric s)) (c.metric s) f y) * (2 * ((x₀.time : ℝ) - s)) =
      (Module.finrank ℝ E : ℝ) := (eq_div_iff (by positivity)).1 htr
  have hG : ((x₀.time : ℝ) - s) * gradNormSq (c.metric s) f y =
      f y - W - ((x₀.time : ℝ) - s) * metricScalarAt (c.metric s) y := by
    have hgn : gradNormSq (c.metric s) f y = normGradSqFun (c.metric s) f y := rfl
    rw [hgn]
    linear_combination (-1 : ℝ) * hsc' + h' - hd'
  have hR : |metricScalarAt (c.metric s) y| ≤ ((Module.finrank ℝ E : ℝ) * ρ) ^ 2 :=
    thm1569_abs_scalar_le_of_rm (c.metric s) y hd' (hRad c.toRegularPartChart ⟨c, rfl⟩ y s hs0)
  exact thm1569_sqrt_grad_le_of_trace hτ₁ hτ hG (by positivity) hρ hR

/-! ## (bd-cut): the curvature-scale cutoff -/

/-- **`|Rm| ≤ r̃⁻²` from the finite-radius bounds** (Lemma 15.16(a), (g)): if `Rad > 0` on
`ℛ_{<0}` and, at every `x ∈ ℛ_{<0}` and every `0 < r` with `r < Rad(x)`, `|Rm| ≤ r⁻²` on some
`P°(x; r, -r², T)`, then `|Rm|(x) ≤ Rad(x)⁻²` (let `r ↗ Rad(x)`; `Rm(x) = 0` if `Rad(x) = ∞`). -/
theorem thm1569RadiusCurvatureBound_of_finiteRm {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {hI : R.times.OrdConnected} {hIn : R.times.Nontrivial}
    {hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart}
    {Rad : R.flow.SpaceTime → ℝ≥0∞}
    (hpos : ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) < 0 → 0 < Rad x)
    (hfin : ∀ x : R.flow.regularPart, (thm1560Spacetime R.flow hI hIn hcompat).time x < 0 →
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Rad x.val →
      ∃ T : ℝ, 0 < T ∧ (thm1560Spacetime R.flow hI hIn hcompat).RmBoundedOn
        ((thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd x r (r ^ 2) T) (r ^ 2)⁻¹) :
    Thm1569RadiusCurvatureBound R hI hIn hcompat Rad := by
  intro ψ hψ y s hs
  set x : R.flow.regularPart := ψ (y, s) with hx_def
  have hxt : (thm1560Spacetime R.flow hI hIn hcompat).time x = s := ψ.time_toFun (y, s)
  have hx0 : (thm1560Spacetime R.flow hI hIn hcompat).time x < 0 := by rw [hxt]; exact hs
  set a := Real.sqrt (normSq0S (ψ.metric s) y 4 (metricRm04At (ψ.metric s) y)) with ha_def
  have hbd : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Rad x.val → a ≤ (r ^ 2)⁻¹ := by
    intro r hr hlt
    obtain ⟨T, hT, hRm⟩ := hfin x hx0 r hr hlt
    have h := hRm ψ hψ (y, s)
      (RicciFlow.Geometry.RicciFlowSpacetime.mem_openParabolicNbhd_self hr (pow_pos hr 2) hT)
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at h
    exact h
  rcases eq_or_ne (Rad x.val) ⊤ with htop | htop
  · rw [htop, ENNReal.toReal_top, inv_zero, zero_pow two_ne_zero]
    have hev : ∀ᶠ r in atTop, a ≤ (r ^ 2)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with r hr
      exact hbd r hr (by rw [htop]; exact ENNReal.ofReal_lt_top)
    have ht : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    exact ge_of_tendsto ht hev
  · have hρ : 0 < (Rad x.val).toReal := ENNReal.toReal_pos (hpos x hx0).ne' htop
    have hev : ∀ᶠ r in 𝓝[<] (Rad x.val).toReal, a ≤ (r ^ 2)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsLT hρ] with r hr
      refine hbd r hr.1 ?_
      rw [ENNReal.ofReal_lt_iff_lt_toReal hr.1.le htop]
      exact hr.2
    have ht : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) (𝓝[<] (Rad x.val).toReal)
        (𝓝 (((Rad x.val).toReal ^ 2)⁻¹)) :=
      ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hρ.ne')).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [inv_pow]
    exact ge_of_tendsto ht hev

variable (E) in
/-- **(bd-cut) `Thm1569LimitCurvatureCutoffStatement`, proved** (Lemma 15.16 and Lemma 15.27 at
`Δ = 4`). `Rad` is the slab-window radius `r̃` (`thm1560_exists_slabWindowRadius`), with all
clauses of `Thm1560IsLimitRadius … 4` from the proved children (as in
`thm1569LimitCutoff'_of_flowLineEntry`; the large-`Δ` child at `Δ = 4` is
`thm1569SlabRadiusLargeDelta_four`). The cutoffs are those of
`thm1569_exists_isLimitCutoff_of_isLimitRadius`, whose `ℛ ⊆ ℛ*` input is the proved, binder-free
`limitRowRegularStar` (the `Δ = 1` route, not `NashRowStarCover`). The curvature bound is
`thm1569RadiusCurvatureBound_of_finiteRm` over the proved `thm1569SlabRadiusFiniteRmBound'`
(Bamler II Theorem 9.24's curvature clause on far windows). -/
theorem thm1569LimitCurvatureCutoff : Thm1569LimitCurvatureCutoffStatement.{u} E := by
  intro _ hCS Y Z hlim φ R C hZ _hWS hI hIn hcompat
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius hlim hZ
  have hrad : Thm1560IsLimitRadius Z φ R C hI hIn hcompat 4 Rad :=
    ⟨thm1560SlabRadiusPos Y Z hlim φ R C hZ ψ Rad hRad,
      thm1560SlabRadiusContinuous Y Z hlim φ R C hZ ψ Rad hRad,
      thm1560SlabRadiusSliceLipschitz_of_continuous thm1560SlabRadiusContinuous Y Z hlim φ R C hZ
        ψ Rad hRad,
      thm1560SlabRadiusTime_of_continuous thm1560SlabRadiusContinuous Y Z hlim φ R C hZ hI hIn
        hcompat ψ Rad hRad,
      thm1560SlabRadiusUnscathed Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
      thm1560SlabRadiusSuperlevel_of_volume
        (thm1560SlabRadiusSuperlevelVolume_closed thm1560RowBallChartTransfer) Y Z hlim φ R C hZ
        hI hIn hcompat ψ Rad hRad,
      thm1560SlabRadiusVolume'_of_children (thm1560SlabRadiusSublevelCover _ 4)
        thm1569SlabRadiusLargeDelta_four
        (thm1560PStarCellSliceVolume_of_lowerBound nashSmallScaleLowerBound'_all) rfl hCS Y Z
        hlim φ R C hZ hI hIn hcompat ψ Rad hRad⟩
  obtain ⟨C₀, η, -, hcut⟩ :=
    thm1569_exists_isLimitCutoff_of_isLimitRadius (limitRowRegularStar E) hlim hZ hI hIn hcompat
      hrad
  exact ⟨C₀, Rad, η, hcut, hrad, thm1569RadiusCurvatureBound_of_finiteRm hcut.1
    (thm1569SlabRadiusFiniteRmBound' Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad)⟩

end RicciFlow.Bamler.Structure
