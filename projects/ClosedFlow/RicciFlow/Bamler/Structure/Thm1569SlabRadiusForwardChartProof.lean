/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusForwardExistenceProof
import RicciFlow.Bamler.Structure.TimeDepLocalFlowNhdsProof
import RicciFlow.Bamler.Structure.Thm1569SlabBackwardChartRealizationProof

/-! # Theorem 15.69, children (fw-b) and (fw-ch) of (ER-fwd)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, paragraph "Next, suppose
that `Δ ≥ 3`" (l.5722–5725); `Lem_tdrrm` (a), (g) (l.4743–4760); (15.70) (l.5585–5586).

* (fw-b) `ChartGradientFlowUniformForwardStatement` is PROVED here
  (`chartGradientFlowUniformForward`) as the time reversal `s ↦ 2σ - s` of the proved backward
  statement `chartGradientFlowUniform`: `g̃ s := g (2σ - s)`, `F̃ s := -F (2σ - s)`.
* (fw-ch) `Thm1569SlabRadiusForwardChartOfWindowStatement'` is proved here
  (`thm1569SlabRadiusForwardChartOfWindow'_of_children`) over two children, mirroring the
  backward chain (r1a) + (r1c) → (a1) → (FL-a):
  - (fc-k) `Thm1569SlabChartForwardCurvatureBoundStatement'`: `|Rm| ≤ Λ` on the chart ball over
    the forward times `[𝔱(z), 𝔱(z) + δ₁)`, `δ₁ = min(T₀/2, r²/8)` (forward twin of (r1c));
  - (fc-g) `Thm1569ChartPotentialForwardGradientBoundStatement'`: `|∇_{g_s} f|_{g_s} ≤ V` on the
    chart ball over the forward times (forward twin of (a3)).
  The proved steps are: the forward chart realization `thm1569SlabForwardChartRealization'`
  (forward twin of (r1a), from the window and `unscathedChartRealizationK`), the pointwise
  `ricci_upper_of_curvDerivNorm_le` (`|Rm| ≤ Λ ⟹ Ric ≤ d²Λ g`) and the generic metric comparison
  `ricciFlowMetricShrink` (`Ric ≤ K g ⟹ g_s ≤ e^{2K(t-s)} g_t`, forward twin of (a2)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (fw-b): time reversal of the uniform backward Picard–Lindelöf -/

/-- **Time reflection preserves local smoothness of a metric family.** If `g` is locally smooth
on `[a, b]` and `c - s ∈ [a, b]` for `s ∈ [a', b']`, then `s ↦ g (c - s)` is locally smooth on
`[a', b']` (compose the local extension with `(s, x) ↦ (c - s, x)`). -/
theorem metricFamilyLocallySmoothOn_reflect {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 d) M} {a b a' b' : ℝ} (c : ℝ)
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : ∀ s ∈ Icc a' b', c - s ∈ Icc a b) :
    MetricFamilyLocallySmoothOn (fun s => g (c - s)) a' b' := by
  intro p hp
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
      (fun z : ℝ × M => (c - z.1, z.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  obtain ⟨U, hU, l, hl, heq⟩ := hg (c - p.1, p.2) ⟨hab p.1 hp.1, mem_univ _⟩
  refine ⟨(fun z : ℝ × M => (c - z.1, z.2)) ⁻¹' U,
    hρ.continuous.continuousAt.preimage_mem_nhds hU, fun z => l (c - z.1, z.2),
    hl.comp hρ.contMDiffOn fun z hz => hz, fun z hzU hz => ?_⟩
  exact heq _ hzU ⟨hab z.1 hz.1, mem_univ _⟩

/-- **(fw-b) `ChartGradientFlowUniformForwardStatement`, proved**: the time reversal
`s ↦ 2σ - s` of the proved backward statement `chartGradientFlowUniform`, with
`g̃ s := g (2σ - s)` and `F̃ s := -F (2σ - s)` (the gradient is odd in the function). -/
theorem chartGradientFlowUniformForward : ChartGradientFlowUniformForwardStatement.{u} := by
  intro ρ δ₀ V hρ hδ₀ hV
  obtain ⟨δ, hδ, hδδ₀, hB⟩ := chartGradientFlowUniform.{u} ρ δ₀ V hρ hδ₀ hV
  refine ⟨δ, hδ, hδδ₀, ?_⟩
  intro d M _ _ _ _ g σ ε₀ hε₀ hg F hF p hcpt hV'
  set c : ℝ := 2 * σ with hc
  have hcσ : c - σ = σ := by rw [hc]; ring
  have hgr : MetricFamilyLocallySmoothOn (fun s => g (c - s)) (σ - δ₀) (σ + ε₀) :=
    metricFamilyLocallySmoothOn_reflect c hg fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hρm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
      (fun z : ℝ × M => (c - z.1, z.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hFr : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (fun s => -F (c - s)) z.1 z.2) (Ioo (σ - δ₀) (σ + ε₀) ×ˢ univ) :=
    (hF.comp hρm.contMDiffOn fun z hz =>
      ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, mem_univ _⟩).neg
  have hopen : IsOpen (Ioo (σ - ε₀) (σ + δ₀) ×ˢ (univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  have hdiff : ∀ s ∈ Ioo (σ - ε₀) (σ + δ₀), ∀ q : M,
      MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (F s) q := fun s hs q =>
    ((hF.contMDiffAt (hopen.mem_nhds ⟨hs, mem_univ _⟩)).comp q
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hcpt' : IsCompact (closure (riemannianBallOf ((fun s => g (c - s)) σ) p ρ)) := by
    change IsCompact (closure (riemannianBallOf (g (c - σ)) p ρ))
    rw [hcσ]; exact hcpt
  have hV'' : ∀ s ∈ Ioc (σ - δ₀) σ, ∀ q ∈ riemannianBallOf ((fun s => g (c - s)) σ) p ρ,
      ((fun s => g (c - s)) σ).inner q
        (gradientFun ((fun s => g (c - s)) s) ((fun s => -F (c - s)) s) q)
        (gradientFun ((fun s => g (c - s)) s) ((fun s => -F (c - s)) s) q) ≤ V ^ 2 := by
    intro s hs q hq
    change q ∈ riemannianBallOf (g (c - σ)) p ρ at hq
    change (g (c - σ)).inner q (gradientFun (g (c - s)) (-F (c - s)) q)
      (gradientFun (g (c - s)) (-F (c - s)) q) ≤ V ^ 2
    rw [hcσ] at hq ⊢
    have hs' : c - s ∈ Ico σ (σ + δ₀) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [gradientFun_neg (g (c - s)) (hdiff _ ⟨by linarith [hs'.1], hs'.2⟩ q)]
    simpa using hV' _ hs' q hq
  obtain ⟨ε, hε, β, hβ0, hβ⟩ := hB d M (fun s => g (c - s)) σ ε₀ hε₀ hgr
    (fun s => -F (c - s)) hFr p hcpt' hV''
  refine ⟨min ε ε₀, lt_min hε hε₀, fun s => β (c - s), by simpa only [hcσ] using hβ0, ?_⟩
  intro s hs
  have hsl : σ - min ε ε₀ < s := hs.1
  have hεl : min ε ε₀ ≤ ε := min_le_left _ _
  have hεr : min ε ε₀ ≤ ε₀ := min_le_right _ _
  have ht : c - s ∈ Ioo (σ - δ) (σ + ε) := ⟨by linarith [hs.2], by linarith⟩
  have hsub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c - t) s
      (-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id s).const_sub c)
  have hcomp := HasMFDerivAt.comp (f := fun t : ℝ => c - t) s (hβ (c - s) ht) hsub
  have hcc : c - (c - s) = s := sub_sub_cancel c s
  have hds : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (F s) (β (c - s)) :=
    hdiff s ⟨by linarith, by linarith [hs.2]⟩ _
  have key : ∀ w : TangentSpace (𝓡 d) (β (c - s)),
      (((1 : ℝ →L[ℝ] ℝ).smulRight w).comp (-ContinuousLinearMap.id ℝ ℝ) :
        ℝ →L[ℝ] TangentSpace (𝓡 d) (β (c - s))) = (1 : ℝ →L[ℝ] ℝ).smulRight (-w) := by
    intro w
    ext1
    simp
  refine hcomp.congr_mfderiv ?_
  simp only [hcc, gradientFun_neg (g s) hds, neg_neg]
  exact key _

/-! ## (fw-ch): proved steps -/

/-- **`|Rm| ≤ Λ` gives `Ric ≤ d²Λ g`** at a point of a `d`-manifold, from
`|Ric(v, v)| ≤ (d - 1)|Rm| g(v, v)` (the upper half of `ricci_scalar_lower_of_curvDerivNorm_le`). -/
theorem ricci_upper_of_curvDerivNorm_le {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (q : M) {Λ : ℝ} (hΛ : curvDerivNorm 0 g q ≤ Λ)
    (v : TangentSpace (𝓡 d) q) :
    ricciTensor g q v v ≤ ((d : ℝ) ^ 2 * Λ) * g.inner q v v := by
  have hN : 0 ≤ curvDerivNorm 0 g q := Real.sqrt_nonneg _
  have hd : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  have h := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm g q v
  rw [← RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq, hd] at h
  have hg : 0 ≤ g.inner q v v := by
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0]; simp
    · exact (g.pos q v h0).le
  have h1 := le_abs_self (ricciTensor g q v v)
  have hdd : ((d : ℝ) - 1) * curvDerivNorm 0 g q ≤ (d : ℝ) ^ 2 * Λ := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, zero_sub, neg_one_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, neg_nonpos]
      exact hN
    · have h1d : (1 : ℝ) ≤ d := by exact_mod_cast h0
      have hΛ0 : 0 ≤ Λ := hN.trans hΛ
      calc ((d : ℝ) - 1) * curvDerivNorm 0 g q ≤ ((d : ℝ) - 1) * Λ :=
            mul_le_mul_of_nonneg_left hΛ (by linarith)
        _ ≤ (d : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right (by nlinarith) hΛ0
  nlinarith [mul_le_mul_of_nonneg_right hdd hg]

/-- **Metric comparison under a Ricci upper bound** (generic; the forward twin of (a2)
`ricciFlowMetricGrowth`). Along a Ricci flow on `J ⊇ [s, t]`, if `Ric_{g_u} ≤ K g_u` at `x` for
`u ∈ [s, t]`, then `g_s ≤ e^{2K(t-s)} g_t` at `x`: `y(u) = g_u(v, v)` has `y' = -2 Ric(v, v) ≥
-2K y`, and Grönwall for `-y` gives `y(t) ≥ e^{-2K(t-s)} y(s)`. -/
theorem ricciFlowMetricShrink (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (J : Set ℝ) (hg : RicciFlow.Geometry.IsRicciFlowOn g J)
    (s t : ℝ) (hst : s ≤ t) (hJ : Icc s t ⊆ J) (K : ℝ) (x : M)
    (hK : ∀ u ∈ Icc s t, ∀ v : TangentSpace (𝓡 d) x,
      ricciTensor (g u) x v v ≤ K * (g u).inner x v v)
    (v : TangentSpace (𝓡 d) x) :
    (g s).inner x v v ≤ Real.exp (2 * K * (t - s)) * (g t).inner x v v := by
  have hd : ∀ u ∈ Icc s t, HasDerivWithinAt (fun r => -(g r).inner x v v)
      (-(-2 * ricciTensor (g u) x v v)) (Icc s t) u :=
    fun u hu => ((hg.equation u (hJ hu) x v v).mono hJ).neg
  have hcont : ContinuousOn (fun r => -(g r).inner x v v) (Icc s t) :=
    fun u hu => (hd u hu).continuousWithinAt
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := fun r => -(g r).inner x v v)
    (f' := fun u => -(-2 * ricciTensor (g u) x v v)) (δ := -(g s).inner x v v)
    (K := -(2 * K)) (ε := 0) hcont ?_ le_rfl ?_ t (right_mem_Icc.2 hst)
  · rw [gronwallBound_ε0] at hgr
    have hE : Real.exp (-(2 * K) * (t - s)) * Real.exp (2 * K * (t - s)) = 1 := by
      rw [← Real.exp_add, show -(2 * K) * (t - s) + 2 * K * (t - s) = 0 by ring, Real.exp_zero]
    have h1 : (g s).inner x v v * Real.exp (-(2 * K) * (t - s)) ≤ (g t).inner x v v := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * K * (t - s))).le
    calc (g s).inner x v v
        = (g s).inner x v v * Real.exp (-(2 * K) * (t - s)) * Real.exp (2 * K * (t - s)) := by
          rw [mul_assoc, hE, mul_one]
      _ ≤ (g t).inner x v v * Real.exp (2 * K * (t - s)) := h2
      _ = Real.exp (2 * K * (t - s)) * (g t).inner x v v := mul_comm _ _
  · intro u hu r hr
    have hu' : HasDerivWithinAt (fun r => -(g r).inner x v v)
        (-(-2 * ricciTensor (g u) x v v)) (Ici u) u :=
      (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1))
    simpa only [slope_def_module, smul_eq_mul] using hu'.liminf_right_slope_le hr
  · intro u hu
    have := hK u (Ico_subset_Icc_self hu) v
    linarith

/-- **The forward chart realization** (forward twin of (r1a) `thm1569SlabBackwardChartRealization'`;
Bamler III `Lem_tdrrm` (a), TeX l.4743–4745). If `P°(z; r/2, -r²/4, T₀)` is unscathed and
`𝔱(z) + T₀/2 < 0`, the closed `P(z; 3r/8, -r²/8, T₀/2)` is unscathed and the proved
`unscathedChartRealizationK` realizes a regular chart `c ∋ (p, 𝔱(z))` of dimension `n` with
`(𝔱(z) - r²/8, 𝔱(z) + T₀/2) ⊆ int c.times` and compact closure of `B_{g_{𝔱(z)}}(p, r/4)`. -/
theorem thm1569SlabForwardChartRealization' {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hn : Module.finrank ℝ E = n) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (hWS : Thm1569WindowSetting Z φ R C)
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {r T₀ : ℝ} (hr : 0 < r) (hT₀ : 0 < T₀) (z : R.flow.regularPart)
    (hzT : ((z : R.flow.SpaceTime).time : ℝ) + T₀ / 2 < 0)
    (hU : (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2) ((r / 2) ^ 2) T₀) :
    ∃ (c : R.flow.RegularChart) (p : c.Carrier), c.dim = n ∧
      Ioo (((z : R.flow.SpaceTime).time : ℝ) - r ^ 2 / 8)
        (((z : R.flow.SpaceTime).time : ℝ) + T₀ / 2) ⊆ interior c.times ∧
      (∀ h : ((z : R.flow.SpaceTime).time : ℝ) ∈ c.times,
        c.toSpaceTime (p, ⟨(z : R.flow.SpaceTime).time, h⟩) = z) ∧
      IsCompact (closure (riemannianBallOf (c.metric (z : R.flow.SpaceTime).time) p (r / 4))) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hU' : (R.flow.regularPartSpacetime hI hIn hcompat).IsUnscathed z (3 * r / 8)
      (r ^ 2 / 8) (T₀ / 2) :=
    hU.isUnscathed (by linarith) (by nlinarith) (by linarith)
  obtain ⟨c, p, hc⟩ := MetricFlow.unscathedChartRealizationK R.flow hI hIn hcompat z
    (3 * r / 8) (r ^ 2 / 8) (T₀ / 2) (by positivity) hU'
  have hRt : R.times = Iic 0 := hZ.2.1
  have hdim : c.dim = n := by
    rw [← hn]
    refine thm1569_regularChart_dim_eq hlim hZ hWS c (p, ⟨_, hc.time_mem⟩) ?_ ?_
    · rw [hc.apply_eq]; exact z.2
    · rw [hc.apply_eq]; linarith
  refine ⟨c, p, hdim, ?_, fun _ => hc.apply_eq, hc.isCompact_closure _ (by linarith)⟩
  refine interior_maximal (fun u hu => hc.window ⟨hu, ?_⟩) isOpen_Ioo
  rw [hRt]
  exact mem_Iic.2 (by linarith [hu.2])

/-! ## (fw-ch): the children -/

variable (E) in
/-- **Child (fc-k): the curvature bound over the forward times** (forward twin of (r1c)
`Thm1569SlabChartCurvatureBoundStatement'`; Bamler III `Lem_tdrrm` (a), (g), TeX l.4743–4760,
Bamler II Theorem 9.24). For each `r > 0` one `Λ` such that: for every regular `z` with
`r̃(z) ≥ r`, every `T₀ > 0` with `𝔱(z) + T₀ ≤ 0` and `P°(z; r/2, -r²/4, T₀)` unscathed, and every
`n`-dimensional regular chart `c` through `z = c(p, 𝔱(z))` with
`[𝔱(z), 𝔱(z) + δ₁) ⊆ int c.times`, `δ₁ = min(T₀/2, r²/8)`, one has `|Rm_{g_s}|(q) ≤ Λ` for
`q ∈ B_{g_{𝔱(z)}}(p, r/4)` and `s ∈ [𝔱(z), 𝔱(z) + δ₁)`.

*Why true.* `Λ = (3r/4)⁻²`. Theorem 9.24 at `r' = 3r/4 < r ≤ r̃(z)` (the proof of the proved
`thm1569SlabRadiusFiniteRmBound'`, keeping ALSO the death clause that
`thm1560SlabRadiusFiniteUnscathed` keeps) gives `T* ∈ (0, r'²]` with `|Rm| ≤ r'⁻²` on
`P°(z; r', -r'², T*)` and, if `T* < r'²` and `𝔱(z) + T* < 0`, death of every point of that `P°`
at `𝔱(z) + T*`. If `T* < δ₁`, then `T* < r²/8 < r'²` and `𝔱(z) + T* < 0`, so `z` itself dies at
`𝔱(z) + T*`; but `z ∈ B(z, r/2)` survives to every time of `(𝔱(z) - r²/4, 𝔱(z) + T₀)` by the
window. So `T* ≥ δ₁`, and exactly as in `thm1569SlabChartCurvatureBound'_of_children` the chart
point `c(q, s)` lies in `P°(z; r', -r'², T*)` (`sliceEDist_le`, `survivesTo_chart_of_mem_times`).
Est. 120–180 lines: (fc-k-i) the Theorem 9.24 curvature bound WITH the death clause (a copy of
`thm1569SlabRadiusFiniteRmBound'` keeping `thm924`'s death output, 80–120) and the glue above
(≈ 50, a copy of `thm1569SlabChartCurvatureBound'_of_children`). -/
def Thm1569SlabChartForwardCurvatureBoundStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∃ Λ : ℝ,
            ∀ z : R.flow.regularPart, ENNReal.ofReal r ≤ Rad z →
              ∀ T₀ : ℝ, 0 < T₀ → ((z : R.flow.SpaceTime).time : ℝ) + T₀ ≤ 0 →
              (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2)
                ((r / 2) ^ 2) T₀ →
              ∀ (c : R.flow.RegularChart) (p : c.Carrier), c.dim = n →
                Ico ((z : R.flow.SpaceTime).time : ℝ)
                  ((z : R.flow.SpaceTime).time + min (T₀ / 2) (r ^ 2 / 8)) ⊆ interior c.times →
                (∀ h : ((z : R.flow.SpaceTime).time : ℝ) ∈ c.times,
                  c.toSpaceTime (p, ⟨(z : R.flow.SpaceTime).time, h⟩) = z) →
                ∀ s ∈ Ico ((z : R.flow.SpaceTime).time : ℝ)
                    ((z : R.flow.SpaceTime).time + min (T₀ / 2) (r ^ 2 / 8)),
                  ∀ q ∈ riemannianBallOf (c.metric (z : R.flow.SpaceTime).time) p (r / 4),
                    curvDerivNorm 0 (c.metric s) q ≤ Λ

variable (E) in
/-- **Child (fc-g): the forward speed bound for `∇f` in the `g_s`-norm** (forward twin of (a3)
`Thm1569ChartPotentialGradientBoundStatement'`; Bamler III (15.70), TeX l.5585–5586, and
`∂_𝔱 f = |∇f|²`). For `ρ, δ₀ > 0`, a window `a ≤ 𝔱 ≤ b < 0` with `δ₀ ≤ -b/2` and a level `F₀`
there is `V > 0` such that for every regular chart `c`, `p` and `t ∈ [a, b]` with
`[t, t + δ₀) ⊆ int c.times` and `f(c(p, t)) ≤ F₀`: `|∇_{g_s} f(·, s)|²_{g_s} ≤ V²` on
`B_{g_t}(p, ρ)` for `s ∈ [t, t + δ₀)`.

*Why true.* As in the proved `thm1569ChartPotentialGradientBound'`: `τ|∇f|² ≤ f - W` at every
negative interior chart time (`thm1569PotentialGradientSqBound'`, `R ≥ 0`), so `2√τ √(f - W)` is
`1`-Lipschitz for `d_{g_t}` (`riemannianSqrtPotentialLipschitz`) and `f(·, t) - W ≤ S²` on the
ball, `S = √(F₀ - W)₊ + ρ/(2√(-b))`. FORWARD in time at a fixed chart point `q`,
`h(s) = f(q, s) - W ≥ 0` has `h' = |∇f|² ≤ h/τ_s ≤ 2h/(-b)` (`thm1569PotentialTimeDeriv`,
`τ_s = -s ≥ -b - δ₀ ≥ -b/2`), so Grönwall gives `h(s) ≤ S² e^{2δ₀/(-b)} ≤ S² e`, and
`|∇f|²_{g_s} ≤ h(s)/τ_s ≤ 2e S²/(-b)`. Est. 120–180 lines (the backward proof with the
monotonicity step replaced by Grönwall). -/
def Thm1569ChartPotentialForwardGradientBoundStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          ∀ ρ δ₀ : ℝ, 0 < ρ → 0 < δ₀ → ∀ a b F₀ : ℝ, b < 0 → δ₀ ≤ -b / 2 →
            ∃ V : ℝ, 0 < V ∧
            ∀ (c : R.flow.RegularChart) (p : c.Carrier) (t : ℝ), a ≤ t → t ≤ b →
              Ico t (t + δ₀) ⊆ interior c.times →
              (∀ h : t ∈ c.times, thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, h⟩)) ≤ F₀) →
              ∀ s ∈ Ico t (t + δ₀), ∀ q ∈ riemannianBallOf (c.metric t) p ρ,
                (c.metric s).inner q
                  (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q)
                  (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q) ≤
                  V ^ 2

/-! ## (fw-ch): glue -/

/-- **(fw-ch) over (fc-k) and (fc-g)**: `ρ = r/4`, `δ₀ = δ₁ = min(T₀/2, r²/8)`,
`K = n² max(Λ, 0) + 1`, speed `e^{Kδ₁} V`. The chart is `thm1569SlabForwardChartRealization'`
(with `ε₀ = r²/8`), `Ric ≤ K g` on the ball over `[𝔱(z), 𝔱(z) + δ₁)` by
`ricci_upper_of_curvDerivNorm_le`, and `g_{𝔱(z)} ≤ e^{2Kδ₁} g_s` by `ricciFlowMetricShrink`. -/
theorem thm1569SlabRadiusForwardChartOfWindow'_of_children {n Δ : ℕ}
    (hKc : Thm1569SlabChartForwardCurvatureBoundStatement'.{u} E n Δ)
    (hG : Thm1569ChartPotentialForwardGradientBoundStatement'.{u} E n Δ) :
    Thm1569SlabRadiusForwardChartOfWindowStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hKI hI hIn hcompat ψ Rad hRad
    r hr a b F₀ T₀ hb hT₀ hT₀b hwin
  obtain ⟨Λ, hΛ⟩ := hKc hn hCS h3 Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set δ₁ : ℝ := min (T₀ / 2) (r ^ 2 / 8) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₁T : δ₁ ≤ T₀ / 2 := min_le_left _ _
  have hδ₁r : δ₁ ≤ r ^ 2 / 8 := min_le_right _ _
  set K : ℝ := (n : ℝ) ^ 2 * max Λ 0 + 1 with hK_def
  have hΛ0 : 0 ≤ max Λ 0 := le_max_right _ _
  have hK0 : 0 < K := by positivity
  obtain ⟨V, hV, hG'⟩ := hG hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hKI hI hIn
    hcompat (r / 4) δ₁ (by positivity) hδ₁0 a b F₀ hb (by linarith)
  refine ⟨r / 4, δ₁, Real.exp (K * δ₁) * V, by positivity, hδ₁0, by positivity,
    fun z hz hza hzb hzr hzf => ?_⟩
  set t : ℝ := (z.time : ℝ) with ht
  have hU := hwin ⟨z, hz⟩ hza hzb hzr hzf
  obtain ⟨c, p, hdim, hint, hp, hcpt⟩ := thm1569SlabForwardChartRealization' hn hlim hZ hWS
    hI hIn hcompat hr hT₀ ⟨z, hz⟩ (by change t + T₀ / 2 < 0; linarith) hU
  refine ⟨c, p, r ^ 2 / 8, by positivity,
    (Ioo_subset_Ioo le_rfl (by linarith)).trans hint, hp, hcpt, fun s hs q hq => ?_⟩
  have hIco : Ico t (t + δ₁) ⊆ interior c.times := fun u hu =>
    hint ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcurv := hΛ ⟨z, hz⟩ hzr T₀ hT₀ (by change t + T₀ ≤ 0; linarith) hU c p hdim hIco hp
  have hgrad := hG' c p t hza hzb hIco (fun h => by rw [hp h]; exact hzf) s hs q hq
  have hst : Icc t s ⊆ c.times := fun u hu =>
    interior_subset (hIco ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩)
  have hd : (c.dim : ℝ) = n := by exact_mod_cast hdim
  set w := gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q
  have hshr := ricciFlowMetricShrink c.dim c.metric c.times c.isRicciFlowOn t s hs.1 hst K q
    (fun u hu v => by
      have h1 := ricci_upper_of_curvDerivNorm_le (c.metric u) q
        ((hcurv u ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩ q hq).trans (le_max_left Λ 0)) v
      rw [hd] at h1
      have hg : 0 ≤ (c.metric u).inner q v v := by
        rcases eq_or_ne v 0 with h0 | h0
        · rw [h0]; simp
        · exact ((c.metric u).pos q v h0).le
      have hle : (n : ℝ) ^ 2 * max Λ 0 ≤ K := by rw [hK_def]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hle hg)) w
  have hnn : 0 ≤ (c.metric s).inner q w w := by
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0]; simp
    · exact ((c.metric s).pos q w h0).le
  have hexp : Real.exp (2 * K * (s - t)) ≤ Real.exp (K * δ₁) ^ 2 := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h' : s - t ≤ δ₁ := by linarith [hs.2]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h' hK0.le]
  calc (c.metric t).inner q w w ≤ Real.exp (2 * K * (s - t)) * (c.metric s).inner q w w :=
        hshr
    _ ≤ Real.exp (K * δ₁) ^ 2 * V ^ 2 := by gcongr
    _ = (Real.exp (K * δ₁) * V) ^ 2 := by ring

/-- **(ER-fwd) over (fw-nd), (fc-k) and (fc-g)**, with (fw-b) proved here. -/
theorem thm1569SlabRadiusForwardExistence'_of_fwChildren {n Δ : ℕ}
    (hnd : Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ)
    (hKc : Thm1569SlabChartForwardCurvatureBoundStatement'.{u} E n Δ)
    (hG : Thm1569ChartPotentialForwardGradientBoundStatement'.{u} E n Δ) :
    Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ :=
  thm1569SlabRadiusForwardExistence'_of_noEarlyDeath hnd
    (thm1569SlabRadiusForwardChartOfWindow'_of_children hKc hG) chartGradientFlowUniformForward

end RicciFlow.Bamler.Structure
