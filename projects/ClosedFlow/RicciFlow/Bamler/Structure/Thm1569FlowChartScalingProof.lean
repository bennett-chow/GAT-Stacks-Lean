/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowLengthScalingSplit
import RicciFlow.Bamler.Structure.Thm1569ModelManifoldSplit
import RicciFlow.Geometry.Metric.ExplicitPathLength

/-! # Theorem 15.69, `Δ ≥ 4`: the one-chart scaling child over the flow-map children (J760)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730 ("the flow of
`τ∂_𝔱 - τ∇f_∞` is a dilation on `ℛ`").

* `RicciFlow.Geometry.riemannianEDistOf_map_le_mul_of_inner_le` (generic, PROVED): a `C¹` map
  `f : M → N` with `h(df v, df v) ≤ Q g(v, v)`, `Q > 0`, satisfies `d_h(f x, f y) ≤ √Q d_g(x, y)`
  (push near-shortest `C¹` curves forward).
* `thm1569FlowChartScaling_of_flowMap`: the one-chart child `Thm1569FlowChartScalingStatement`
  (J754) over J749's two flow-map children, `Thm1569FlowMapSmoothStatement` (FM-s) and
  `Thm1569FlowMapMetricStatement` (FM-g). So the brief's (s-1) is (FM-s), (s-2) is (FM-g), and
  (s-3') is not needed: the chain distance of `regularPartSpacetime` is the Riemannian distance of
  the slice metric (`SliceManifold.sliceEDist_eq_riemannianEDistOf`), and slice maps of regular
  charts are `1`-Lipschitz (`RegularChart.riemannianEDistOf_sliceMetric_le`).
  Proof: the time-`s`-to-`t` flow map `Φ : ℛ_s → ℛ_t` (slice manifolds of dimension `n`) is built
  from `Thm1569Complete`; (FM-s) makes it smooth and (FM-g) gives `Φ^* g_t = (t/s) g_s`, hence
  `d_{g_t}(Φ a, Φ b) ≤ (t/s)^{1/2} d_{g_s}(a, b)`; flow-line uniqueness (`thm1569FlowLineUnique`)
  identifies `Φ(ψ(p, s))` with `γ t`; and `|s|^{1/2} (t/s)^{1/2} = |t|^{1/2}`.
* `thm1569DilationIsometry_of_flowMap`: child (1) `Thm1569DilationIsometryStatement` over the
  explicit Theorem 15.28(c) binder, (FM-s) and (FM-g) (with J754's glue).

One proof of (FM-s) and (FM-g) thus serves hP (1) here and hP (4) (J749).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE

/-! ## Generic step: a map scaling the metric scales the distance -/

namespace RicciFlow.Geometry

/-- **A `C¹` map that scales the metric by at most `Q` scales the distance by at most `√Q`.**
If `f : M → N` is `C¹` and `h(df_y v, df_y v) ≤ Q g(v, v)` for all `y, v`, with `Q > 0`, then
`d_h(f x, f y) ≤ √Q d_g(x, y)`: push forward a `C¹` curve from `x` to `y` of `g`-length close to
`d_g(x, y)`. (`Q > 0` is needed when `d_g(x, y) = ∞`.) -/
theorem riemannianEDistOf_map_le_mul_of_inner_le {m k : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 m) M) (h : SmoothRiemannianMetric (𝓡 k) N) {f : M → N}
    (hf : ContMDiff (𝓡 m) (𝓡 k) 1 f) {Q : ℝ} (hQ : 0 < Q)
    (hle : ∀ y (v : TangentSpace (𝓡 m) y), h.inner (f y) (mfderiv (𝓡 m) (𝓡 k) f y v)
      (mfderiv (𝓡 m) (𝓡 k) f y v) ≤ Q * g.inner y v v) (x y : M) :
    riemannianEDistOf h (f x) (f y) ≤ ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf g x y := by
  set c := ENNReal.ofReal (Real.sqrt Q) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hQ)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_of_forall_gt_imp_ge_of_dense fun S hS => ?_
  have hR : riemannianEDistOf g x y < S / c := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct), mul_comm]
    exact hS
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_riemannianPathELength_lt g x y (S / c) hR
  have hd := riemannianEDistOf_le_riemannianPathELength h (f ∘ γ)
    (.of_contMDiffOn (hf.comp hγ).contMDiffOn) zero_le_one
  simp only [Function.comp_apply, hγ0, hγ1] at hd
  refine hd.trans ?_
  calc riemannianPathELength h (f ∘ γ) 0 1 ≤ c * riemannianPathELength g γ 0 1 := by
        unfold riemannianPathELength
        rw [← lintegral_const_mul' _ _ hct]
        refine setLIntegral_mono' measurableSet_Ioo fun s _ => ?_
        rw [hc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hQ.le]
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
        rw [mfderiv_comp_apply s (hf.contMDiffAt.mdifferentiableAt one_ne_zero)
          (hγ.contMDiffAt.mdifferentiableAt one_ne_zero)]
        exact hle _ _
    _ ≤ c * (S / c) := by gcongr
    _ = S := ENNReal.mul_div_cancel hc0 hct

end RicciFlow.Geometry

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A regular point at a negative time is a point of the `n`-dimensional slice manifold**
(`dim E = n`; its regular chart has dimension `dim E` by `thm1569_regularChart_dim_eq`). -/
theorem thm1569_exists_sliceManifold_val [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (hW : Thm1569WindowSetting Z φ R C)
    {n : ℕ} (hn : Module.finrank ℝ E = n) {t : ℝ} (y : R.flow.regularPart)
    (hy : ((y : R.flow.SpaceTime).time : ℝ) = t) (ht0 : t < 0) :
    ∃ w : SliceManifold R.flow t n, (w : R.flow.regularPart) = y := by
  obtain ⟨c, hcI, hx⟩ := y.2
  obtain ⟨a, ha⟩ := id hx
  have hdim : c.dim = n := by
    rw [← hn]
    refine thm1569_regularChart_dim_eq hlim hZ hW c a (by rw [ha]; exact y.2) ?_
    rw [ha, hy]
    exact ht0
  exact ⟨⟨y, hy, c, hdim, c.mem_range_toRegularPartChart hcI hx⟩, rfl⟩

/-- **The one-chart child over the flow-map children.** `Thm1569FlowChartScalingStatement` (J754)
over (FM-s) `Thm1569FlowMapSmoothStatement` and (FM-g) `Thm1569FlowMapMetricStatement` (J749).
See the module docstring. -/
theorem thm1569FlowChartScaling_of_flowMap {n Δ : ℕ}
    (hFS : Thm1569FlowMapSmoothStatement.{u} E n Δ)
    (hFG : Thm1569FlowMapMetricStatement.{u} E n Δ) :
    Thm1569FlowChartScalingStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp hI hIn hc γ γ' hγ hγ'
    s hs t ht ψ hψ p q σ hσ hp hq z z' hz hz'
  obtain ⟨χ, rfl⟩ := hψ
  subst hσ
  have hσO : (σ : ℝ) ∈ χ.openTimes := σ.2
  have hs0 : (σ : ℝ) < 0 := hs.1
  have ht0 : t < 0 := ht.1
  have hTsub : (thm1569Neg R).times ⊆ R.times ∩ Iio (x₀.time : ℝ) := fun τ hτ =>
    ⟨hτ.2, by rw [mem_Iio, hx₀]; exact hτ.1⟩
  -- the chart has dimension `n`
  have hdim : χ.dim = n := by
    rw [← hn]
    refine thm1569_regularChart_dim_eq hlim hZ hW χ (p, ⟨σ, hσO.1⟩)
      (χ.toSpacetimeChart_mem_regularPart (p, ⟨σ, hσO⟩)) ?_
    have hp' : χ.toSpaceTime (p, ⟨σ, hσO.1⟩) = γ σ := hp
    rw [hp', (hγ σ hs).1]
    exact hs0
  -- the time-`σ`-to-`t` flow map between slice manifolds
  have hex : ∀ w : SliceManifold R.flow σ n, ∃ w' : SliceManifold R.flow t n,
      ∃ Γ : ℝ → R.flow.SpaceTime, Γ σ = ((w : R.flow.regularPart) : R.flow.SpaceTime) ∧
        Γ t = ((w' : R.flow.regularPart) : R.flow.SpaceTime) ∧
        Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) Γ (thm1569Neg R).times := by
    intro w
    have hwt : (((w : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = σ := w.time_val
    obtain ⟨Γ, h0, hΓ⟩ := hcomp _ (w : R.flow.regularPart).2 (by rw [hwt, hx₀]; exact hs0)
    have hΓ' : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) Γ (thm1569Neg R).times :=
      fun τ hτ => hΓ τ (hTsub hτ)
    obtain ⟨w', hw'⟩ := thm1569_exists_sliceManifold_val hlim hZ hW hn
      ⟨Γ t, (hΓ' t ht).2.1⟩ (hΓ' t ht).1 ht0
    refine ⟨w', Γ, (congrArg Γ hwt.symm).trans h0, by rw [hw'], hΓ'⟩
  choose Φ Γ hΓ0 hΓt hΓ using hex
  have hFL : Thm1569FlowMapLines R n x₀ σ t Φ := fun w => ⟨Γ w, hΓ0 w, hΓt w, hΓ w⟩
  have hsm : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ :=
    hFS hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp σ t hs0 ht0 Φ hFL
  have hQ : 0 < t / σ := div_pos_of_neg_of_neg ht0 hs0
  have hmap := RicciFlow.Geometry.riemannianEDistOf_map_le_mul_of_inner_le
    (SliceManifold.metric R.flow σ n) (SliceManifold.metric R.flow t n) (hsm.of_le (by simp)) hQ
    (fun y v => (hFG hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp σ t hs0 ht0
      Φ hFL hsm y v v).le)
  -- the flow map sends the chart points to `z`, `z'`
  have himg : ∀ (a : χ.Carrier) (δ : ℝ → R.flow.SpaceTime),
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) δ (thm1569Neg R).times →
      ((χ.toSliceManifold hσO hdim a : R.flow.regularPart) : R.flow.SpaceTime) = δ σ →
      ((Φ (χ.toSliceManifold hσO hdim a) : R.flow.regularPart) : R.flow.SpaceTime) = δ t := by
    intro a δ hδ ha
    rw [← hΓt]
    exact thm1569FlowLineUnique hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp
      _ δ (hΓ _) hδ σ hs ((hΓ0 _).trans ha) t ht
  have hzΦ : (Φ (χ.toSliceManifold hσO hdim p) : R.flow.regularPart) = z :=
    Subtype.ext ((himg p γ hγ hp).trans hz.symm)
  have hz'Φ : (Φ (χ.toSliceManifold hσO hdim q) : R.flow.regularPart) = z' :=
    Subtype.ext ((himg q γ' hγ' hq).trans hz'.symm)
  subst hzΦ hz'Φ
  -- `|s|^{1/2} (t/s)^{1/2} = |t|^{1/2}`
  have hscale : (solitonScale σ : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (t / σ)) =
      (solitonScale t : ℝ≥0∞) := by
    have h1 : (0 : ℝ) ≤ -σ := by linarith
    have h2 : (0 : ℝ) ≤ -t := by linarith
    have hσ0 : (σ : ℝ) ≠ 0 := hs0.ne
    rw [← ENNReal.ofReal_coe_nnreal (p := solitonScale σ),
      ← ENNReal.ofReal_coe_nnreal (p := solitonScale t), ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    congr 1
    simp only [solitonScale, Real.coe_sqrt, Real.coe_toNNReal']
    rw [max_eq_left h1, max_eq_left h2, ← Real.sqrt_mul h1]
    congr 1
    field_simp
  calc (solitonScale σ : ℝ≥0∞) *
        (R.flow.regularPartSpacetime hI hIn hc).sliceEDist t
          (Φ (χ.toSliceManifold hσO hdim p) : R.flow.regularPart)
          (Φ (χ.toSliceManifold hσO hdim q) : R.flow.regularPart)
      = solitonScale σ * riemannianEDistOf (SliceManifold.metric R.flow t n)
          (Φ (χ.toSliceManifold hσO hdim p)) (Φ (χ.toSliceManifold hσO hdim q)) := by
        rw [SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hc]
    _ ≤ solitonScale σ * (ENNReal.ofReal (Real.sqrt (t / σ)) *
          riemannianEDistOf (SliceManifold.metric R.flow σ n) (χ.toSliceManifold hσO hdim p)
            (χ.toSliceManifold hσO hdim q)) :=
        mul_le_mul_of_nonneg_left (hmap _ _) (by positivity)
    _ ≤ solitonScale σ * (ENNReal.ofReal (Real.sqrt (t / σ)) *
          riemannianEDistOf (χ.metric σ) p q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (χ.riemannianEDistOf_sliceMetric_le hσO hdim p q) (by positivity)) (by positivity)
    _ = solitonScale t * riemannianEDistOf (χ.metric σ) p q := by rw [← mul_assoc, hscale]

/-- **`Thm1569DilationIsometryStatement` over Theorem 15.28(c), (FM-s) and (FM-g)**
(`thm1569DilationIsometry_of_flowChartScaling` with `thm1569FlowChartScaling_of_flowMap`). -/
theorem thm1569DilationIsometry_of_flowMap {n Δ : ℕ}
    (h1528c : Thm1528LengthMetricStatement.{u} E n Δ)
    (hFS : Thm1569FlowMapSmoothStatement.{u} E n Δ)
    (hFG : Thm1569FlowMapMetricStatement.{u} E n Δ) :
    Thm1569DilationIsometryStatement.{u} E n Δ :=
  thm1569DilationIsometry_of_flowChartScaling h1528c (thm1569FlowChartScaling_of_flowMap hFS hFG)

end RicciFlow.Bamler.Structure
