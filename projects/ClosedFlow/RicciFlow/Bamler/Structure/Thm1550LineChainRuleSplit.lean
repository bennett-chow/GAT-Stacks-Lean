/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofD
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariable
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.MetricFlow.RegularChartCoordImage
import RicciFlow.Bamler.MetricFlow.ChartRealization
import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison

/-! # Theorem 15.50 (v): the chain rule along a `y∞_l`-line, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (`∂_s f_s = ∇y∞_l · ∇f_s`). This file proves `Thm1550LineKernelChainRuleStatement`
(`Thm1550LineChildrenProofD.lean`) over one generic Riemannian child,
`RiemannianUnitSpeedChainRuleStatement`.

The route uses no splitting, no parallel field and no ODE uniqueness. The line `γ` is only
`1`-Lipschitz for `d_t`, with `y∞_l(t, γ σ) = y∞_l(t, γ α) + (σ - α)`. In a regular chart at
`(t, γ s)` the local isometry (Definition 9.11 (3)) turns `d_t` into the length distance of
`g_t`, so the lifted curve `q` is `1`-Lipschitz for `d_{g_t}` near `s`, while `y = y∞_l` grows
at unit rate along `q` and has unit gradient (`Thm1550Gram`). The child then gives `q` the
velocity `∇y` at `s` (comparison of `d_{g_t}` with the frozen chart norm, constant `K ↓ 1`), and
the chain rule for the smooth kernel `K(·; y)` (Bamler II Theorem 9.12(f),
`contMDiffOn_regularPartHeatKernel_left`) closes the identity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Child (the chain rule along a unit-rate curve).** On a Riemannian manifold `(M, g)`
modelled on `ℝⁿ`, let `q` be a curve, continuous at `s`, which is `1`-Lipschitz at `s` for the
length distance of `g` near `s`, and along which `f` increases at unit rate near `s`. If `∇f`
is a unit vector at `q s`, then for every `h` differentiable at `q s`,
`(h ∘ q)'(s) = ⟨∇h, ∇f⟩(q s)`.

*Why true.* `|∇f| = 1` forces `df_{q s} ≠ 0`, so `f` is differentiable at `q s`. In the chart at
`q s`, the displacement `v = q(s + h) - q s` has frozen `g_{q s}`-norm at most `K |h|` for every
`K > 1` and small `h` (`exists_open_riemannianEDistOf_comparison`), while
`⟨∇f, v⟩ = h + o(h)`. Hence `|v - h ∇f|² ≤ (K² - 1) h² + o(h²)`, so `q` has velocity `∇f` at
`s`, and the chart chain rule gives `dh(∇f) = ⟨∇h, ∇f⟩`. -/
def RiemannianUnitSpeedChainRuleStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 n) M)
    (q : ℝ → M) (s : ℝ) (f h : M → ℝ),
    ContinuousAt q s →
    (∀ᶠ s' in 𝓝 s, riemannianEDistOf g (q s) (q s') ≤ ENNReal.ofReal |s' - s|) →
    (∀ᶠ s' in 𝓝 s, f (q s') = f (q s) + (s' - s)) →
    g.inner (q s) (gradientFun g f (q s)) (gradientFun g f (q s)) = 1 →
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) h (q s) →
    HasDerivAt (fun s' => h (q s'))
      (g.inner (q s) (gradientFun g h (q s)) (gradientFun g f (q s))) s

/-- **Coercivity of a positive definite bilinear form** on a finite-dimensional space:
`m ‖v‖² ≤ B(v, v)` for some `m > 0` (minimum of `B(v, v)` on the unit sphere). -/
theorem exists_pos_mul_norm_sq_le_of_posDef {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) : ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ B v v := by
  by_cases hne : (Metric.sphere (0 : F) 1).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn hne
      (Continuous.continuousOn (by fun_prop : Continuous fun v : F => B v v))
    have hv₀0 : v₀ ≠ 0 := by
      rintro rfl
      simp at hv₀
    refine ⟨B v₀ v₀, hpos v₀ hv₀0, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
      simp [norm_smul, hn.ne']
    have h1 := hmin hw
    simp only [mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul] at h1
    have h2 : B v₀ v₀ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) * ‖v‖ ^ 2 = B v v := by
      field_simp
    linarith
  · refine ⟨1, one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    exact absurd ⟨‖v‖⁻¹ • v, by simp [norm_smul, (norm_pos_iff.2 hv).ne']⟩ hne

/-- **Velocity of a unit-rate curve along a unit gradient** (chart level). Let `B` be an inner
product on a finite-dimensional space, `f` differentiable at `c s` with gradient `u`
(`df = B(u, ·)`) and `B(u, u) = 1`. If `c` satisfies `B(Δc, Δc) ≤ K² (s' - s)²` near `s` for
every `K > 1`, and `f ∘ c` increases at unit rate near `s`, then `c'(s) = u`. -/
theorem hasDerivAt_of_unit_gradient_curve {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) {c : ℝ → F}
    {f : F → ℝ} {u : F} {s : ℝ} (hf : HasFDerivAt f (B u) (c s)) (hu : B u u = 1)
    (hK : ∀ K > 1, ∀ᶠ s' in 𝓝 s, B (c s' - c s) (c s' - c s) ≤ K ^ 2 * (s' - s) ^ 2)
    (hrate : ∀ᶠ s' in 𝓝 s, f (c s') = f (c s) + (s' - s)) :
    HasDerivAt c u s := by
  obtain ⟨m, hm, hmB⟩ := exists_pos_mul_norm_sq_le_of_posDef B hpos
  set A : ℝ := 2 / Real.sqrt m with hA
  have hApos : 0 < A := div_pos two_pos (Real.sqrt_pos.2 hm)
  have hA2 : A ^ 2 * m = 4 := by
    rw [hA, div_pow, Real.sq_sqrt hm.le]
    field_simp
    norm_num
  have hnorm : ∀ᶠ s' in 𝓝 s, ‖c s' - c s‖ ≤ A * |s' - s| := by
    filter_upwards [hK 2 one_lt_two] with s' hs'
    have h1 : m * ‖c s' - c s‖ ^ 2 ≤ m * (A * |s' - s|) ^ 2 := by
      calc m * ‖c s' - c s‖ ^ 2 ≤ B (c s' - c s) (c s' - c s) := hmB _
        _ ≤ 2 ^ 2 * (s' - s) ^ 2 := hs'
        _ = m * (A * |s' - s|) ^ 2 := by
          rw [mul_pow, sq_abs]
          linear_combination (-(s' - s) ^ 2) * hA2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (le_of_mul_le_mul_left h1 hm)
  have hcont : Tendsto c (𝓝 s) (𝓝 (c s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hnorm ?_
    exact (by fun_prop : Continuous fun s' : ℝ => A * |s' - s|).tendsto' s 0 (by simp)
  have hquad : ∀ (v : F) (r : ℝ), B (v - r • u) (v - r • u) = B v v - 2 * r * B u v + r ^ 2 := by
    intro v r
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hsymm v u, hu]
    ring
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set K : ℝ := Real.sqrt (1 + m * ε ^ 2 / 2) with hKdef
  have hK2 : K ^ 2 = 1 + m * ε ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hK1 : 1 < K := (Real.lt_sqrt zero_le_one).2 (by
    rw [one_pow]
    have := mul_pos hm (pow_pos hε 2)
    linarith)
  set δ : ℝ := m * ε ^ 2 / (4 * A) with hδdef
  have hδ : 0 < δ := by positivity
  have hδA : δ * A = m * ε ^ 2 / 4 := by
    rw [hδdef]
    field_simp
  filter_upwards [hK K hK1, hnorm, hrate, hcont.eventually (hf.isLittleO.def hδ)]
    with s' h1 h2 h3 h4
  rw [hK2] at h1
  have hr : |(s' - s) - B u (c s' - c s)| ≤ δ * (A * |s' - s|) := by
    have he : f (c s') - f (c s) - B u (c s' - c s) = (s' - s) - B u (c s' - c s) := by
      rw [h3]
      ring
    rw [he, Real.norm_eq_abs] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left h2 hδ.le)
  have hexp : B (c s' - c s - (s' - s) • u) (c s' - c s - (s' - s) • u) =
      B (c s' - c s) (c s' - c s) - 2 * (s' - s) * B u (c s' - c s) + (s' - s) ^ 2 :=
    hquad _ _
  have hhr : (s' - s) * ((s' - s) - B u (c s' - c s)) ≤ m * ε ^ 2 / 4 * (s' - s) ^ 2 := by
    calc (s' - s) * ((s' - s) - B u (c s' - c s))
        ≤ |(s' - s) * ((s' - s) - B u (c s' - c s))| := le_abs_self _
      _ = |s' - s| * |(s' - s) - B u (c s' - c s)| := abs_mul _ _
      _ ≤ |s' - s| * (δ * (A * |s' - s|)) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
      _ = m * ε ^ 2 / 4 * (s' - s) ^ 2 := by
        rw [← hδA, ← sq_abs (s' - s)]
        ring
  have hw : B (c s' - c s - (s' - s) • u) (c s' - c s - (s' - s) • u) ≤
      m * (ε * |s' - s|) ^ 2 := by
    rw [hexp, mul_pow, sq_abs]
    nlinarith
  have hm2 := le_of_mul_le_mul_left ((hmB _).trans hw) hm
  rw [Real.norm_eq_abs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hm2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **`RiemannianUnitSpeedChainRuleStatement` holds**: the chart argument of its docstring, via
`hasDerivAt_of_unit_gradient_curve` and `exists_open_riemannianEDistOf_comparison`. -/
theorem riemannianUnitSpeedChainRule : RiemannianUnitSpeedChainRuleStatement.{u} := by
  intro n M _ _ _ _ g q s f h hqc hdist hrate hunit hh
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  -- `f` is differentiable at `q s`, since its gradient is a unit vector
  have hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (q s) := by
    by_contra hnd
    have h0 : gradientFun g f (q s) = 0 :=
      gradientFun_eq_zero_of_mfderiv_eq_zero g f (mfderiv_zero_of_not_mdifferentiableAt hnd)
    rw [h0] at hunit
    simp at hunit
  set φ := extChartAt (𝓡 n) (q s) with hφ
  have hrange : range (𝓡 n) = univ := ModelWithCorners.range_eq_univ _
  -- chart derivatives of `f` and `h`
  have hwritten : ∀ {k : M → ℝ}, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) k (q s) →
      HasFDerivAt (writtenInExtChartAt (𝓡 n) 𝓘(ℝ, ℝ) (q s) k)
        (g.inner (q s) (gradientFun g k (q s))) (φ (q s)) := by
    intro k hk
    have hd := hk.differentiableWithinAt_writtenInExtChartAt
    rw [hrange, differentiableWithinAt_univ] at hd
    have heq : g.inner (q s) (gradientFun g k (q s)) =
        fderiv ℝ (writtenInExtChartAt (𝓡 n) 𝓘(ℝ, ℝ) (q s) k) (φ (q s)) := by
      ext v
      rw [inner_gradientFun]
      exact mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq hk EventuallyEq.rfl v
    rw [heq]
    exact hd.hasFDerivAt
  have hval : ∀ {k : M → ℝ} {x : M}, x ∈ φ.source →
      writtenInExtChartAt (𝓡 n) 𝓘(ℝ, ℝ) (q s) k (φ x) = k x := by
    intro k x hx
    change (extChartAt 𝓘(ℝ, ℝ) (k (q s))) (k (φ.symm (φ x))) = k x
    rw [φ.left_inv hx]
    simp
  have hsrc : ∀ᶠ s' in 𝓝 s, q s' ∈ φ.source :=
    hqc.preimage_mem_nhds (extChartAt_source_mem_nhds (q s))
  have hS : ∀ w : EuclideanSpace ℝ (Fin n),
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (q s)).symmL ℝ (q s) w
        = w := fun w => by
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source _ (q s))]
    exact (tangentBundleCore (𝓡 n) M).coordChange_self _ _ (mem_achart_source _ (q s)) w
  -- the velocity of the chart curve
  have hvel : HasDerivAt (fun s' => φ (q s')) (gradientFun g f (q s)) s := by
    refine hasDerivAt_of_unit_gradient_curve (g.inner (q s)) (g.symm (q s)) (g.pos (q s))
      (f := writtenInExtChartAt (𝓡 n) 𝓘(ℝ, ℝ) (q s) f) (hwritten hfd) hunit ?_ ?_
    · intro K hK
      obtain ⟨U, hpU, -, hcmp⟩ :=
        Geometry.Metric.exists_open_riemannianEDistOf_comparison g (q s) hK
      filter_upwards [hqc.preimage_mem_nhds (U.isOpen.mem_nhds hpU), hdist] with s' hU' hd'
      have h0 := (hcmp (q s) hpU (q s') hU').1
      have h1 : ENNReal.ofReal (Real.sqrt (g.inner (q s) (φ (q s') - φ (q s))
          (φ (q s') - φ (q s)))) ≤ ENNReal.ofReal K * riemannianEDistOf g (q s) (q s') := by
        rw [← hS (φ (q s') - φ (q s))]
        exact h0
      have hK0 : (0 : ℝ) ≤ K := by linarith
      have h2 : ENNReal.ofReal (Real.sqrt (g.inner (q s) (φ (q s') - φ (q s))
          (φ (q s') - φ (q s)))) ≤ ENNReal.ofReal K * ENNReal.ofReal |s' - s| :=
        h1.trans (by gcongr)
      rw [← ENNReal.ofReal_mul hK0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      have h3 := (Real.sqrt_le_left (by positivity)).1 h2
      rw [mul_pow, sq_abs] at h3
      exact h3
    · filter_upwards [hrate, hsrc] with s' h1 h2
      rw [hval h2, hval (mem_extChartAt_source (q s)), h1]
  have hd := (hwritten hh).comp_hasDerivAt s hvel
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with s' h1
  exact (hval h1).symm

/-- **The local lift of a curve through a slice map.** At a left-accumulation time `t` of the
chart, a curve in `X_t`, continuous at `s` and passing through `φ_t(p)` at `s`, lifts near `s`
to a curve of the chart manifold, continuous at `s` and through `p` at `s`. -/
theorem regularChart_exists_local_lift_slice {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {t : ℝ} (ht : t ∈ c.times) (hacc : IsLeftAccumulationTime I t)
    {γ : ℝ → F.Slice ⟨t, c.times_subset ht⟩} {s : ℝ} (hγ : ContinuousAt γ s) {p : c.Carrier}
    (hp : c.slice ⟨t, ht⟩ p = γ s) :
    ∃ q : ℝ → c.Carrier, q s = p ∧ ContinuousAt q s ∧
      ∀ᶠ s' in 𝓝 s, c.slice ⟨t, ht⟩ (q s') = γ s' := by
  have hemb := c.isOpenEmbedding_slice ht hacc
  have : Nonempty c.Carrier := ⟨p⟩
  have hrange : γ s ∈ range (c.slice ⟨t, ht⟩) := ⟨p, hp⟩
  refine ⟨fun s' => (hemb.toOpenPartialHomeomorph _).symm (γ s'), ?_, ?_, ?_⟩
  · simp only [← hp, hemb.toOpenPartialHomeomorph_left_inv]
  · exact ((hemb.toOpenPartialHomeomorph _).continuousAt_symm (by simpa using hrange)).comp hγ
  · filter_upwards [hγ.preimage_mem_nhds (hemb.isOpen_range.mem_nhds hrange)] with s' hs'
    exact hemb.toOpenPartialHomeomorph_right_inv _ hs'

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550LineKernelChainRuleStatement` over the Riemannian chain rule along a unit-rate
curve.** The chart `c₁` is a regular chart at `(t, γ s)` with `t` interior to its times; the
curve is lifted through the open slice map; the local isometry and the Lipschitz bound give the
distance hypothesis, the line identity gives unit rate, `Thm1550Gram` the unit gradient, and
`contMDiffOn_regularPartHeatKernel_left` the smoothness of `K(·; y)`. -/
theorem thm1550LineKernelChainRule_of_children {k : ℕ}
    (hCR : RiemannianUnitSpeedChainRuleStatement.{u}) :
    Thm1550LineKernelChainRuleStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 l α β hαβ γ hreg hLip hlin s hs
  have hRt : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ x : ℝ, x ∈ R.times ↔ x ≤ 0 := fun x => by rw [hRt]; rfl
  have hsI : s ∈ Icc α β := Ioo_subset_Icc_self hs
  have hIcc : Icc α β ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  obtain ⟨c, p₁, h₁, hint, hp₁⟩ := exists_regularChart_interior (hreg s hsI)
    (mem_of_superset (Iic_mem_nhds ht0) fun x hx => (hmem x).2 hx)
  have hcN : c.times ∈ 𝓝 (t : ℝ) := mem_interior_iff_mem_nhds.1 hint
  have hsl : ∀ p, c.toSpaceTime (p, ⟨t, h₁⟩) ∈ thm1550Reg R.flow a := fun p =>
    ⟨⟨c, mem_nhdsWithin_of_mem_nhds hcN, ⟨(p, ⟨t, h₁⟩), rfl⟩⟩, hat, ht0⟩
  refine ⟨c, h₁, hsl, p₁, hp₁, ?_⟩
  intro c₀ s₀ h₀ hs₀ hsl₀ p₀
  have hγs : c.slice ⟨t, h₁⟩ p₁ = γ s := (c.eq_slice_of_toSpaceTime_eq (t := ⟨t, h₁⟩) hp₁).2
  have hacc : IsLeftAccumulationTime R.times t := fun ε hε =>
    ⟨t - ε / 2, (hmem _).2 (by linarith), by linarith, by linarith⟩
  obtain ⟨q, hq_s, hqc, hslq⟩ := regularChart_exists_local_lift_slice c h₁ hacc
    (hLip.continuousOn.continuousAt hIcc) hγs
  have hpt : ∀ᶠ s' in 𝓝 s, c.toSpaceTime (q s', ⟨t, h₁⟩) = ⟨t, γ s'⟩ := by
    filter_upwards [hslq] with s' h1
    rw [← h1]
    rfl
  -- the distance hypothesis
  obtain ⟨U, hU, hUeq⟩ := c.localIsometry ⟨t, h₁⟩ p₁
  have hdist : ∀ᶠ s' in 𝓝 s,
      riemannianEDistOf (c.metric t) (q s) (q s') ≤ ENNReal.ofReal |s' - s| := by
    filter_upwards [hqc.preimage_mem_nhds (hq_s ▸ hU), hslq, hIcc] with s' hU' h1 h2
    have hqU : q s ∈ U := hq_s ▸ mem_of_mem_nhds hU
    rw [← hUeq (q s) hqU (q s') hU', h1, hq_s, hγs]
    calc edist (γ s) (γ s') ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist s s' := hLip hsI h2
      _ = ENNReal.ofReal |s' - s| := by
        rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, abs_sub_comm]
  -- unit rate
  have hrate : ∀ᶠ s' in 𝓝 s, yinf l (c.toSpaceTime (q s', ⟨t, h₁⟩)) =
      yinf l (c.toSpaceTime (q s, ⟨t, h₁⟩)) + (s' - s) := by
    filter_upwards [hpt, hIcc] with s' h1 h2
    rw [h1, hpt.self_of_nhds, hlin s' h2, hlin s hsI]
    ring
  -- unit gradient
  have hunit := hgram c t h₁ hsl l l (q s)
  rw [ite_eq_left rfl] at hunit
  -- smoothness of the kernel
  have hyy : c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩) ∈ R.flow.regularPart := (hsl₀ p₀).1
  have hOrd : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    intro t ht
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hsm := contMDiffOn_regularPartHeatKernel_left hOrd hIl hyy c h0
  have htopen : (t : ℝ) ∈ c.openTimes := c.mem_openTimes_of_mem_nhds hcN
  have hKat : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun p => c.chartValue (fun x => R.flow.regularPartHeatKernel x
        (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩))) t p) (q s) := by
    have hw := hsm ((t : ℝ), q s) ⟨⟨htopen, hs₀, ht0⟩, mem_univ _⟩
    have hj : ContMDiffWithinAt (𝓡 c.dim) (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞
        (fun p : c.Carrier => ((t : ℝ), p)) univ (q s) :=
      (contMDiffAt_const.prodMk contMDiffAt_id).contMDiffWithinAt
    exact contMDiffWithinAt_univ.1 (hw.comp (q s) hj fun p _ => ⟨⟨htopen, hs₀, ht0⟩, trivial⟩)
  have hfun : (fun p => c.chartValue (fun x => R.flow.regularPartHeatKernel x
      (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩))) t p) = fun p => R.flow.regularPartHeatKernel
        (c.toSpaceTime (p, ⟨t, h₁⟩)) (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩)) :=
    funext fun p => c.chartValue_of_mem _ h₁ p
  rw [hfun] at hKat
  have hd := hCR c.dim c.Carrier (c.metric t) q s
    (fun p => yinf l (c.toSpaceTime (p, ⟨t, h₁⟩)))
    (fun p => R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨t, h₁⟩))
      (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩))) hqc hdist hrate hunit
    (hKat.mdifferentiableAt (by simp))
  rw [hq_s] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hpt] with s' h1
  simp only [h1]

/-- **Theorem 15.50 (v), the chain rule along a `y∞_l`-line** (`Thm1550LineChildrenProofD`). -/
theorem thm1550LineKernelChainRule {k : ℕ} : Thm1550LineKernelChainRuleStatement.{u} E k :=
  thm1550LineKernelChainRule_of_children riemannianUnitSpeedChainRule

end RicciFlow.Bamler.Structure
