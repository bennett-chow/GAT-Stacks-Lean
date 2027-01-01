/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusChartBoundProof
import RicciFlow.Bamler.Structure.Lem222ScalarNonnegProof
import RicciFlow.Analysis.Heat.SmoothKernelLipschitzLocal

/-! # Theorem 15.69, (FL-a): children (a2) and (a3)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, (15.70) (TeX l.5585–5586) and the proof
paragraph "Next, suppose that `Δ ≥ 3`" of Theorem 15.69 (TeX l.5722–5724).

Children of `thm1569SlabRadiusChartBound'_of_children` (`Thm1569SlabRadiusChartBoundProof.lean`):

* (a2) `ricciFlowMetricGrowth : RicciFlowMetricGrowthStatement`: for fixed `v`,
  `y(u) = g_u(v, v)` has `y' = -2 Ric(v, v) ≤ 2K y` within `[s, t]`, so Grönwall
  (`le_gronwallBound_of_liminf_deriv_right_le`, `ε = 0`) gives `y(t) ≤ y(s) e^{2K(t - s)}`.
* (a3) `thm1569ChartPotentialGradientBound'`: `τ|∇f|² ≤ f - W` at every negative interior chart
  time (`thm1569PotentialGradientSqBound'`, which uses `R ≥ 0`, Lemma 2.22; the hypothesis
  `R ≥ -K` is not needed), so `2√τ √(f - W)` is `1`-Lipschitz for `d_{g_t}`
  (`riemannianSqrtPotentialLipschitz`, the inequality version of
  `ofReal_two_sqrt_sub_le_add_riemannianEDistOf`), giving `f(·, t) - W ≤ S²` on `B_{g_t}(p, ρ)`
  with `S = √(F₀ - W)₊ + ρ/(2√(-b))`; `∂_s f = |∇f|² ≥ 0` (`thm1569PotentialTimeDeriv`, the
  partial time derivative at a fixed chart point) gives `f(q, s) ≤ f(q, t)` for `s ≤ t`; hence
  `(-b)|∇f|²_{g_s} ≤ (-s)|∇f|²_{g_s} ≤ f(q, s) - W ≤ S²`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (a2): metric growth under a Ricci lower bound -/

/-- **(a2) `RicciFlowMetricGrowthStatement`, proved**: along a Ricci flow on `J ⊇ [s, t]` with
`Ric_{g_u} ≥ -K g_u` at `x`, `g_t ≤ e^{2K(t-s)} g_s` at `x` (Grönwall for `∂_u g = -2 Ric`). -/
theorem ricciFlowMetricGrowth : RicciFlowMetricGrowthStatement.{u} := by
  intro d M _ _ _ _ g J hg s t hst hJ K x hK v
  have hd : ∀ u ∈ Icc s t, HasDerivWithinAt (fun r => (g r).inner x v v)
      (-2 * ricciTensor (g u) x v v) (Icc s t) u :=
    fun u hu => (hg.equation u (hJ hu) x v v).mono hJ
  have hcont : ContinuousOn (fun r => (g r).inner x v v) (Icc s t) :=
    fun u hu => (hd u hu).continuousWithinAt
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := fun r => (g r).inner x v v)
    (f' := fun u => -2 * ricciTensor (g u) x v v) (δ := (g s).inner x v v) (K := 2 * K)
    (ε := 0) hcont ?_ le_rfl ?_ t (right_mem_Icc.2 hst)
  · rw [gronwallBound_ε0] at hgr
    simpa only [mul_comm] using hgr
  · intro u hu r hr
    have hu' : HasDerivWithinAt (fun r => (g r).inner x v v) (-2 * ricciTensor (g u) x v v)
        (Ici u) u :=
      (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1))
    simpa only [slope_def_module, smul_eq_mul] using hu'.liminf_right_slope_le hr
  · intro u hu
    have := hK u (Ico_subset_Icc_self hu) v
    linarith

/-! ## (a3): the `g_s`-speed bound for `∇f` -/

/-- **Child (a3-L): `2√τ √(f - c)` is `1`-Lipschitz when `τ|∇f|² ≤ f - c`** (generic; the
inequality version of `ofReal_two_sqrt_sub_le_add_riemannianEDistOf`). For the Riemannian length
distance, no connectedness or completeness.

*Why true.* `F = f - c ≥ τ|∇f|² ≥ 0`; for `ε > 0`, `r_ε = 2√τ √(F + ε)` is smooth with
`|d r_ε(v)| = √τ |g(∇f, v)| / √(F + ε) ≤ √(τ|∇f|²) |v| / √(F + ε) ≤ |v|`, so `r_ε` is
`1`-Lipschitz for `d_g`; let `ε → 0`. -/
def RiemannianSqrtPotentialLipschitzStatement : Prop :=
  ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (g : SmoothRiemannianMetric (𝓡 d) N) (f : N → ℝ),
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f → ∀ τ c : ℝ, 0 < τ →
    (∀ z, τ * g.inner z (gradientFun g f z) (gradientFun g f z) ≤ f z - c) →
    ∀ z w : N, ENNReal.ofReal (2 * Real.sqrt τ * Real.sqrt (f z - c)) ≤
      ENNReal.ofReal (2 * Real.sqrt τ * Real.sqrt (f w - c)) + riemannianEDistOf (I := 𝓡 d) g z w

/-- **(a3-L) `RiemannianSqrtPotentialLipschitzStatement`, proved**: the smoothed functions
`2√τ √(f - c + ε)` have gradient bound `1` (Cauchy–Schwarz and `τ|∇f|² ≤ f - c`), hence are
`1`-Lipschitz for `d_g` (`edist_le_riemannianEDistOf_of_gradientBound_one`); let `ε → 0`. -/
theorem riemannianSqrtPotentialLipschitz : RiemannianSqrtPotentialLipschitzStatement.{u} := by
  intro d N _ _ _ g f hf τ c hτ hE z w
  have hF0 : ∀ x, 0 ≤ f x - c := fun x =>
    (mul_nonneg hτ.le (metric_inner_self_nonneg g x _)).trans (hE x)
  set D := riemannianEDistOf (I := 𝓡 d) g z w
  rcases eq_or_ne D ⊤ with htop | htop
  · rw [htop, add_top]
    exact le_top
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have key : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, D < ENNReal.ofReal r →
      2 * Real.sqrt τ * Real.sqrt (f z - c) ≤
        2 * Real.sqrt τ * Real.sqrt (f w - c) + 2 * Real.sqrt τ * Real.sqrt ε + r := by
    intro ε hε r hr
    have hpos : ∀ x, 0 < f x - c + ε := fun x => by linarith [hF0 x]
    have hφ : ∀ x, HasDerivAt (fun t => 2 * Real.sqrt τ * Real.sqrt (t - c + ε))
        (2 * Real.sqrt τ * (1 / (2 * Real.sqrt (f x - c + ε)))) (f x) := fun x => by
      have hcomp := (Real.hasDerivAt_sqrt (hpos x).ne').comp (f x)
        (((hasDerivAt_id (f x)).sub_const c).add_const ε)
      simpa [Function.comp_def] using hcomp.const_mul (2 * Real.sqrt τ)
    have hφC : ∀ x, ContDiffAt ℝ ∞ (fun t => 2 * Real.sqrt τ * Real.sqrt (t - c + ε)) (f x) :=
      fun x => contDiffAt_const.mul ((Real.contDiffAt_sqrt (hpos x).ne').comp (f x)
        ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const))
    have hr1 : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 1
        (fun x => 2 * Real.sqrt τ * Real.sqrt (f x - c + ε)) := fun x =>
      ((hφC x).contMDiffAt.comp x (hf x)).of_le (by simp)
    have hgrad : RicciFlow.Analysis.Heat.SmoothKernel.GradientBound g
        (fun x => 2 * Real.sqrt τ * Real.sqrt (f x - c + ε)) ((1 : NNReal) : ℝ) := by
      intro x v
      have hs : 0 < Real.sqrt (f x - c + ε) := Real.sqrt_pos.mpr (hpos x)
      rw [← inner_gradientFun g,
        gradientFun_comp g (hφ x).differentiableAt (hf.mdifferentiable (by simp) x),
        (hφ x).deriv, (g.inner x).map_smul]
      change |2 * Real.sqrt τ * (1 / (2 * Real.sqrt (f x - c + ε))) *
        g.inner x (gradientFun g f x) v| ≤ _
      have hcoef : 2 * Real.sqrt τ * (1 / (2 * Real.sqrt (f x - c + ε))) =
          Real.sqrt τ / Real.sqrt (f x - c + ε) := by
        field_simp
      rw [hcoef, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt τ / Real.sqrt (f x - c + ε))]
      have hCS := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := 𝓡 d) g
        x (gradientFun g f x) v
      have hG : Real.sqrt τ * Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤
          Real.sqrt (f x - c + ε) := by
        rw [← Real.sqrt_mul hτ.le]
        exact Real.sqrt_le_sqrt (by linarith [hE x])
      have hS := Real.sqrt_nonneg (g.inner x v v)
      have hGn := Real.sqrt_nonneg (g.inner x (gradientFun g f x) (gradientFun g f x))
      calc Real.sqrt τ / Real.sqrt (f x - c + ε) * |g.inner x (gradientFun g f x) v|
          ≤ Real.sqrt τ / Real.sqrt (f x - c + ε) *
              (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) *
                Real.sqrt (g.inner x v v)) :=
            mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = Real.sqrt τ * Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) *
              Real.sqrt (g.inner x v v) / Real.sqrt (f x - c + ε) := by
            field_simp
        _ ≤ ((1 : NNReal) : ℝ) * Real.sqrt (g.inner x v v) := by
            rw [div_le_iff₀ hs, NNReal.coe_one, one_mul]
            nlinarith
    have h :=
      (RicciFlow.Analysis.Heat.SmoothKernel.edist_le_riemannianEDistOf_of_gradientBound_one
        g hr1 hgrad z w).trans_lt hr
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff'] at h
    have hd := h.1
    rw [Real.dist_eq] at hd
    have h1 : Real.sqrt (f z - c) ≤ Real.sqrt (f z - c + ε) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (f w - c + ε) ≤ Real.sqrt (f w - c) + Real.sqrt ε := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (hF0 w), Real.sq_sqrt hε.le, Real.sqrt_nonneg (f w - c),
        Real.sqrt_nonneg ε]
    have h3 := le_abs_self (2 * Real.sqrt τ * Real.sqrt (f z - c + ε) -
      2 * Real.sqrt τ * Real.sqrt (f w - c + ε))
    have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt τ)
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt τ)
    rw [mul_add] at h2'
    linarith
  have hreal : 2 * Real.sqrt τ * Real.sqrt (f z - c) ≤
      2 * Real.sqrt τ * Real.sqrt (f w - c) + D.toReal := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hr : D < ENNReal.ofReal (D.toReal + η / 2) := by
      calc D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal htop).symm
        _ < ENNReal.ofReal (D.toReal + η / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have h := key ((η / (4 * Real.sqrt τ)) ^ 2) (by positivity) _ hr
    rw [Real.sqrt_sq (by positivity)] at h
    have he : 2 * Real.sqrt τ * (η / (4 * Real.sqrt τ)) = η / 2 := by
      field_simp
      ring
    linarith
  calc ENNReal.ofReal (2 * Real.sqrt τ * Real.sqrt (f z - c))
      ≤ ENNReal.ofReal (2 * Real.sqrt τ * Real.sqrt (f w - c) + D.toReal) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 * Real.sqrt τ * Real.sqrt (f w - c)) + D := by
        rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]

/-- **(a3) over (a3-L)**: the `g_s`-speed bound for `∇f` on the chart ball over the window. -/
theorem thm1569ChartPotentialGradientBound'_of_lipschitz {n Δ : ℕ}
    (hL : RiemannianSqrtPotentialLipschitzStatement.{u}) :
    Thm1569ChartPotentialGradientBoundStatement'.{u} E n Δ := by
  intro _ hn hCS h3Δ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc _hKI _hI _hIn _hcompat
    ρ δ₀ K hρ _hδ₀ _hK0 a b F₀ hb
  have hT : R.times = Iic 0 := hZ.2.1
  have hb0 : 0 < -b := by linarith
  have hsb : 0 < Real.sqrt (-b) := Real.sqrt_pos.2 hb0
  have hS0 : 0 ≤ Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b)) := by positivity
  refine ⟨(Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b))) / Real.sqrt (-b) + 1,
    add_pos_of_nonneg_of_pos (div_nonneg hS0 hsb.le) one_pos, ?_⟩
  intro c p t _hat htb hwin hF _hR s hs q hq
  set S : ℝ := Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b)) with hSdef
  have ht0 : t < 0 := by linarith
  have htI : t ∈ interior c.times := hwin ⟨by linarith [hs.1, hs.2], le_rfl⟩
  have hsI : s ∈ interior c.times := hwin hs
  have hs0 : s < 0 := lt_of_le_of_lt hs.2 ht0
  -- `τ|∇f|² ≤ f - W` at every negative interior chart time
  have hGS := fun (u : ℝ) (hu : u ∈ interior c.times) (hu0 : u < 0) (y : c.Carrier) =>
    thm1569PotentialGradientSqBound' (E := E) lem222ScalarNonneg hn hCS h3Δ Y Z hlim φ R C hZ hWS
      x₀ hx₀ W hCB hsol hsc c u hu hu0 y
  -- time monotonicity `f(q, s) ≤ f(q, t)`
  have hdim : c.dim = n :=
    (lem222_regularChart_dim_and_scalar_nonneg hlim hZ c (interior_subset hsI) hs0 p).1.trans hn
  have hIcc : ∀ u ∈ Icc s t, u ∈ interior c.times := fun u hu =>
    hwin ⟨lt_of_lt_of_le hs.1 hu.1, hu.2⟩
  have hD : ∀ u ∈ Icc s t, ∃ G : ℝ, 0 ≤ G ∧
      HasDerivAt (fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ q) G u := by
    intro u hu
    exact ⟨_, metric_inner_self_nonneg _ _ _, thm1569PotentialTimeDeriv n R hT x₀ hx₀ hsol c hdim
      u (hIcc u hu) (lt_of_le_of_lt hu.2 ht0) q⟩
  have hmono : MonotoneOn (fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ q)
      (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) ?_ ?_ ?_
    · intro u hu
      obtain ⟨G, -, hG⟩ := hD u hu
      exact hG.continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨G, -, hG⟩ := hD u (Ioo_subset_Icc_self hu)
      exact hG.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨G, hG0, hG⟩ := hD u (Ioo_subset_Icc_self hu)
      rw [hG.deriv]
      exact hG0
  have hst : c.chartValue (thm1569Potential R.flow n x₀) s q ≤
      c.chartValue (thm1569Potential R.flow n x₀) t q :=
    hmono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
  rw [c.chartValue_of_mem _ (interior_subset hsI), c.chartValue_of_mem _ (interior_subset htI)]
    at hst
  -- spatial bound at time `t`
  have hftsm := thm1569_potential_slice_contMDiff hT n x₀ c htI (by rw [hx₀]; exact ht0)
  have hL' := hL c.dim c.Carrier (c.metric t) _ hftsm (-t) W (by linarith)
    (fun y => hGS t htI ht0 y) q p
  rw [RicciFlow.Analysis.Heat.SmoothKernel.riemannianEDistOf_comm_local] at hL'
  have hFp := hF (interior_subset htI)
  have hst0 : 0 < Real.sqrt (-t) := Real.sqrt_pos.2 (by linarith)
  have hlt : 2 * Real.sqrt (-t) *
        Real.sqrt (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) <
      2 * Real.sqrt (-t) *
        Real.sqrt (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W)
        + ρ := by
    have h1 := hL'.trans_lt (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hq)
    rw [← ENNReal.ofReal_add (by positivity) hρ.le] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  have hFq0 := (mul_nonneg (by linarith : (0 : ℝ) ≤ -t)
    (metric_inner_self_nonneg _ _ _)).trans (hGS t htI ht0 q)
  have hsqp : Real.sqrt
      (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W) ≤
      Real.sqrt (max (F₀ - W) 0) :=
    Real.sqrt_le_sqrt (le_max_of_le_left (by linarith))
  have hρt : ρ / (2 * Real.sqrt (-t)) ≤ ρ / (2 * Real.sqrt (-b)) :=
    div_le_div_of_nonneg_left hρ.le (by positivity)
      (by gcongr)
  have hsq : Real.sqrt
      (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) ≤ S := by
    have h2 : Real.sqrt
        (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) <
        Real.sqrt
          (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W) +
          ρ / (2 * Real.sqrt (-t)) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hFqS : thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W ≤
      S ^ 2 := by
    rw [← Real.sq_sqrt (sub_nonneg.2 (sub_nonneg.1 hFq0))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  -- the gradient at time `s`
  have hcv : c.chartValue (thm1569Potential R.flow n x₀) s =
      fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩)) := by
    funext y
    exact c.chartValue_of_mem _ (interior_subset hsI) y
  rw [hcv]
  have hGs := hGS s hsI hs0 q
  have hG0 := metric_inner_self_nonneg (c.metric s) q (gradientFun (c.metric s)
    (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
  have hbG : -b * (c.metric s).inner q
      (gradientFun (c.metric s)
        (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
      (gradientFun (c.metric s)
        (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
      ≤ S ^ 2 := by
    have hsb' : -b ≤ -s := by linarith [hs.2]
    nlinarith
  have hV : S ^ 2 / (-b) ≤ (S / Real.sqrt (-b) + 1) ^ 2 := by
    have h : S ^ 2 / (-b) = (S / Real.sqrt (-b)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hb0.le]
    rw [h]
    have : 0 ≤ S / Real.sqrt (-b) := div_nonneg hS0 hsb.le
    nlinarith
  calc _ ≤ S ^ 2 / (-b) := by
        rw [le_div_iff₀ hb0]
        linarith
    _ ≤ _ := hV


/-- **(a3) `Thm1569ChartPotentialGradientBoundStatement'`, proved**. -/
theorem thm1569ChartPotentialGradientBound' {n Δ : ℕ} :
    Thm1569ChartPotentialGradientBoundStatement'.{u} E n Δ :=
  thm1569ChartPotentialGradientBound'_of_lipschitz riemannianSqrtPotentialLipschitz

/-- **(FL-a) over (a1) alone**: (a2) and (a3) are proved here. -/
theorem thm1569SlabRadiusChartBound'_of_ricci {n Δ : ℕ}
    (h1 : Thm1569SlabRadiusChartRicciStatement'.{u} E n Δ) :
    Thm1569SlabRadiusChartBoundStatement'.{u} E n Δ :=
  thm1569SlabRadiusChartBound'_of_children h1 ricciFlowMetricGrowth
    thm1569ChartPotentialGradientBound'

end RicciFlow.Bamler.Structure
