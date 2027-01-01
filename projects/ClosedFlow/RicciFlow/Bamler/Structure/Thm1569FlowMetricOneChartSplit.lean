/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMetricLocalSplit

/-! # (E1-b-i-1) one-chart metric scaling of the soliton flow (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). The frozen child (E1-b-i-1) `Thm1569FlowMetricOneChartStatement`
(`Thm1569FlowMetricLocalSplit.lean`) is closed here (`thm1569FlowMetricOneChart_of_scaling`,
`thm1569FlowMetricOneChart_of_deriv`) over one named chart-free child:

* (A-i) `Thm1569FlowMetricDerivStatement`: on a manifold with a Ricci flow `g_s` on an open
  `J ⊆ (-∞, 0)` and a jointly smooth `F` with `Ric + ∇²F = g/(2(-s))` (the chart form of
  (15.70) with `τ = -s`), for any jointly smooth local flow `Φ` of `X_s = -∇F_s`, the quantity
  `u(r) = g_{s+r}(dΦ_r w, dΦ_r w)` solves `u' = u / (s + r)`.

Proved here, with no open children:

* (iii) `thm1569_scalar_ode`: `u' = u/(s + r)`, `s + r < 0` on `(-ε, ε)` give
  `u t = ((s + t)/s) u 0` (`u/(s + r)` has derivative `0`);
* (A) `thm1569FlowMetricScaling_of_deriv`: (A-i) and (iii), with `dΦ_0 = id` (`Φ(·, 0) = id` on
  the open `W`), give `g_{s+t}(dΦ_t w, dΦ_t w) = ((s + t)/s) g_s(w, w)`;
* (B) the glue `thm1569FlowMetricOneChart_of_scaling`: J291's `thm1569FlowC1Local` with
  `c₁ = c₂ = c` (no chart transitions), `Ψ = Φ((a, ·), b - a)`, and (A) at `t = b - a`.

Corollary: `hmass′` (Theorem 15.69 backward cutoff mass) over (A-i) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(A-i) the metric ODE along the soliton flow** (TeX l.5722–5724 with (15.70), TeX l.5585).
Let `g_s` be a Ricci flow on an open `J ⊆ (-∞, 0)` of a manifold `M`, `F` jointly smooth on
`J × M` with `Ric(g_s) + ∇²_{g_s} F_s = g_s / (2(-s))` for `s ∈ J`, and `Φ` a jointly smooth local
flow of `X_s = -∇_{g_s} F_s` on `W × (-ε, ε)` (the output of
`exists_smooth_timeDependent_localFlow_fd`). For `(s, y) ∈ W`, `w ∈ T_y M` and `|t| < ε`, the
function `u(r) = g_{s+r}(dΦ_r w, dΦ_r w)`, `dΦ_r = d_y Φ((s, ·), r)`, has derivative
`u(t) / (s + t)` at `t`.

*Why true.* `V_r = dΦ_r w` solves the variational equation `V' = DX_{s+r} V`, so
`u'(r) = (∂_s g + L_X g)_{s+r}(V_r, V_r)`; `∂_s g = -2 Ric` (`IsRicciFlowOn.equation`, `ricciTensor
= metricRicciAt`, `metricRicciAt_apply_eq_ricciTensor`) and `L_{-∇F} g = -2∇²F`, so
`u' = -2(Ric + ∇²F)(V, V) = -2 g(V, V)/(2(-(s + r))) = u/(s + r)`. The scalar is chart-free
(both `mfderiv` and `inner` read the vector in the chart at `Φ_r y`). Est. 150–250 lines; split
into the variational equation (~80, `HasFDerivAt` of the jointly smooth `Φ` in the space slot,
symmetry of second derivatives) and the coordinate identity `∂_s g_{ij} + X^k ∂_k g_{ij} +
g_{kj} ∂_i X^k + g_{ik} ∂_j X^k = g_{ij}/s` (~100). -/
def Thm1569FlowMetricDerivStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (J : Set ℝ) (F : ℝ → M → ℝ),
    IsOpen J → J ⊆ Iio 0 → RicciFlow.Geometry.IsRicciFlowOn g J →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2) (J ×ˢ univ) →
    (∀ s ∈ J, ∀ p : M, metricRicciAt (g s) p + hessTensorAt (g s) (F s) p -
        (1 / (2 * -s)) • metricTensor0S (g s) p = 0) →
    ∀ (W : Set (ℝ × M)) (ε : ℝ) (Φ : ℝ × M → ℝ → M), IsOpen W →
    (∀ z ∈ W, Φ z 0 = z.2) →
    (∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (z.1 + t, Φ z t) ∈ J ×ˢ (univ : Set M) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ z) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g (z.1 + t)) (F (z.1 + t)) (Φ z t)))) →
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun v : (ℝ × M) × ℝ => Φ v.1 v.2) (W ×ˢ Ioo (-ε) ε) →
    ∀ (s : ℝ) (y : M), (s, y) ∈ W → ∀ (w : TangentSpace (𝓡 d) y), ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (fun r => (g (s + r)).inner (Φ (s, y) r)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) y w)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) y w))
        ((g (s + t)).inner (Φ (s, y) t) (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w) / (s + t)) t

/-- **(A) metric scaling along the soliton flow**: in the setting of (A-i),
`g_{s+t}(dΦ_t w, dΦ_t w) = ((s + t)/s) g_s(w, w)`. Proved from (A-i) below
(`thm1569FlowMetricScaling_of_deriv`). -/
def Thm1569FlowMetricScalingStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (J : Set ℝ) (F : ℝ → M → ℝ),
    IsOpen J → J ⊆ Iio 0 → RicciFlow.Geometry.IsRicciFlowOn g J →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2) (J ×ˢ univ) →
    (∀ s ∈ J, ∀ p : M, metricRicciAt (g s) p + hessTensorAt (g s) (F s) p -
        (1 / (2 * -s)) • metricTensor0S (g s) p = 0) →
    ∀ (W : Set (ℝ × M)) (ε : ℝ) (Φ : ℝ × M → ℝ → M), IsOpen W →
    (∀ z ∈ W, Φ z 0 = z.2) →
    (∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (z.1 + t, Φ z t) ∈ J ×ˢ (univ : Set M) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ z) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g (z.1 + t)) (F (z.1 + t)) (Φ z t)))) →
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun v : (ℝ × M) × ℝ => Φ v.1 v.2) (W ×ˢ Ioo (-ε) ε) →
    ∀ (s : ℝ) (y : M), (s, y) ∈ W → ∀ (w : TangentSpace (𝓡 d) y), ∀ t ∈ Ioo (-ε) ε,
      (g (s + t)).inner (Φ (s, y) t) (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w) =
        (s + t) / s * (g s).inner y w w

/-- **(iii) the scalar ODE `u' = u/(s + r)`.** If `s + r < 0` and `u' = u/(s + r)` on `(-ε, ε)`,
then `u t = ((s + t)/s) u 0` there: `u/(s + r)` has derivative `0` on the interval. -/
theorem thm1569_scalar_ode {u : ℝ → ℝ} {s ε t : ℝ} (hneg : ∀ r ∈ Ioo (-ε) ε, s + r < 0)
    (hu : ∀ r ∈ Ioo (-ε) ε, HasDerivAt u (u r / (s + r)) r) (ht : t ∈ Ioo (-ε) ε) :
    u t = (s + t) / s * u 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hs : s ≠ 0 := by
    have h := hneg 0 h0
    rw [add_zero] at h
    exact h.ne
  have hv : ∀ r ∈ Ioo (-ε) ε, HasDerivAt (fun r => u r / (s + r)) 0 r := by
    intro r hr
    have hne : s + r ≠ 0 := (hneg r hr).ne
    have h1 : HasDerivAt (fun r => s + r) 1 r := (hasDerivAt_id r).const_add s
    convert (hu r hr).div h1 hne using 1
    field_simp
    ring
  have hc : u t / (s + t) = u 0 / (s + 0) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hv r hr).deriv) ht h0
  have hst : s + t ≠ 0 := (hneg t ht).ne
  rw [add_zero] at hc
  field_simp at hc ⊢
  linarith

/-- **(A) over (A-i)**: (iii) along `r ↦ g_{s+r}(dΦ_r w, dΦ_r w)`, and `dΦ_0 = id` since
`Φ((s, ·), 0) = id` near `y` (`W` open). -/
theorem thm1569FlowMetricScaling_of_deriv (hD : Thm1569FlowMetricDerivStatement.{u}) :
    Thm1569FlowMetricScalingStatement.{u} := by
  intro d M _ _ _ _ _ g J F hJo hJ0 hRF hF hsol W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht
  have hD' := hD d M g J F hJo hJ0 hRF hF hsol W ε Φ hWo hΦ0 hΦ hΦs s y hy w
  have hneg : ∀ r ∈ Ioo (-ε) ε, s + r < 0 := fun r hr => hJ0 (hΦ (s, y) hy r hr).1.1
  rw [thm1569_scalar_ode hneg hD' ht]
  congr 1
  have hev : (fun q => Φ (s, q) 0) =ᶠ[𝓝 y] id := by
    have hW : ∀ᶠ q in 𝓝 y, (s, q) ∈ W :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hWo.mem_nhds hy)
    filter_upwards [hW] with q hq using hΦ0 (s, q) hq
  have hmf : mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) 0) y = mfderiv (𝓡 d) (𝓡 d) id y :=
    hev.mfderiv_eq
  rw [add_zero]
  -- dependent tangent spaces: generalize the base point `Φ (s, y) 0 = y`
  have key : ∀ x : M, x = y → ∀ L : TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) x,
      HEq L (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 d) y)) →
      (g s).inner x (L w) (L w) = (g s).inner y w w := by
    rintro x rfl L hL
    obtain rfl := eq_of_heq hL
    rfl
  exact key _ (hΦ0 (s, y) hy) _ (by rw [hmf, mfderiv_id]; exact HEq.rfl)

/-- **(B) (E1-b-i-1) over (A)**: J291's construction (`thm1569FlowC1Local`) with `c₁ = c₂ = c`,
so no chart transitions: `Ψ = Φ((a, ·), b - a)` on `O = {q | (a, q) ∈ W}`, and (A) at
`t = b - a` with (15.70) read in `c` on the window (`Thm1569SolitonEq`, `𝔱(x₀) = 0`). -/
theorem thm1569FlowMetricOneChart_of_scaling (hA : Thm1569FlowMetricScalingStatement.{u}) :
    Thm1569FlowMetricOneChartStatement.{u} := by
  classical
  intro R hT n x₀ hx₀ hsol hcompat J β hJo hJ0 hfl σ hσJ
  have hσ0 : σ < 0 := hJ0 hσJ
  obtain ⟨hβt, hβr, -⟩ := hfl σ hσJ
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hβr
  have hxσ : (t : ℝ) = σ := by rw [← hβt, ← hp]; rfl
  have hcn : c.times ∈ 𝓝 σ := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← hβt]
    exact hcN
  have hint : σ ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
  obtain ⟨a₀, b₀, ha₀, hb₀, hab, hsm, hF⟩ := thm1569_chartWindow hT n hx₀ c hint hσ0
  set V : ℝ → (q : c.Carrier) → TangentSpace (𝓡 c.dim) q := fun τ q =>
    -gradientFun (c.metric τ) (c.chartValue (thm1569Potential R.flow n x₀) τ) q with hV
  have hVs := thm1569_negGradient_contMDiffOn hsm hF
  obtain ⟨W, hWo, hzW, ε, hε, Φ, hΦ0, hΦ, hΦs⟩ :=
    exists_smooth_timeDependent_localFlow_fd (V := V) (isOpen_Ioo.prod isOpen_univ) hVs
      (z₀ := ((t : ℝ), p)) ⟨⟨by rw [hxσ]; exact ha₀, by rw [hxσ]; exact hb₀⟩, mem_univ _⟩
  -- (15.70) read in the chart on the window
  have hsolc : ∀ s ∈ Ioo a₀ b₀, ∀ q : c.Carrier,
      metricRicciAt (c.metric s) q +
          hessTensorAt (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q -
        (1 / (2 * -s)) • metricTensor0S (c.metric s) q = 0 := by
    intro s hs q
    have hso : s ∈ c.openTimes := thm1569_mem_openTimes (hab hs).1
    have h := hsol c s hso (by rw [hx₀]; exact (hab hs).2) q
    rw [hx₀, zero_sub] at h
    have hfun : c.chartValue (thm1569Potential R.flow n x₀) s =
        fun q' => thm1569Potential R.flow n x₀ (c.toSpaceTime (q', ⟨s, hso.1⟩)) :=
      funext fun q' => c.chartValue_of_mem _ hso.1 q'
    rw [hfun]
    exact h
  have hscale := hA c.dim c.Carrier c.metric (Ioo a₀ b₀)
    (c.chartValue (thm1569Potential R.flow n x₀)) isOpen_Ioo (fun s hs => (hab hs).2)
    (c.isRicciFlowOn.mono fun s hs => interior_subset (hab hs).1) hF hsolc W ε Φ hWo hΦ0 hΦ hΦs
  have : Nonempty (c.Carrier × c.times) := ⟨(p, t)⟩
  set H := c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime with hH
  set sw : c.Carrier × c.times → ℝ × c.Carrier := fun w => ((w.2 : ℝ), w.1) with hsw
  have hswc : Continuous sw := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  set U := H.target ∩ H.symm ⁻¹' (sw ⁻¹' W) with hU
  have hUo : IsOpen U := H.isOpen_inter_preimage_symm (hWo.preimage hswc)
  have htgt : ∀ x' ∈ U, x' ∈ range c.toSpaceTime := fun x' hx' => by
    have h := hx'.1
    rwa [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  have hinv : ∀ x' ∈ U, c.toSpaceTime (H.symm x') = x' := fun x' hx' =>
    c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c.toSpaceTime (htgt x' hx')
  have hxU : β σ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨_, hp⟩
    · change sw (H.symm (β σ)) ∈ W
      rw [← hp, hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hzW
  have hβc := thm1569IsFlowLine_continuousAt hT hfl hσJ hσ0
  have hev : ∀ᶠ τ in 𝓝 σ, β τ ∈ U ∧ τ ∈ J ∧ τ ∈ Ioo a₀ b₀ := by
    filter_upwards [hβc.preimage_mem_nhds (hUo.mem_nhds hxU), hJo.mem_nhds hσJ,
      isOpen_Ioo.mem_nhds ⟨ha₀, hb₀⟩] with τ h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c, min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  intro a b ha hb
  have ha' := abs_lt.1 ha
  have hb' := abs_lt.1 hb
  have hm1 := min_le_left δ₁ (ε / 2)
  have hm2 := min_le_right δ₁ (ε / 2)
  have hin : ∀ τ ∈ uIcc a b, β τ ∈ U ∧ τ ∈ J ∧ τ ∈ Ioo a₀ b₀ := by
    intro τ hτ
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
    · rw [uIcc_of_ge h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
  obtain ⟨haU, haJ, haw⟩ := hin a left_mem_uIcc
  obtain ⟨-, hbJ, hbw⟩ := hin b right_mem_uIcc
  have hac : a ∈ c.openTimes := thm1569_mem_openTimes (hab haw).1
  have hbc : b ∈ c.openTimes := thm1569_mem_openTimes (hab hbw).1
  have hbaε : b - a ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  -- the chart point of `β a`
  set w := H.symm (β a) with hw
  have hwa : c.toSpaceTime w = β a := hinv _ haU
  have hwt : (w.2 : ℝ) = a := by
    rw [← (hfl a haJ).1, ← hwa]; rfl
  have hw2 : w.2 = ⟨a, hac.1⟩ := Subtype.ext hwt
  have hpa : c.toSpaceTime (w.1, ⟨a, hac.1⟩) = β a := by rw [← hw2]; exact hwa
  have hzaW : (a, w.1) ∈ W := by
    have h : ((w.2 : ℝ), w.1) ∈ W := haU.2
    rwa [hwt] at h
  -- the times reached by the chart flow from time `a`
  have hIv : ∀ y : c.Carrier, (a, y) ∈ W → ∀ τ ∈ Ioo (a - ε) (a + ε),
      τ - a ∈ Ioo (-ε) ε ∧ τ ∈ interior c.times ∩ Iio 0 := by
    intro y hy τ hτ
    have h1 : τ - a ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨h1, hab ?_⟩
    have h2 : a + (τ - a) ∈ Ioo a₀ b₀ := ((hΦ (a, y) hy _ h1).1).1
    rwa [add_sub_cancel] at h2
  let γf : c.Carrier → ℝ → R.flow.SpaceTime := fun y τ =>
    if h : τ ∈ c.times then c.toSpaceTime (Φ (a, y) (τ - a), ⟨τ, h⟩) else β τ
  have hγf : ∀ y τ (h : τ ∈ c.times), γf y τ = c.toSpaceTime (Φ (a, y) (τ - a), ⟨τ, h⟩) :=
    fun y τ h => dite_eq_left h
  have hline : ∀ y : c.Carrier, (a, y) ∈ W →
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) (γf y) (Ioo (a - ε) (a + ε)) := by
    intro y hy
    refine thm1569_isFlowLine_of_chart hT hx₀ hcompat c isOpen_Ioo
      (fun τ hτ => (hIv y hy τ hτ).2) (β := fun τ => Φ (a, y) (τ - a)) ?_
      (fun τ _ h => hγf y τ h)
    intro τ hτ
    obtain ⟨h1, -⟩ := hIv y hy τ hτ
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) (Φ (a, y)) (τ - a)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (a + (τ - a)) (Φ (a, y) (τ - a)))) :=
      (hΦ (a, y) hy _ h1).2
    rw [add_sub_cancel] at hd
    have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - a) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasDerivAt_id' τ).sub_const a).hasFDerivAt
    refine (hd.comp τ hs).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    change (r * 1) • V τ (Φ (a, y) (τ - a)) = r • V τ (Φ (a, y) (τ - a))
    rw [mul_one]
  -- the chart flow line through `β a` follows `β` up to time `b`
  have hsubK : uIcc a b ⊆ Ioo (a - ε) (a + ε) ∩ J := by
    intro τ hτ
    refine ⟨?_, (hin τ hτ).2.1⟩
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
    · rw [uIcc_of_ge h] at hτ; constructor <;> linarith [hτ.1, hτ.2]
  have hγa : γf w.1 a = β a := by
    rw [hγf w.1 a hac.1, sub_self, hΦ0 _ hzaW]; exact hpa
  have hEq : EqOn (γf w.1) β (uIcc a b) :=
    thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter hJo) (fun τ hτ => hJ0 hτ.2)
      ((hline w.1 hzaW).mono inter_subset_left) (hfl.mono inter_subset_right)
      isPreconnected_uIcc hsubK (σ₀ := a) left_mem_uIcc hγa
  have hpbβ : c.toSpaceTime (Φ (a, w.1) (b - a), ⟨b, hbc.1⟩) = β b := by
    rw [← hEq right_mem_uIcc, hγf w.1 b hbc.1]
  refine ⟨hac, hbc, w.1, Φ (a, w.1) (b - a), hpa, hpbβ, ?_⟩
  -- the one-chart map `Ψ = Φ((a, ·), b - a)` on `O = {q | (a, q) ∈ W}`
  set O : Set c.Carrier := (fun q => (a, q)) ⁻¹' W with hO
  have hOo : IsOpen O := hWo.preimage (continuous_const.prodMk continuous_id)
  refine ⟨O, fun q => Φ (a, q) (b - a), hOo, hzaW, rfl, ?_, fun q hq => ?_, fun v => ?_⟩
  · have hh : ContMDiffOn (𝓡 c.dim) ((𝓘(ℝ, ℝ).prod (𝓡 c.dim)).prod 𝓘(ℝ, ℝ)) ∞
        (fun q => ((a, q), b - a)) O :=
      (contMDiffOn_const.prodMk contMDiffOn_id).prodMk contMDiffOn_const
    exact (hΦs.comp hh fun q (hq : q ∈ O) => ⟨hq, hbaε⟩).of_le (by simp)
  · refine ⟨a - ε, a + ε, γf q, fun τ hτ => (hsubK hτ).1,
      fun τ hτ => (hIv _ hq τ hτ).2.2, ?_, ?_, hline _ hq⟩
    · rw [hγf _ a hac.1, sub_self, hΦ0 _ hq]
    · rw [hγf _ b hbc.1]
  · have h := hscale a w.1 hzaW v (b - a) hbaε
    rw [add_sub_cancel] at h
    exact h

/-- **(E1-b-i-1) over (A-i)**: (B) with (A) from `thm1569FlowMetricScaling_of_deriv`. -/
theorem thm1569FlowMetricOneChart_of_deriv (hD : Thm1569FlowMetricDerivStatement.{u}) :
    Thm1569FlowMetricOneChartStatement.{u} :=
  thm1569FlowMetricOneChart_of_scaling (thm1569FlowMetricScaling_of_deriv hD)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`hmass′` (Theorem 15.69 backward cutoff mass) over (A-i) alone**:
`thm1569BackwardCutoffMass'_of_oneChart` with (E1-b-i-1) from
`thm1569FlowMetricOneChart_of_deriv`. -/
theorem thm1569BackwardCutoffMass'_of_flowMetricDeriv {n Δ : ℕ}
    (hD : Thm1569FlowMetricDerivStatement.{u}) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_oneChart (E := E) (thm1569FlowMetricOneChart_of_deriv hD)

end RicciFlow.Bamler.Structure
