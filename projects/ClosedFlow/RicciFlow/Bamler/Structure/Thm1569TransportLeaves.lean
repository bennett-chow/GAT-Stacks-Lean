/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ReproducedTranslationSplit
import RicciFlow.Analysis.Integration.Measure.CompactFiniteVolumeVariation
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableJoint

/-! # Theorem 15.69, (15.71): the transport leaves (K-W-T) and (K-W-D) split (J719)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof of (15.71), l.5615–5716.

The leaf (K-W-T) of `Thm1569ReproducedTranslationSplit` (J704) is reduced to two children, one
of them generic (no metric flow); the leaf (K-W-D) is proved.

* (K-W-T) `Thm1569ReproducedTransportExistsStatement` over
  - (T-F) `Thm1569PotentialGradientFieldSmoothStatement`: the field `∇_{g_h} f(c(·, h))` is a
    jointly smooth section of the tangent bundle for `h` near `s` (`s < 𝔱(x₀)`);
  - (T-G) `TimeDepTransportExistsStatement` (generic): for a jointly smooth time-dependent field
    `V` and a smooth compactly supported `v` the transport equation `∂_h W = dW(V)`,
    `W(·, s₀) = v`, has a jointly smooth solution near `s₀` with supports in one compact set
    (method of characteristics);
  the pairing `⟨∇f, ∇W⟩ = dW(∇f)` is `inner_gradientFun`.
* (K-W-D) `Thm1569TransportedValueDerivStatement`, proved: the generic (D-G)
  `movingVolumeProductDeriv` (the derivative of `h ↦ ∫ W(h) k(h) dg_h` at a Ricci flow time,
  from `hasDerivAt_integral_riemannianVolume_compact_of_continuous_derivative` with
  `tr ∂_t g = -2R`), the kernel factor `contMDiffOn_chartValue_kernel_chartPoint`
  (`contMDiffOn_regularPartHeatKernel_chartProd`), the chart metric's local smoothness
  (`IsRicciFlowOn.locallySmooth`) and traced equation (`IsRicciFlowOn.traceTimeDerivMetric_eq`).

## Results

* `thm1569ReproducedTransportExists_of_children : Thm1569ReproducedTransportExistsStatement E`.
* `thm1569TransportedValueDeriv : Thm1569TransportedValueDerivStatement E` (no children).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Children -/

/-- **Child (T-F): the gradient field of the potential is jointly smooth near `s`.** For a metric
flow pair whose times are an interval without a least element, a regular chart `c`, and
`s ∈ interior c.times` before `𝔱(x₀)`, the section `(h, p) ↦ ∇_{g_h} f(c(·, h))(p)` of the tangent
bundle, `f = thm1569Potential`, is `C^∞` on `O × M'` for an open `O ∋ s`, `O ⊆ c.times`.

*Why true.* `K(x₀; ·)` is a conjugate heat flow; by chart condition (5) (Bamler II, Theorem
9.12(f)) `(h, p) ↦ K(x₀; c(p, h))` is jointly smooth for `h` in the interior of `c.times` before
`𝔱(x₀)`, and positive (`MetricFlowPair.regularPartHeatKernel_pos`), so `f` is jointly smooth
there; the gradient of a jointly smooth function for the jointly smooth metric family `c.metric`
(`IsRicciFlowOn.locallySmooth`) is a jointly smooth section (coordinates: `g^{ij} ∂_j f`). Est. 60
lines. -/
def Thm1569PotentialGradientFieldSmoothStatement : Prop :=
  ∀ {I₀ : Set ℝ} (P : MetricFlowPair.{u} I₀), P.times.OrdConnected →
    (∀ t ∈ P.times, ∃ s ∈ P.times, s < t) → ∀ (n : ℕ) (x₀ : P.flow.SpaceTime)
    (c : P.flow.RegularChart) (s : ℝ), s ∈ interior c.times → s < x₀.time →
    ∃ O : Set ℝ, IsOpen O ∧ s ∈ O ∧ O ⊆ c.times ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim))
        ((𝓡 c.dim).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))) ∞
        (fun z : ℝ × c.Carrier => (⟨z.2, gradientFun (c.metric z.1)
          (c.chartValue (thm1569Potential P.flow n x₀) z.1) z.2⟩ :
            TangentBundle (𝓡 c.dim) c.Carrier)) (O ×ˢ univ)

/-- **Child (T-G), generic: the transport equation `∂_h W = dW(V)` has a smooth solution with
compactly supported smooth initial value** (method of characteristics).

*Why true.* Let `γ_{p,h}` solve `γ' = -V(σ, γ)`, `γ(h) = p` (jointly smooth local flows of a
time-dependent field: `exists_smooth_timeDependent_localFlow_fd`; uniqueness:
`timeDependent_integralCurve_eqOn`). Cover the compact `supp v` by finitely many flow boxes at
time `s₀`; for `|h - s₀| < δ` the characteristics from `supp v` stay in a compact `L`, and
`W(p, h) = v(γ_{p,h}(s₀))` for `p` in the image of the flow boxes, `0` otherwise, is well
defined (uniqueness), jointly smooth (it vanishes near the boundary of the flow-box image), has
`supp W(·, h) ⊆ L`, and is constant along `σ ↦ (γ(σ), σ)`, i.e. `∂_h W = dW_h(V_h)`. Est. 150
lines. -/
def TimeDepTransportExistsStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (V : ℝ → (x : M) → TangentSpace (𝓡 d) x)
    (O₀ : Set ℝ) (s₀ : ℝ), IsOpen O₀ → s₀ ∈ O₀ →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (O₀ ×ˢ univ) →
    ∀ v : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
    ∃ W : ℝ → M → ℝ, W s₀ = v ∧
      (∃ O : Set ℝ, IsOpen O ∧ s₀ ∈ O ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => W q.1 q.2)
          (O ×ˢ univ)) ∧
      (∃ L : Set M, IsCompact L ∧ ∀ᶠ h in 𝓝 s₀, tsupport (W h) ⊆ L) ∧
      ∀ᶠ h in 𝓝 s₀, ∀ p, HasDerivAt (fun σ => W σ p) (mvfderiv (I := 𝓡 d) (W h) p (V h p)) h

/-- **Statement (D-G), generic: differentiation of `∫ W(h) k(h) dg_h` at a Ricci flow time**
(proved below, `movingVolumeProductDeriv`).
For a locally smooth metric family `g` on `[a, b] ∋ s₀` with `tr_{g}(∂_t g) = -2R` at `s₀`,
jointly smooth `W, k` near `s₀`, supports of `W(·, h)` in one compact set, and `∂_h W(p, s₀) =
A(p)`: `d/dh|_{s₀} ∫ W k dg_h = ∫ ((A - R W) k + W ∂_h k) dg_{s₀}`.

*Why true.* `hasDerivAt_integral_riemannianVolume_compact_of_continuous_derivative` on an open
`J ∋ s₀` inside `(a, b) ∩ O` where the supports lie in `L`, with `f = W k` and
`f' = ∂_h W k + W ∂_h k` (jointly continuous by joint smoothness); the volume term is
`(1/2) tr(∂_t g) W k = -R W k`. Est. 70 lines. -/
def MovingVolumeProductDerivStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (a b s₀ : ℝ), s₀ ∈ Ioo a b →
    MetricFamilyLocallySmoothOn g a b →
    (∀ x, traceTimeDerivMetric (𝓡 d) g s₀ x = -2 * metricScalarAt (g s₀) x) →
    ∀ (W k : ℝ → M → ℝ) (A : M → ℝ) (O : Set ℝ), IsOpen O → s₀ ∈ O →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => W q.1 q.2) (O ×ˢ univ) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => k q.1 q.2) (O ×ˢ univ) →
    (∃ L : Set M, IsCompact L ∧ ∀ᶠ h in 𝓝 s₀, tsupport (W h) ⊆ L) →
    (∀ p, HasDerivAt (fun σ => W σ p) (A p) s₀) →
    deriv (fun h => ∫ p, W h p * k h p ∂riemannianVolumeMeasure (𝓡 d) M (g h)) s₀ =
      ∫ p, ((A p - metricScalarAt (g s₀) p * W s₀ p) * k s₀ p +
          W s₀ p * deriv (fun σ => k σ p) s₀)
        ∂riemannianVolumeMeasure (𝓡 d) M (g s₀)

/-! ## (D-G) and the kernel factor -/

/-- **Leaf (D-G), proved**: `hasDerivAt_integral_riemannianVolume_compact_of_continuous_derivative`
on `J = (a, b) ∩ O ∩ interior {h | supp W(·, h) ⊆ L}` with `f = W k`,
`f' = ∂_h W k + W ∂_h k`; the volume term is `(1/2) tr(∂_t g) W k = -R W k`. -/
theorem movingVolumeProductDeriv : MovingVolumeProductDerivStatement.{u} := by
  intro d M _ _ _ _ _ g a b s₀ hs hgs htr W k A O hO hsO hW hk hL hA
  obtain ⟨L, hLc, hLe⟩ := hL
  have hOo : IsOpen (O ×ˢ (univ : Set M)) := hO.prod isOpen_univ
  have hdiff : ∀ F : ℝ → M → ℝ, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => F q.1 q.2) (O ×ˢ univ) → ∀ r ∈ O, ∀ x,
      HasDerivAt (fun σ => F σ x) (deriv (fun σ => F σ x) r) r := by
    intro F hF r hr x
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun σ => F σ x) r :=
      (hF.contMDiffAt (hOo.mem_nhds ⟨hr, mem_univ x⟩)).comp r
        (contMDiffAt_id.prodMk contMDiffAt_const)
    exact ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)).hasDerivAt
  have hcont : ∀ F : ℝ → M → ℝ, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => F q.1 q.2) (O ×ˢ univ) →
      ContinuousOn (fun q : ℝ × M => deriv (fun σ => F σ q.2) q.1) (O ×ˢ univ) := by
    intro F hF
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
        (fun q : ℝ × M => fderiv ℝ (fun z => F z q.2) q.1) (O ×ˢ univ) := fun q hq =>
      ((hF.contMDiffAt (hOo.mem_nhds hq)).fderiv_fst (m := ∞) (by simp)).contMDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn h1.continuousOn
  let J : Set ℝ := Ioo a b ∩ O ∩ interior {h | tsupport (W h) ⊆ L}
  have hJo : IsOpen J := (isOpen_Ioo.inter hO).inter isOpen_interior
  have hsJ : s₀ ∈ J := ⟨⟨hs, hsO⟩, mem_interior_iff_mem_nhds.2 hLe⟩
  have hJO : J ×ˢ (univ : Set M) ⊆ O ×ˢ univ := prod_mono (fun r hr => hr.1.2) subset_rfl
  have hint := hasDerivAt_integral_riemannianVolume_compact_of_continuous_derivative g hJo
    (hgs.contMDiffOn.mono (prod_mono (fun r hr => Ioo_subset_Icc_self hr.1.1) subset_rfl))
    (fun r x => W r x * k r x)
    (fun r x => deriv (fun σ => W σ x) r * k r x + W r x * deriv (fun σ => k σ x) r)
    ((hW.continuousOn.mul hk.continuousOn).mono hJO)
    ((((hcont W hW).mul hk.continuousOn).add (hW.continuousOn.mul (hcont k hk))).mono hJO)
    (fun r hr x => (hdiff W hW r hr.1.2 x).mul (hdiff k hk r hr.1.2 x))
    hLc (fun r hr x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset hr.2 h), zero_mul])
    hsJ
  rw [hint.deriv]
  congr 1
  funext x
  rw [htr x, (hA x).deriv]
  ring

/-- **The kernel factor `K(x₁; c₀(p, h))` is jointly smooth for `h` before `s₁`**, `x₁ =
c₁(p₁, s₁)` a regular point at a negative time (`contMDiffOn_regularPartHeatKernel_chartProd`,
first variable frozen at `(s₁, p₁)`). -/
theorem contMDiffOn_chartValue_kernel_chartPoint {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hRt : R.times = Iic 0) (c₁ c₀ : R.flow.RegularChart) {s₁ : ℝ}
    (h₁ : s₁ ∈ interior c₁.times) (hs₁0 : s₁ < 0) (p₁ : c₁.Carrier) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × c₀.Carrier => c₀.chartValue (R.flow.regularPartHeatKernel
        (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) z.1 z.2)
      ((interior c₀.times ∩ Iio s₁) ×ˢ univ) := by
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hj := contMDiffOn_regularPartHeatKernel_chartProd hRo hRl c₁ c₀ h0
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))
      ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
      (fun z : ℝ × c₀.Carrier => ((s₁, p₁), z)) :=
    contMDiff_const.prodMk contMDiff_id
  refine (hj.comp hι.contMDiffOn ?_).congr ?_
  · rintro ⟨t, p⟩ ⟨⟨ht, hts⟩, -⟩
    exact ⟨hO₁, ⟨interior_subset ht, mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.1 ht)⟩, hts, hs₁0⟩
  · rintro ⟨t, p⟩ -
    simp only [Function.comp_apply, c₁.chartValue_of_mem _ (interior_subset h₁)]

/-! ## Glue -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(K-W-T) over (T-F) and (T-G).** The transport field is `V_h = ∇_{g_h} f(c₀(·, h))`; on
chart times `⟨∇f, ∇W⟩_{g_h} = dW_h(∇f)` (`inner_gradientFun`), and `f(c₀(·, h))` is the chart
value of `f` at `h` (`chartValue_of_mem`). -/
theorem thm1569ReproducedTransportExists_of_children
    (hF : Thm1569PotentialGradientFieldSmoothStatement.{u})
    (hG : TimeDepTransportExistsStatement.{u}) :
    Thm1569ReproducedTransportExistsStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₀ s₀ h₀ hs₀x v hv hvc
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  obtain ⟨O₀, hO₀, hsO₀, -, hV⟩ := hF R hRo hRl (Module.finrank ℝ E) x₀ c₀ s₀ h₀ hs₀x
  obtain ⟨Wt, h1, h2, h3, h4⟩ := hG c₀.dim c₀.Carrier
    (fun h p => gradientFun (c₀.metric h)
      (c₀.chartValue (thm1569Potential R.flow (Module.finrank ℝ E) x₀) h) p)
    O₀ s₀ hO₀ hsO₀ hV v hv hvc
  refine ⟨Wt, h1, h2, h3, ?_⟩
  filter_upwards [h4] with h hh hmem p
  have hf : (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
      (c₀.toSpaceTime (q, ⟨h, hmem⟩))) =
      c₀.chartValue (thm1569Potential R.flow (Module.finrank ℝ E) x₀) h :=
    funext fun q => (c₀.chartValue_of_mem _ hmem q).symm
  rw [hf, (c₀.metric h).symm, inner_gradientFun]
  exact hh p

/-- **(K-W-D) over (D-G), proved.** The chart metric is locally smooth on a slab `[a, b]`
around `s₀` (`IsRicciFlowOn.locallySmooth`) with `tr(∂_t g) = -2R` at `s₀`
(`IsRicciFlowOn.traceTimeDerivMetric_eq`); the kernel factor is jointly smooth before `s₁`
(`contMDiffOn_chartValue_kernel_chartPoint`); `∂_h W(·, s₀) = ⟨∇f, ∇v⟩` by the transport law
at `h = s₀` and `W(·, s₀) = v`. -/
theorem thm1569TransportedValueDeriv : Thm1569TransportedValueDerivStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    Wt hWt
  obtain ⟨hW0, ⟨O₁, hO₁, hsO₁, hWs⟩, hL, hder⟩ := hWt
  have hRt : R.times = Iic 0 := hZ.2.1
  have hs₁0 : s₁ < 0 := hx₀ ▸ h1x
  have hk := contMDiffOn_chartValue_kernel_chartPoint hRt c₁ c₀ h₁ hs₁0 p₁
  obtain ⟨a, b, -, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp h₀)
  have hs : s₀ ∈ Ioo a b := Icc_mem_nhds_iff.1 hnhds
  have hab : a ≤ b := (hs.1.trans hs.2).le
  have hgs : MetricFamilyLocallySmoothOn c₀.metric a b :=
    c₀.isRicciFlowOn.locallySmooth a (hsub (left_mem_Icc.2 hab)) b
      (hsub (right_mem_Icc.2 hab)) hab
  have hA : ∀ p, HasDerivAt (fun σ => Wt σ p)
      ((c₀.metric s₀).inner p
        (gradientFun (c₀.metric s₀) (fun q => thm1569Potential R.flow
          (Module.finrank ℝ E) x₀ (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p)
        (gradientFun (c₀.metric s₀) v p)) s₀ := fun p => by
    have := hder.self_of_nhds (interior_subset h₀) p
    rwa [hW0] at this
  have hmain := movingVolumeProductDeriv c₀.dim c₀.Carrier c₀.metric a b s₀ hs hgs
    (fun x => c₀.isRicciFlowOn.traceTimeDerivMetric_eq h₀ x) Wt
    (fun h p => c₀.chartValue (R.flow.regularPartHeatKernel
      (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) h p) _
    (O₁ ∩ (interior c₀.times ∩ Iio s₁)) (hO₁.inter (isOpen_interior.inter isOpen_Iio))
    ⟨hsO₁, h₀, h01⟩ (hWs.mono (prod_mono inter_subset_left subset_rfl))
    (hk.mono (prod_mono inter_subset_right subset_rfl)) hL hA
  rw [hW0] at hmain
  exact hmain

end RicciFlow.Bamler.Structure
