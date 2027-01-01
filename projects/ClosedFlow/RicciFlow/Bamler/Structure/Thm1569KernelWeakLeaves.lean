/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569KernelWeakLeftSplit
import RicciFlow.Bamler.Structure.Thm1569KernelClassicalLeaves
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives

/-! # Theorem 15.69, (15.71): the leaves (K-W-a) and (K-W-R)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof of (15.71), display l.5710–5722 (J712).

## (K-W-a) `Thm1569KernelWeakLeftUnderIntegralStatement` (first line of the display)

Write `U = thm1569ReproducedValue … v`, `x₁ = c₁(p₁, s₁)`, `K_p = K(·; c₀(p, s₀))`.

* Time part, proved here: `hasDerivAt_chartValue_thm1569ReproducedValue`,
  `∂_σ U(c₁(p₁, σ))|_{s₁} = ∫ v(p) ∂_σ K_p(c₁(p₁, σ))|_{s₁} dg_{s₀}(p)` (joint smoothness of `K`,
  `contMDiffOn_regularPartHeatKernel_chartProd`, and `hasDerivAt_integral_mul_compact_support`).
* Gradient part, child `Thm1569ReproducedGradientStatement`: for a fixed tangent vector `X` at
  `p₁`, `⟨X, ∇U(c₁(·, s₁))⟩(p₁) = ∫ v(p) ⟨X, ∇K_p(c₁(·, s₁))⟩(p₁) dg_{s₀}(p)`, with the integrand
  integrable.
* Glue, proved: `thm1569KernelWeakLeftUnderIntegral_of_gradient` (`X = ∇f(p₁)`).

## (K-W-R) `Thm1569KernelWeakRightStatement` (last four lines of the display)

With `f` the potential on the slice `c₀(·, s₀)`, `τ₀ = 𝔱(x₀) - s₀`, `K = K(x₁; c₀(·, s₀))`, the
conjugate heat equation `∂_σ K = -(ΔK - RK)` (`hasDerivAt_chartValue_kernel_right_eq`) and the
trace `R + Δf = n/(2τ₀)` of (15.70) give pointwise
`v (τ₀ (∂_σ K - ∇f·∇K) - (n/2) K) = -τ₀ v (ΔK + ∇f·∇K + Δf K)`, and the drift Green identity
`∫ v (ΔK + ∇f·∇K + Δf K) = ∫ (Δv - ∇f·∇v) K` finishes. Children:

* `Thm1569PotentialTraceStatement` (trace of (15.70), first line; needs `dim c = dim E`);
* `Thm1569PotentialSliceSmoothStatement` (`f` is smooth on the slice), proved here
  (`thm1569PotentialSliceSmooth`, from J713's `contMDiff_thm1569Potential_slice`);
* `SliceDriftGreenStatement` (generic: Green's identities and `div(K ∇f) = ∇K·∇f + K Δf`).

Glue, proved: `thm1569KernelWeakRight_of_children`, and `thm1569KernelWeakRight_of_trace_green`
over the two open children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Generic

variable {I : Set ℝ}

/-- **The time derivative of `U(c₁(p₁, σ))` passes under the integral** (TeX l.5710–5711):
`∂_σ U(c₁(p₁, σ))|_{s₁} = ∫ v(p) ∂_σ K(c₁(p₁, σ); c₀(p, s₀))|_{s₁} dg_{s₀}(p)` for `s₀ < s₁ < T`,
`T ∈ I`. -/
theorem hasDerivAt_chartValue_thm1569ReproducedValue {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (c₁ c₀ : F.RegularChart)
    {s₁ s₀ T : ℝ} (h₁ : s₁ ∈ interior c₁.times) (h₀ : s₀ ∈ interior c₀.times) (hT : T ∈ I)
    (hs₁T : s₁ < T) (h01 : s₀ < s₁) (p₁ : c₁.Carrier) {v : c₀.Carrier → ℝ}
    (hv : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v) :
    HasDerivAt (fun σ => c₁.chartValue
        (thm1569ReproducedValue F c₀ (interior_subset h₀) v) σ p₁)
      (∫ p, v p * deriv (fun σ => c₁.chartValue (fun x =>
          F.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁
        ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) s₁ := by
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₀.dim))
    c₀.Carrier
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  let V : Set ℝ := {σ | σ ∈ c₁.openTimes ∧ σ < T} ∩ Ioi s₀
  have hV : IsOpen V := (isOpen_openTimes_inter_Iio hI hIl c₁ T hT).inter isOpen_Ioi
  have hsV : s₁ ∈ V := ⟨⟨hO₁, hs₁T⟩, h01⟩
  let G : ℝ × c₀.Carrier → ℝ := fun q => c₁.chartValue (fun x =>
    F.regularPartHeatKernel x (c₀.toSpaceTime (q.2, ⟨s₀, interior_subset h₀⟩))) q.1 p₁
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ G (V ×ˢ univ) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl c₁ c₀ hT
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : ℝ × c₀.Carrier => ((q.1, p₁), (s₀, q.2))) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk (contMDiff_const.prodMk contMDiff_snd)
    refine (hj.comp hι.contMDiffOn ?_).congr ?_
    · rintro ⟨σ, p⟩ ⟨⟨⟨hσ, hσT⟩, hσ0⟩, -⟩
      exact ⟨hσ, hO₀, hσ0, hσT⟩
    · rintro ⟨σ, p⟩ -
      simp only [Function.comp_apply, G, c₀.chartValue_of_mem _ (interior_subset h₀)]
  have hd := RicciFlow.Analysis.Integration.hasDerivAt_integral_mul_compact_support hV
    (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) G hG v hv.continuous hvc hsV
  convert hd using 1
  funext σ
  by_cases hσ : σ ∈ c₁.times
  · simp only [G, c₁.chartValue_of_mem _ hσ, thm1569ReproducedValue]
  · simp [G, Bamler.MetricFlow.RegularChart.chartValue, hσ]

end Generic

/-! ## (K-W-a): the gradient child and the glue -/

/-- **Child (K-W-a2): the first-variable differential passes under the integral** (TeX
l.5710–5711). For a metric flow with `I` order-connected and unbounded below, regular charts
`c₁`, `c₀`, interior chart times `s₀ < s₁ < T ∈ I`, `p₁ ∈ c₁`, a tangent vector `X` at `p₁` and a
compactly supported smooth `v` on the carrier of `c₀`: the function
`p ↦ v(p) ⟨X, ∇_q K(c₁(q, s₁); c₀(p, s₀))|_{p₁}⟩_{g_{s₁}}` is integrable for `dg_{s₀}`, and its
integral is `⟨X, ∇_q U(c₁(q, s₁))|_{p₁}⟩_{g_{s₁}}` with `U = thm1569ReproducedValue … v`.

*Why true:* `(q, p) ↦ K(c₁(q, s₁); c₀(p, s₀))` is smooth on `carrier₁ × carrier₀`
(`contMDiffOn_regularPartHeatKernel_chartProd`, `s₀ < s₁ < T`), so in the chart of `c₁` at `p₁`
the differential in `q` passes under `∫ v(p) · dg_{s₀}(p)`
(`hasFDerivAt_integral_smul_compact_support` on the chart target) and is continuous in `p`;
`⟨X, ∇h⟩ = dh(X)` (`inner_gradientFun`) is the evaluation at `X`, a continuous linear map,
which commutes with the Bochner integral. Est. 80–120 lines. -/
def Thm1569ReproducedGradientStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ T : ℝ) (h₁ : s₁ ∈ interior c₁.times)
      (h₀ : s₀ ∈ interior c₀.times), T ∈ I → s₁ < T → s₀ < s₁ →
      ∀ (p₁ : c₁.Carrier) (X : TangentSpace (𝓡 c₁.dim) p₁) (v : c₀.Carrier → ℝ),
        ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
        Integrable (fun p => v p * (c₁.metric s₁).inner p₁ X
            (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
              (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) p₁))
          (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) ∧
        (c₁.metric s₁).inner p₁ X
            (gradientFun (c₁.metric s₁) (fun q => thm1569ReproducedValue F c₀
              (interior_subset h₀) v (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁) =
          ∫ p, v p * (c₁.metric s₁).inner p₁ X
              (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
                (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
                (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) p₁)
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(K-W-a) over the gradient child** (TeX l.5710–5711): the time part is
`hasDerivAt_chartValue_thm1569ReproducedValue` (with `T = 0`), the gradient part is
`Thm1569ReproducedGradientStatement` at `X = ∇f(p₁)`; the integrand splits linearly
(`v · D` is integrable by `continuous_deriv_chartValue_kernel_left`). -/
theorem thm1569KernelWeakLeftUnderIntegral_of_gradient
    (hg : Thm1569ReproducedGradientStatement.{u}) :
    Thm1569KernelWeakLeftUnderIntegralStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hs₁0 : s₁ < 0 := lt_of_lt_of_eq h1x hx₀
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  obtain ⟨hiB, hBeq⟩ := hg R.times R.flow hRo hRl c₁ c₀ s₁ s₀ 0 h₁ h₀ h0 hs₁0 h01 p₁
    (gradientFun (c₁.metric s₁) (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
      (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁) v hv hvc
  have hi1 : Integrable (fun p => v p * deriv (fun σ => c₁.chartValue (fun x =>
      R.flow.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁)
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    (hv.continuous.mul (continuous_deriv_chartValue_kernel_left hRo hRl c₁ c₀ h₁ h₀ h0 hs₁0
      h01 p₁)).integrable_of_hasCompactSupport hvc.mul_right
  have hpt : ∀ p, v p * thm1569KernelDefectLeft R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀
      p₁ p = ((x₀.time : ℝ) - s₁) * (v p * deriv (fun σ => c₁.chartValue (fun x =>
        R.flow.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁)
          s₁ -
        v p * (c₁.metric s₁).inner p₁
          (gradientFun (c₁.metric s₁) (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
            (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)
          (gradientFun (c₁.metric s₁) (fun q => R.flow.regularPartHeatKernel
            (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
            (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) p₁)) := by
    intro p
    unfold thm1569KernelDefectLeft
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, integral_sub hi1 hiB,
    ← hBeq, (hasDerivAt_chartValue_thm1569ReproducedValue hRo hRl c₁ c₀ h₁ h₀ h0 hs₁0 h01 p₁
      hv hvc).deriv]

/-! ## (K-W-R): children and the glue -/

/-- **Child (K-W-R3): Green's identity with a drift, on a chart slice** (generic). For smooth
`f`, `k` and a compactly supported smooth `v` on the carrier of a regular chart `c`, at any
`s`: `∫ v (Δk + ∇f·∇k + Δf k) dg_s = ∫ (Δv - ∇f·∇v) k dg_s`.

*Why true:* `∫ v Δk = ∫ Δv k` is Green's second identity
(`green_second_identity_of_hasCompactSupport`, as in `integral_mul_sliceLaplacian_kernel_right`);
`∇f·∇k + Δf k = div(k ∇f)` and `∫ v div(k ∇f) = -∫ k ∇f·∇v` is the divergence theorem for the
compactly supported field `v k ∇f` (`integral_tangentSectionAction_eq_neg_integral_smul_divergence`
/ Green's first identity `green_first_integral_inner_grad_eq_neg_integral_smul_laplacian` applied
to `f` and `w = v k` plus `∇(vk) = v∇k + k∇v`). All integrands are continuous with compact
support, so the integrals split. Est. 80–120 lines. -/
def SliceDriftGreenStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I) (c : F.RegularChart) (s : ℝ) (f k v : c.Carrier → ℝ),
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ k →
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
    ∫ p, v p * (sliceLaplacian c.metric s k p +
        (c.metric s).inner p (gradientFun (c.metric s) f p) (gradientFun (c.metric s) k p) +
        sliceLaplacian c.metric s f p * k p)
      ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) =
    ∫ p, (sliceLaplacian c.metric s v p -
        (c.metric s).inner p (gradientFun (c.metric s) f p) (gradientFun (c.metric s) v p)) * k p
      ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)

variable (E) in
/-- **Child (K-W-R2): the potential is smooth on the slices** (TeX l.5583–5586, implicit). In the
setting of `Thm1569KernelWeakRightStatement`, for a regular chart `c` and an interior chart time
`s < 𝔱(x₀)`, `q ↦ f(c(q, s))` is smooth, `f = thm1569Potential` (`n = dim E`).

*Why true:* `q ↦ K(x₀; c(q, s))` is smooth (`hasDerivAt_chartValue_kernel_right_eq`, `s < 𝔱(x₀)`)
and positive (`K(x₀; ·) > 0` on `ℛ_{<𝔱(x₀)}` for the H-concentrated limit,
`regularPartHeatKernel_pos_of_isHConcentrated`), `log` is smooth on `(0, ∞)`, and
`(n/2) log(4π(𝔱(x₀) - s))` is constant in `q`. Est. 30–60 lines. -/
def Thm1569PotentialSliceSmoothStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times), s < x₀.time →
          ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => thm1569Potential R.flow
            (Module.finrank ℝ E) x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩)))

variable (E) in
/-- **Child (K-W-R1): the trace of (15.70)** (TeX l.5585, traced): in the setting of
`Thm1569KernelWeakRightStatement`, for a regular chart `c`, an interior chart time `s < 𝔱(x₀)`
and `p ∈ c`: `R(p) + Δf(p) = (dim E) / (2(𝔱(x₀) - s))` on the slice `c(·, s)`.

*Why true:* trace `Thm1569SolitonEq` (`Ric + ∇²f - g/(2τ) = 0`) with `g_s`: `tr Ric = R`,
`tr ∇²f = Δf` (`f` smooth, child (K-W-R2)), `tr g = dim c`; and `dim c = dim E` for a regular
chart of the limit with a point (`limitRowSliceEngine … |>.1`, as in
`centredBaseKernelTimeEquicontinuityGen`). Est. 60–100 lines. -/
def Thm1569PotentialTraceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times), s < x₀.time →
          ∀ p : c.Carrier,
            metricScalarAt (c.metric s) p +
                sliceLaplacian c.metric s (fun q => thm1569Potential R.flow
                  (Module.finrank ℝ E) x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p =
              (Module.finrank ℝ E : ℝ) / (2 * ((x₀.time : ℝ) - s))

/-- **(K-W-R) over its three children** (TeX l.5716–5722). With `τ₀ = 𝔱(x₀) - s₀`,
`K = K(x₁; c₀(·, s₀))`: the conjugate heat equation `∂_σ K = -(ΔK - RK)`
(`hasDerivAt_chartValue_kernel_right_eq`) and `τ₀ (R + Δf) = n/2` (child (K-W-R1)) give
`v (τ₀ (∂_σ K - ∇f·∇K) - (n/2) K) = -τ₀ v (ΔK + ∇f·∇K + Δf K)` pointwise; the drift Green
identity (child (K-W-R3), `f` smooth by (K-W-R2)) turns the integral into
`-τ₀ ∫ (Δv - ∇f·∇v) K`. -/
theorem thm1569KernelWeakRight_of_children
    (hTr : Thm1569PotentialTraceStatement.{u} E)
    (hSm : Thm1569PotentialSliceSmoothStatement.{u} E)
    (hGr : SliceDriftGreenStatement.{u}) :
    Thm1569KernelWeakRightStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have hs₀x₀ : s₀ < x₀.time := h01.trans h1x
  have hτ : 0 < (x₀.time : ℝ) - s₀ := sub_pos.2 hs₀x₀
  obtain ⟨hk, hder⟩ := hasDerivAt_chartValue_kernel_right_eq hRo hRl
    (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) c₀ h₀ h01
  have hKeq : c₀.chartValue (R.flow.regularPartHeatKernel
      (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) s₀ = fun q =>
      R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
        (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩)) :=
    funext fun q => c₀.chartValue_of_mem _ (interior_subset h₀) q
  have hk' : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ (fun q =>
      R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
        (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) := hKeq ▸ hk
  have hder' : ∀ p, deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel
      (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) σ p) s₀ =
      -(sliceLaplacian c₀.metric s₀ (fun q =>
          R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
            (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p -
        metricScalarAt (c₀.metric s₀) p *
          R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
            (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) := fun p => by
    rw [(hder p).deriv, hKeq]
  have hf := hSm Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₀ s₀ h₀ hs₀x₀
  have hgreen := hGr R.times R.flow c₀ s₀ _ _ v hf hk' hv hvc
  beta_reduce at hgreen
  have hpt : ∀ p, v p * thm1569KernelDefectRight R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀
      p₁ p = -((x₀.time : ℝ) - s₀) * (v p * (sliceLaplacian c₀.metric s₀ (fun q =>
          R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
            (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p +
        (c₀.metric s₀).inner p
          (gradientFun (c₀.metric s₀) (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
            (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p)
          (gradientFun (c₀.metric s₀) (fun q =>
            R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p) +
        sliceLaplacian c₀.metric s₀ (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
            (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p *
          R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
            (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩)))) := by
    intro p
    have htr := hTr Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₀ s₀ h₀ hs₀x₀ p
    have htr2 : ((x₀.time : ℝ) - s₀) * (metricScalarAt (c₀.metric s₀) p +
        sliceLaplacian c₀.metric s₀ (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
          (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p) =
        (Module.finrank ℝ E : ℝ) / 2 := by
      rw [htr]
      field_simp
    unfold thm1569KernelDefectRight
    rw [hder' p]
    linear_combination (v p * R.flow.regularPartHeatKernel
      (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
      (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) * htr2
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, hgreen]
  unfold thm1569DriftLaplacian
  ring

/-- **(K-W-R2) holds**: J713's `contMDiff_thm1569Potential_slice` (`R.times = Iic 0`). -/
theorem thm1569PotentialSliceSmooth : Thm1569PotentialSliceSmoothStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c s hs hsx
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  exact contMDiff_thm1569Potential_slice R hRo hRl _ x₀ c hs hsx

/-- **(K-W-R) over the trace of (15.70) and the drift Green identity.** -/
theorem thm1569KernelWeakRight_of_trace_green
    (hTr : Thm1569PotentialTraceStatement.{u} E) (hGr : SliceDriftGreenStatement.{u}) :
    Thm1569KernelWeakRightStatement.{u} E :=
  thm1569KernelWeakRight_of_children hTr thm1569PotentialSliceSmooth hGr

end RicciFlow.Bamler.Structure
