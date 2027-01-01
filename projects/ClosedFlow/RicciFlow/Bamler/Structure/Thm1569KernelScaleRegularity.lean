/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationPotentialLocalProof
import RicciFlow.Bamler.Structure.Thm1569DilationKernelSplit
import RicciFlow.Bamler.Structure.Thm1569PotentialTimeDerivProof

/-! # Theorem 15.69: (K-scale) along flow lines, and (k-2) heat-flow regularity (J777)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, (15.71) (TeX l.5589) and the
proof l.5730–5732.

* (K-scale) `Thm1569NegKernelFlowScaleStatement` (`Thm1569DilationPotentialLocalProof.lean`) is
  proved here as `thm1569NegKernelFlowScale`, with no children. The route through the kernel
  equivariance (2-ker) `Thm1569DilationKernelRegularStatement` does not apply: (2-ker) speaks
  about kernels `ν_{x;s}` with base points at negative times and needs slice isometries `ψ` with
  `Thm1569DilationClauses`, neither of which is available in the setting of (K-scale), whose base
  point `x₀` is at time `0`. Instead: `f = -log K(x₀;·) - (n/2) log(4πτ)` is constant along flow
  lines of `∂_𝔱 - ∇f` (the proved CT-F `thm1569FlowLinePotentialConst'`), and `K(x₀;·) > 0` on
  `ℛ` (`MetricFlowPair.regularPartHeatKernel_pos`), so
  `log K(x₀; z) - log K(x₀; Φ z) = (n/2) (log(-s) - log(-t)) = (n/2) log(s/t)`.
  `thm1569DilationModel_of_flowMap_kernel'` is J762's closer with (K-scale) discharged.
* (k-2) `Thm1569KernelHeatFlowRegularStatement` (`Thm1569DilationKernelSplit.lean`) is closed in
  `thm1569KernelHeatFlowRegular_of_initialContinuous` over one child,
  (k-2-c0) `Thm1569KernelHeatFlowInitialContinuousStatement`: continuity of `z ↦ ∫ g dν_{z;t₀}`
  at points of `ℛ_{t₀}` within `ℛ_{[t₀,0)}` (Bamler II Thm 9.12(f), kernel concentration).
  Proved here: the bound (`ν_{x;t₀}` are probability measures); chart smoothness and `□u = 0` at
  interior chart times in `(t₀, 0)` from Definition 9.11 (4) (`RegularChart.heat`) applied to the
  heat flow restricted to a small open time interval (`kernelHeatFlowRestrict`,
  `kernelHeatFlow_chart`); continuity at points of `ℛ` with `t₀ < 𝔱 < 0` through the chart's open
  embedding (`continuousAt_kernelHeatFlow_of_chart`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal BoundedContinuousFunction
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (K-scale) -/

/-- **Ratio of positive kernels from equal potentials.** If `a, b > 0`, `t, s < 0` and
`-log a - (n/2) log(4π(0 - t)) = -log b - (n/2) log(4π(0 - s))`, then `a = (s/t)^{n/2} b`. -/
theorem eq_rpow_mul_of_potential_eq {n : ℕ} {a b t s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t < 0) (hs : s < 0)
    (h : -Real.log a - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - t)) =
      -Real.log b - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - s))) :
    a = (s / t) ^ ((n : ℝ) / 2) * b := by
  have hst : 0 < s / t := div_pos_of_neg_of_neg hs ht
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have h1 : Real.log (4 * Real.pi * (0 - t)) = Real.log (4 * Real.pi) + Real.log (-t) := by
    rw [zero_sub, Real.log_mul hpi.ne' (neg_ne_zero.2 ht.ne)]
  have h2 : Real.log (4 * Real.pi * (0 - s)) = Real.log (4 * Real.pi) + Real.log (-s) := by
    rw [zero_sub, Real.log_mul hpi.ne' (neg_ne_zero.2 hs.ne)]
  have h3 : Real.log (s / t) = Real.log (-s) - Real.log (-t) := by
    rw [← neg_div_neg_eq, Real.log_div (neg_ne_zero.2 hs.ne) (neg_ne_zero.2 ht.ne)]
  refine Real.log_injOn_pos (mem_Ioi.2 ha) (mem_Ioi.2 (mul_pos (Real.rpow_pos_of_pos hst _) hb))
    ?_
  rw [Real.log_mul (Real.rpow_pos_of_pos hst _).ne' hb.ne', Real.log_rpow hst, h3]
  rw [h1, h2] at h
  linarith

variable (E) in
/-- **(K-scale) `K(x₀; z) = (s/t)^{n/2} K(x₀; Φ z)` along flow lines, proved** ((15.71), TeX
l.5589, l.5730). The flow line `γ` through `z` and `Φ z` is a flow line on `(-∞, 0)`, along which
`f` is constant (`thm1569FlowLinePotentialConst'`); `K(x₀;·) > 0` on `ℛ` turns equality of the
potentials into the ratio (`eq_rpow_mul_of_potential_eq`). -/
theorem thm1569NegKernelFlowScale {n Δ : ℕ} : Thm1569NegKernelFlowScaleStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker _ t s ht hs Φ hΦ z
  obtain ⟨γ, hγt, hγs, hfl⟩ := hΦ z
  have hT : R.times = Iic 0 := hZ.2.1
  have hfl' : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (Iio 0) :=
    fun σ hσ => hfl σ ⟨hσ, by rw [hT]; exact (mem_Iio.1 hσ).le⟩
  have hconst : ∀ a b : ℝ, a ≤ b → b < 0 →
      thm1569Potential R.flow n x₀ (γ a) = thm1569Potential R.flow n x₀ (γ b) :=
    fun a b hab hb => thm1569FlowLinePotentialConst' (E := E) hn hcsr (by omega) Y Z hlim φ R C
      hZ hW x₀ hx₀ W hB hsol hsc hker (Iio 0) γ isOpen_Iio subset_rfl hfl' a b hab
      (fun σ hσ => lt_of_le_of_lt hσ.2 hb)
  have hf : thm1569Potential R.flow n x₀ (γ t) = thm1569Potential R.flow n x₀ (γ s) := by
    rcases le_total t s with h | h
    · exact hconst t s h hs
    · exact (hconst s t h ht).symm
  rw [hγt, hγs] at hf
  simp only [thm1569Potential, SliceManifold.time_val, hx₀] at hf
  have hIo := thm1569_ordConnected_times hT
  have hIl := thm1569_exists_lt_times hT
  have hpos : ∀ (r : ℝ) (w : SliceManifold R.flow r n), r < 0 →
      0 < R.flow.regularPartHeatKernel x₀ ((w : R.flow.regularPart) : R.flow.SpaceTime) :=
    fun r w hr => R.regularPartHeatKernel_pos hIo hIl (w : R.flow.regularPart).2
      (by rw [SliceManifold.time_val, hx₀]; exact hr)
  exact eq_rpow_mul_of_potential_eq (hpos t z ht) (hpos s (Φ z) hs) ht hs hf


/-- **Child (2) with (K-scale) discharged**: `Thm1569DilationModelStatement` over (FM-s), (FM-g),
(K-rep), (K-cont) and (2-ker). -/
theorem thm1569DilationModel_of_flowMap_kernel' {n Δ : ℕ}
    (hFS : Thm1569FlowMapSmoothStatement.{u} E n Δ)
    (hFG : Thm1569FlowMapMetricStatement.{u} E n Δ)
    (hRep : Thm1569NegKernelSliceRepStatement.{u} E n Δ)
    (hCont : Thm1569NegKernelSliceContinuousStatement.{u} E n Δ)
    (hKer : Thm1569DilationKernelRegularStatement.{u} E n Δ) :
    Thm1569DilationModelStatement.{u} E n Δ :=
  thm1569DilationModel_of_flowMap_kernel hFS hFG hRep hCont (thm1569NegKernelFlowScale E) hKer

/-! ## (k-2): the heat flow of bounded continuous data

Generic part, for any metric flow `F` over `I`: the heat flow `x ↦ ∫ g dν_{x;t₀}` restricted to a
set `J` of times after `t₀` is a heat flow of `F.restrict` (`kernelHeatFlowRestrict`), so
Definition 9.11 (4) (`RegularChart.heat`) makes its chart value a classical solution of
`∂_s v = Δ_{g_s} v` near every interior chart time `s > t₀` (`kernelHeatFlow_chart`). -/

section Generic

variable {I : Set ℝ}

/-- `‖∫ g dν_{x;s}‖ ≤ ‖g‖`: the kernels are probability measures. -/
theorem norm_integral_kernel_le (F : MetricFlow.{u} I) {s t : I} (hst : s ≤ t)
    (g : F.Slice s →ᵇ ℝ) (x : F.Slice t) : ‖∫ y, g y ∂(F.kernel s t hst x)‖ ≤ ‖g‖ := by
  have : IsProbabilityMeasure (F.kernel s t hst x) := (F.markov s t hst).isProbabilityMeasure x
  simpa using norm_integral_le_of_norm_le_const (μ := F.kernel s t hst x)
    (Filter.Eventually.of_forall fun z => g.norm_coe_le_norm z)

/-- Bounded continuous functions are integrable against the kernels. -/
theorem integrable_kernel (F : MetricFlow.{u} I) {s t : I} (hst : s ≤ t) (g : F.Slice s →ᵇ ℝ)
    (x : F.Slice t) : Integrable g (F.kernel s t hst x) := by
  have : IsProbabilityMeasure (F.kernel s t hst x) := (F.markov s t hst).isProbabilityMeasure x
  exact g.integrable _

/-- The heat flow `x ↦ ∫ g dν_{x;t₀}` of bounded continuous data `g` on `𝒳_{t₀}`, as a heat flow
of the restriction of `F` to a set `J` of times `≥ t₀`. -/
def kernelHeatFlowRestrict (F : MetricFlow.{u} I) (t₀ : I) (g : F.Slice t₀ →ᵇ ℝ) {J : Set ℝ}
    (hJI : J ⊆ I) (hJ : ∀ (t : ℝ) (ht : t ∈ J), t₀ ≤ (⟨t, hJI ht⟩ : I)) :
    (F.restrict hJI).HeatFlow where
  value t x := ∫ y, g y ∂(F.kernel t₀ ⟨t, hJI t.2⟩ (hJ t t.2) x)
  integrable s t hst x := by
    change Integrable (fun y => ∫ z, g z ∂(F.kernel t₀ ⟨s, hJI s.2⟩ (hJ s s.2) y))
      (F.kernel ⟨s, hJI s.2⟩ ⟨t, hJI t.2⟩ hst x)
    have : IsProbabilityMeasure (F.kernel ⟨s, hJI s.2⟩ ⟨t, hJI t.2⟩ hst x) :=
      (F.markov _ _ hst).isProbabilityMeasure x
    exact Integrable.of_bound
      (g.continuous.measurable.stronglyMeasurable.integral_kernel
        (κ := F.kernel t₀ ⟨s, hJI s.2⟩ (hJ s s.2))).aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun y => norm_integral_kernel_le F (hJ s s.2) g y)
  reproduction s t hst x := by
    change (∫ y, g y ∂F.kernel t₀ ⟨t, hJI t.2⟩ (hJ t t.2) x) =
      ∫ z, (∫ y, g y ∂F.kernel t₀ ⟨s, hJI s.2⟩ (hJ s s.2) z)
        ∂F.kernel ⟨s, hJI s.2⟩ ⟨t, hJI t.2⟩ hst x
    rw [← F.kernel_comp t₀ ⟨s, hJI s.2⟩ ⟨t, hJI t.2⟩ (hJ s s.2) hst]
    apply Kernel.integral_comp
    rw [F.kernel_comp]
    exact integrable_kernel F _ g x

/-- `|∫ g dν| ≤ ‖g‖` for the kernel heat flow. -/
theorem abs_thm1528KernelHeatFlow_le (F : MetricFlow.{u} I) (t₀ : I) (g : F.Slice t₀ →ᵇ ℝ)
    (x : F.SpaceTime) : |thm1528KernelHeatFlow F t₀ g x| ≤ ‖g‖ := by
  unfold thm1528KernelHeatFlow
  split_ifs with h
  · exact norm_integral_kernel_le F h g x.point
  · simp

/-- **Definition 9.11 (4) for the kernel heat flow.** In a regular chart `c`, at an interior
chart time `s > t₀`, the chart value of `x ↦ ∫ g dν_{x;t₀}` is jointly smooth near `(s, p)` and
solves `∂_s v = Δ_{g_s} v` at `(s, p)`. -/
theorem kernelHeatFlow_chart (F : MetricFlow.{u} I) (t₀ : I) (g : F.Slice t₀ →ᵇ ℝ)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hst : (t₀ : ℝ) < s)
    (p : c.Carrier) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × c.Carrier => c.chartValue (thm1528KernelHeatFlow F t₀ g) q.1 q.2)
        (s, p) ∧
      HasDerivAt (fun σ => c.chartValue (thm1528KernelHeatFlow F t₀ g) σ p)
        (sliceLaplacian c.metric s (c.chartValue (thm1528KernelHeatFlow F t₀ g) s) p) s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioi) s
    ⟨hs, mem_Ioi.2 hst⟩
  set J : Set ℝ := Ioo (s - ε) (s + ε) with hJdef
  have hJsub : ∀ t ∈ J, t ∈ interior c.times ∧ (t₀ : ℝ) < t := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hJ : J ⊆ c.times := fun t ht => interior_subset (hJsub t ht).1
  have hleft : ∀ t ∈ J, ∃ r ∈ J, r < t := fun t ht =>
    ⟨(s - ε + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1]⟩
  have hJ₀ : ∀ (t : ℝ) (ht : t ∈ J), t₀ ≤ (⟨t, (hJ.trans c.times_subset) ht⟩ : I) :=
    fun t ht => (hJsub t ht).2.le
  set u := kernelHeatFlowRestrict F t₀ g (hJ.trans c.times_subset) hJ₀ with hu
  have hbd : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C :=
    ⟨‖g‖, fun t y => norm_integral_kernel_le F (hJ₀ t t.2) g y⟩
  have hv : ∀ (t : ℝ) (ht : t ∈ J) (y : c.Carrier),
      c.chartValue (thm1528KernelHeatFlow F t₀ g) t y = u.value ⟨t, ht⟩ (c.slice ⟨t, hJ ht⟩ y) := by
    intro t ht y
    rw [c.chartValue_of_mem _ (hJ ht)]
    unfold thm1528KernelHeatFlow
    exact dite_eq_left (show t₀ ≤ (c.toSpaceTime (y, ⟨t, hJ ht⟩)).time from (hJsub t ht).2.le)
  have hheat := c.heat J hJ ordConnected_Ioo hleft u hbd _ hv (s - ε / 2)
    ⟨by linarith, by linarith⟩ (s + ε / 2) ⟨by linarith, by linarith⟩ (by linarith)
  have hreg : s ∈ Ioo (s - ε / 2) (s + ε / 2) := ⟨by linarith, by linarith⟩
  refine ⟨hheat.jointSmooth.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds hreg) univ_mem), ?_⟩
  exact (hheat.equation s hreg p).congr_deriv (by simp only [zero_mul, add_zero]; rfl)

/-- **Continuity at interior chart times.** At a chart point `c(p, σ)` with `σ` an interior chart
time after `t₀`, the kernel heat flow is continuous in the natural topology (`kernelHeatFlow_chart`
and the open embedding of the chart). -/
theorem continuousAt_kernelHeatFlow_of_chart (F : MetricFlow.{u} I) (t₀ : I)
    (g : F.Slice t₀ →ᵇ ℝ) (c : F.RegularChart) (p : c.Carrier) (σ : c.times)
    (hσ : (σ : ℝ) ∈ interior c.times) (hst : (t₀ : ℝ) < σ) :
    ContinuousAt (thm1528KernelHeatFlow F t₀ g) (c.toSpaceTime (p, σ)) := by
  rw [← c.isOpenEmbedding_toSpaceTime.continuousAt_iff]
  have h1 := (kernelHeatFlow_chart F t₀ g c hσ hst p).1.continuousAt
  have h2 : ContinuousAt (fun q : c.Carrier × c.times => ((q.2 : ℝ), q.1)) (p, σ) :=
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousAt
  refine (h1.comp_of_eq h2 rfl).congr (Eventually.of_forall fun q => ?_)
  change c.chartValue (thm1528KernelHeatFlow F t₀ g) (q.2 : ℝ) q.1 =
    thm1528KernelHeatFlow F t₀ g (c.toSpaceTime q)
  rw [c.chartValue_of_mem _ q.2.2]

end Generic

/-! ## (k-2) over the initial-slice continuity -/

variable (E) in
/-- **Child (k-2-c0): continuity of the heat flow at the initial slice** (Bamler II, Theorem
9.12(c),(f); TeX l.5090). In the setting of `Thm1569KernelHeatFlowRegularStatement`, for `t₀ < 0`,
bounded continuous `g` on `𝒳_{t₀}` and `x ∈ ℛ_{t₀}`, the heat flow `z ↦ ∫ g dν_{z;t₀}` is
continuous at `x` within `ℛ_{[t₀,0)}`.

*Why true.* `t₀ < 0` is an interior time, so `x = c(p, t₀)` for a regular chart `c` whose times
are a neighbourhood of `t₀`, and the chart image is open (Definition 9.11 (2)); near `x` every
point of `ℛ_{[t₀,0)}` is `c(q, σ)` with `(q, σ) → (p, t₀)`, `σ ≥ t₀`. For `σ = t₀` the value is
`g(c_{t₀}(q)) → g(x)` (`c_{t₀}` is continuous, `g` continuous). For `σ > t₀`, `ν_{c(q,σ);t₀} → δ_x`
weakly: in the chart `ν_{c(q,σ);t₀} = K(c(q,σ);·) dg_{t₀}` on the chart image (Thm 9.12(f),
`comap_kernel_eq_withDensity_regularPartHeatKernel`), the variance is `≤ H_n (σ - t₀) → 0`
(H-concentration), and the chart heat kernel of the smooth Ricci flow `g'` concentrates at `p`
(local Gaussian bounds); `g` is bounded continuous. Est. 150–250 lines; the second case is the
analytic content (split: slice case; kernel concentration in a chart). -/
def Thm1569KernelHeatFlowInitialContinuousStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (t₀ : R.times), (t₀ : ℝ) < 0 → ∀ g : R.flow.Slice t₀ →ᵇ ℝ,
        ∀ x ∈ R.flow.regularPart, (x.time : ℝ) = t₀ →
          ContinuousWithinAt (thm1528KernelHeatFlow R.flow t₀ g)
            {x | x ∈ R.flow.regularPart ∧ (t₀ : ℝ) ≤ (x.time : ℝ) ∧ (x.time : ℝ) < 0} x

/-- **(k-2) `Thm1569KernelHeatFlowRegularStatement` over (k-2-c0).** Bound: `ν_{x;t₀}` are
probability measures (`abs_thm1528KernelHeatFlow_le`). Chart smoothness and `□u = 0` at interior
chart times in `(t₀, 0)`: Definition 9.11 (4) applied to the restricted heat flow
(`kernelHeatFlow_chart`). Continuity at `x ∈ ℛ` with `t₀ < 𝔱 x < 0`: through a regular chart at `x`
(`continuousAt_kernelHeatFlow_of_chart`); at `𝔱 x = t₀`: the child. -/
theorem thm1569KernelHeatFlowRegular_of_initialContinuous {n Δ : ℕ}
    (h0 : Thm1569KernelHeatFlowInitialContinuousStatement.{u} E n Δ) :
    Thm1569KernelHeatFlowRegularStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW t₀ ht₀ g
  have hT : R.times = Iic 0 := hZ.2.1
  refine ⟨⟨‖g‖, fun x _ _ _ => abs_thm1528KernelHeatFlow_le R.flow t₀ g x⟩, ?_,
    fun c => ⟨fun q hq => ?_, fun s hs hst _ p => (kernelHeatFlow_chart R.flow t₀ g c hs hst p).2⟩⟩
  · intro x hx
    rcases hx.2.1.lt_or_eq with hlt | heq
    · obtain ⟨c, hcN, ⟨p, σ⟩, hp⟩ := hx.1
      have hσ : (σ : ℝ) = x.time := by rw [← hp]; rfl
      have hcn : c.times ∈ 𝓝 (σ : ℝ) := by
        rw [hσ, ← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hx.2.2)]
        exact hcN
      have hc := continuousAt_kernelHeatFlow_of_chart R.flow t₀ g c p σ
        (mem_interior_iff_mem_nhds.2 hcn) (by rw [hσ]; exact hlt)
      rw [hp] at hc
      exact hc.continuousWithinAt
    · exact h0 hn hcsr hΔ Y Z hlim φ R C hZ hW t₀ ht₀ g x hx.1 heq.symm
  · exact (kernelHeatFlow_chart R.flow t₀ g c hq.1 hq.2.1 q.2).1.contMDiffWithinAt

end RicciFlow.Bamler.Structure
