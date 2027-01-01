/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RicciFlatKernelProof
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableJoint
import RicciFlow.Geometry.RicciFlowConjugateHeat
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Theorem 15.60, `eq_K_dt_invariant`, from its weak form

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, paragraphs 2–3 (TeX lines 5482–5510).

The frozen child `Thm1560KernelTimeDerivStatement E` (`Thm1560RicciFlatKernelProof.lean`) is
reduced to one new child, `Thm1560KernelWeakLeftStatement E`: for `x₁ ∈ ℛ*` and compactly
supported smooth `v` on a chart slice `c₀(·, s₀)` inside `ℛ*`, `s₀ < 𝔱(x₁)`,
`∫ v ∂_{𝔱,x₁} K(x₁; ·) dg_{s₀} = ∫ Δv K(x₁; ·) dg_{s₀}` (the paper's display, first three lines;
this is where the rows, hypothesis (B) and the glued maps enter).

Proved here, with no new hypothesis:

* `hasDerivAt_chartValue_kernel_right_eq`: `∂_{𝔱,x₀} K = -(ΔK - R K)` (conjugate heat equation);
* `integral_mul_deriv_chartValue_kernel_right`: `∫ v ∂_{𝔱,x₀} K dg = -∫ Δv K dg` where `R = 0`
  on `supp v` (the display, last two lines; Green's second identity);
* `continuous_deriv_chartValue_kernel_left`: `∂_{𝔱,x₁} K(x₁; c₀(p, s₀))` is continuous in `p`
  (joint smoothness of `K`, Bamler II, Theorem 9.12(f));
* `eq_zero_of_forall_integral_mul_eq_zero`: the fundamental lemma, pointwise ("since `u^∞` was
  arbitrary");
* the headline `thm1560KernelTimeDeriv_of_weak`.

## Faithfulness

* `Ric = 0` is used only through `R = 0` on the slice of `x₀` inside `ℛ* ⊆ ℛ_{(a,0)}`, to turn
  the conjugate heat equation into `∂_{𝔱,x₀} K = -Δ K`; this is the paper's last display line.
* The source route is the row route (Ricci energy on the rows, smooth convergence); no
  time-reversal symmetry of `K` is used or available.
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

/-! ## Generic lemmas -/

/-- **Fundamental lemma, pointwise** (the last sentence of the proof of
`eq_K_dt_invariant`, "since `u^∞` was arbitrary"). A function continuous on an open set `U`
whose integrals against all compactly supported smooth tests in `U` vanish is `0` on `U`
(Mathlib's `IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero`; the Riemannian volume charges
nonempty open sets). -/
theorem eq_zero_of_forall_integral_mul_eq_zero {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 n) N) {U : Set N} (hU : IsOpen U)
    {f : N → ℝ} (hf : ContinuousOn f U)
    (h : ∀ v : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      ∫ p, v p * f p ∂riemannianVolumeMeasure (𝓡 n) N g = 0)
    {p₀ : N} (hp₀ : p₀ ∈ U) : f p₀ = 0 := by
  have : BorelSpace N := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 n) N g
  have : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hae := hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓡 n) (μ := μ)
    (hf.locallyIntegrableOn hU.measurableSet) (fun v hv hvc hvs => by
      simpa only [smul_eq_mul] using h v hv hvc hvs)
  by_contra hne
  have hO : IsOpen (U ∩ f ⁻¹' {0}ᶜ) := hf.isOpen_inter_preimage hU isOpen_compl_singleton
  have hpos := hO.measure_ne_zero μ ⟨p₀, hp₀, hne⟩
  rw [ae_iff] at hae
  apply hpos
  refine measure_mono_null (fun p hp => ?_) hae
  exact not_imp.2 ⟨hp.1, hp.2⟩

/-- **`∂_{𝔱,x₀} K(x; x₀)` by the conjugate heat equation** (Bamler II, Theorem 9.12(f); a
regular chart carries a Ricci flow, so `□* = -∂_t - Δ + R`). At an interior chart time
`s < 𝔱(x)` the slice `K(x; c(·, s))` is smooth and
`∂_σ K(x; c(p, σ))|_{σ = s} = -(Δ K(x; c(·, s))(p) - R(p) K(x; c(p, s)))`. -/
theorem hasDerivAt_chartValue_kernel_right_eq {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hsx : s < x.time) :
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (c.chartValue (F.regularPartHeatKernel x) s) ∧
    ∀ p : c.Carrier, HasDerivAt (fun σ => c.chartValue (F.regularPartHeatKernel x) σ p)
      (-(sliceLaplacian c.metric s (c.chartValue (F.regularPartHeatKernel x) s) p -
        metricScalarAt (c.metric s) p * c.chartValue (F.regularPartHeatKernel x) s p)) s := by
  have hO : s ∈ c.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_openTimes_inter_Iio hI hIl c x.time x.time.2) s ⟨hO, hsx⟩
  have hmem : ∀ z : ℝ, |z - s| < ε → z ∈ c.openTimes ∧ z < x.time := fun z hz =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)
  have hc := hmem (s - ε / 2) (by rw [abs_lt]; constructor <;> linarith)
  have hd := hmem (s + ε / 2) (by rw [abs_lt]; constructor <;> linarith)
  have hcd : s - ε / 2 ≤ s + ε / 2 := by linarith
  have hcon := isConjugateHeatOn_regularPartHeatKernel hI hIl c x hc.1 hd.1 hd.2 hcd
  have hIcc : Icc (s - ε / 2) (s + ε / 2) ⊆ c.times := fun r hr =>
    c.ordConnected_times.out hc.1.1 hd.1.1 hr
  have hRF := c.isRicciFlowOn.mono hIcc
  rw [hRF.isConjugateHeatOn_iff Ioo_subset_Icc_self] at hcon
  obtain ⟨-, -, hss, hpde⟩ := hcon
  exact ⟨hss s ⟨by linarith, by linarith⟩, hpde s ⟨by linarith, by linarith⟩⟩

/-- **The last two lines of the display in the proof of Theorem 15.60** (TeX lines
5503–5506): for a compactly supported test function `v` on the slice `c(·, s)`, `s < 𝔱(x)`, with
`R = 0` on its support, `∫ v ∂_{𝔱,x₀} K(x; ·) dg_s = -∫ Δv K(x; ·) dg_s`. Proof: the conjugate
heat equation (`hasDerivAt_chartValue_kernel_right_eq`) with `R = 0`, and Green's second
identity for the compactly supported `v`. -/
theorem integral_mul_deriv_chartValue_kernel_right {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hsx : s < x.time)
    {v : c.Carrier → ℝ} (hv : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v)
    (hR : ∀ p ∈ tsupport v, metricScalarAt (c.metric s) p = 0) :
    ∫ p, v p * deriv (fun σ => c.chartValue (F.regularPartHeatKernel x) σ p) s
        ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) =
      -∫ p, sliceLaplacian c.metric s v p * c.chartValue (F.regularPartHeatKernel x) s p
        ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) := by
  have : BorelSpace c.Carrier := ⟨rfl⟩
  obtain ⟨hk, hder⟩ := hasDerivAt_chartValue_kernel_right_eq hI hIl x c hs hsx
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (c.metric s)
  have hpt : ∀ p, v p * deriv (fun σ => c.chartValue (F.regularPartHeatKernel x) σ p) s =
      -(v p * laplacian (LeviCivita (c.metric s)) (c.metric s)
        (c.chartValue (F.regularPartHeatKernel x) s) p) := by
    intro p
    rw [(hder p).deriv]
    by_cases hp : p ∈ tsupport v
    · rw [hR p hp]
      simp only [sliceLaplacian]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hp]
      ring
  simp_rw [hpt]
  rw [integral_neg, neg_inj]
  have hlc : HasCompactSupport (laplacian (LeviCivita (c.metric s)) (c.metric s) v) := by
    apply hvc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport v)
    intro q hq
    by_contra hqv
    exact hq ((laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (c.metric s))
      (c.metric s) (notMem_tsupport_iff_eventuallyEq.mp hqv)).1)
  have hfi : Integrable (fun p => v p * laplacian (LeviCivita (c.metric s)) (c.metric s)
      (c.chartValue (F.regularPartHeatKernel x) s) p)
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    (hv.continuous.mul (contMDiff_laplacian_leviCivita (c.metric s) hk).continuous)
      |>.integrable_of_hasCompactSupport hvc.mul_right
  have hhi : Integrable (fun p => c.chartValue (F.regularPartHeatKernel x) s p *
      laplacian (LeviCivita (c.metric s)) (c.metric s) v p)
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    (hk.continuous.mul (contMDiff_laplacian_leviCivita (c.metric s) hv).continuous)
      |>.integrable_of_hasCompactSupport hlc.mul_left
  have hsecond := green_second_identity_of_hasCompactSupport (c.metric s) hv hk (Or.inl hvc)
  simp_rw [← laplacian_levi_eq (c.metric s) hk, ← laplacian_levi_eq (c.metric s) hv] at hsecond
  rw [integral_sub hfi hhi, sub_eq_zero] at hsecond
  rw [hsecond]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [sliceLaplacian]
  ring

/-- **`p ↦ ∂_{𝔱,x₁} K(x₁; c₀(p, s₀))` is continuous** (Bamler II, Theorem 9.12(f): `K` is
jointly smooth on `{(x; y) ∈ ℛ × ℛ : 𝔱(x) > 𝔱(y)}`, `contMDiffOn_regularPartHeatKernel_chartProd`;
a first-variable derivative of a jointly smooth function is continuous,
`ContMDiffAt.fderiv_fst`). -/
theorem continuous_deriv_chartValue_kernel_left {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (c₁ c₀ : F.RegularChart)
    {s₁ s₀ T : ℝ} (h₁ : s₁ ∈ interior c₁.times) (h₀ : s₀ ∈ interior c₀.times) (hT : T ∈ I)
    (hs₁T : s₁ < T) (h01 : s₀ < s₁) (p₁ : c₁.Carrier) :
    Continuous fun p : c₀.Carrier => deriv (fun σ => c₁.chartValue (fun x =>
      F.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁ := by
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
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hmem : (s₁, p) ∈ V ×ˢ (univ : Set c₀.Carrier) := ⟨hsV, mem_univ p⟩
  have h := ((hG.contMDiffAt ((hV.prod isOpen_univ).mem_nhds hmem)).fderiv_fst
    (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  exact h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

/-- A product `v · w` is continuous when `v` is, `w` is continuous on an open set `U`, and
`tsupport v ⊆ U`. -/
theorem continuous_mul_of_tsupport_subset {X : Type*} [TopologicalSpace X] {v w : X → ℝ}
    {U : Set X} (hU : IsOpen U) (hv : Continuous v) (hw : ContinuousOn w U)
    (hvU : tsupport v ⊆ U) : Continuous fun p => v p * w p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ U
  · exact (hv.continuousOn.mul hw).continuousAt (hU.mem_nhds hp)
  · have hz : (fun q => v q * w q) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hvU h))] with q hq
      simp only [hq, Pi.zero_apply, zero_mul]
    exact continuousAt_const.congr hz.symm

/-- `Ric = 0` at a point forces `R = 0` there (`R = tr_g Ric`). -/
theorem metricScalarAt_eq_zero_of_metricRicciAt_eq_zero {n : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 n) N) {p : N} (h : metricRicciAt g p = 0) :
    metricScalarAt g p = 0 := by
  have h2 := Tensor0SBundle.inner0S_add_right g p 2 (metricTensor0S g p) 0 0
  rw [add_zero] at h2
  rw [metricScalarAt, h, metricTracePair0SAt]
  linarith

/-! ## The child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (weak form of `∂_{𝔱,x₁} K(x₁; ·) = Δ K(x₁; ·)` on the slice of `x₀`).** Source:
proof of Theorem 15.60, paragraphs 2–3 and the first three lines of the display (TeX lines
5482–5503). For `x₁ ∈ ℛ*` at an interior chart time `s₁ > s₀` and every compactly supported
smooth `v` on the chart slice `c₀(·, s₀)`, supported where the slice lies in `ℛ*`:
`∫ v ∂_{𝔱,x₁} K(x₁; ·) dg_{s₀} = ∫ Δv K(x₁; ·) dg_{s₀}`.

*Why true:* this is the paper's chain of equalities up to `∫ Δu^∞ K(x₁; x) dg_{t₀}`, with
`u^∞ = v`, `t₀ = s₀`. Transplanting `v` by the glued maps `ψ_k` gives heat flows `u''ⁱ_h` on
the rows, starting at times `h` near `s₀` with `∂_t u''ⁱ_h + ∂_h u''ⁱ_h = 0` at `t = h`, and
converging locally smoothly on `ℛ*` (`joint_metric`, `time_vector`, `density_joint`,
`kernel_pairs`) to `u''^∞_h = ∫ u''^∞_h K(·; x) dg_h(x)`. Since `□ ∂_h u''ⁱ = 0` and
`□ ∂_t u''ⁱ = 2 Ric · ∇² u''ⁱ`, Cauchy–Schwarz and the weighted Hessian bound give
`∫ |∂_h u''ⁱ + ∂_t u''ⁱ| dνⁱ_{t₁} ≤ (2 ∫∫ |Ric|² dνⁱ)^{1/2} (∫ |∇u''ⁱ|² dνⁱ_h)^{1/2} → 0` by
(B) (`Thm1560RicciEnergyVanishes`); with the kernel floor `density_lower`,
`∂_h u''^∞ + ∂_t u''^∞ = 0`. Differentiating the reproduction formula in the time of `x₁` and
using `∂_t u''^∞_{s₀} = Δ v` (heat equation of the limit at the initial time) gives the
identity. It is about `x₁` and one slice only; no curvature condition at the slice is used
(the Ricci-flat hypothesis is carried only because it is available). -/
def Thm1560KernelWeakLeftStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) →
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ p₁ : c₁.Carrier,
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈
            limitRowStar Z φ R C M a hI hIn hcompat} →
          ∫ p, v p * deriv (fun σ => c₁.chartValue (fun x => R.flow.regularPartHeatKernel x
              (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
          ∫ p, sliceLaplacian c₀.metric s₀ v p * R.flow.regularPartHeatKernel
              (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

/-! ## The headline -/

/-- **`Thm1560KernelTimeDerivStatement` from the weak child** (Theorem 15.60, `eq_K_dt_invariant`,
TeX lines 5482–5510). For test functions `v` supported where the slice `c₀(·, s₀)` lies in
`ℛ*`: `∫ v ∂_{𝔱,x₁} K dg = ∫ Δv K dg` (the child) and `∫ v ∂_{𝔱,x₀} K dg = -∫ Δv K dg` (the
conjugate heat equation with `R = 0`, from `Ric = 0` on `ℛ* ⊆ ℛ_{(a,0)}`, and Green's identity).
Both derivatives are continuous in the slice point (joint smoothness of `K`), so the
fundamental lemma gives `∂_{𝔱,x₁} K + ∂_{𝔱,x₀} K = 0` at `x₀`. -/
theorem thm1560KernelTimeDeriv_of_weak (hW : Thm1560KernelWeakLeftStatement.{u} E) :
    Thm1560KernelTimeDerivStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ D hflat c₁ c₀ s₁ s₀ h₁ h₀ h01
    p₁ p₀ hx₁ hx₀ d₁ d₀ hd₁ hd₀
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hs₁0 : s₁ < 0 := by
    obtain ⟨hsw, -⟩ := hx₁
    exact hsw.2
  have hι : Continuous fun p : c₀.Carrier => c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  let U : Set c₀.Carrier := {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈
    limitRowStar Z φ R C M a hI hIn hcompat}
  have hU : IsOpen U := (isOpen_limitRowStar hRt hS hI hIn hcompat).preimage hι
  have hscal : ∀ p ∈ U, metricScalarAt (c₀.metric s₀) p = 0 := by
    intro p hp
    have hreg := D.star_subset_regular hp
    obtain ⟨hsw, -⟩ := hp
    exact metricScalarAt_eq_zero_of_metricRicciAt_eq_zero _
      (hflat c₀ s₀ (interior_subset h₀) p ⟨hreg, hsw.1, hsw.2⟩)
  let x₁ := c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)
  have hs₀x : s₀ < x₁.time := h01
  let D1 : c₀.Carrier → ℝ := fun p => deriv (fun σ => c₁.chartValue (fun x =>
    R.flow.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁
  let D0 : c₀.Carrier → ℝ := fun p =>
    deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel x₁) σ p) s₀
  have hD1 : Continuous D1 :=
    continuous_deriv_chartValue_kernel_left hRo hRl c₁ c₀ h₁ h₀ h0 hs₁0 h01 p₁
  obtain ⟨hk, hder⟩ := hasDerivAt_chartValue_kernel_right_eq hRo hRl x₁ c₀ h₀ hs₀x
  have hD0 : ContinuousOn D0 U := by
    have hc : Continuous fun p => -(sliceLaplacian c₀.metric s₀
        (c₀.chartValue (R.flow.regularPartHeatKernel x₁) s₀) p) :=
      (contMDiff_laplacian_leviCivita (c₀.metric s₀) hk).continuous.neg
    refine hc.continuousOn.congr fun p hp => ?_
    simp only [D0, (hder p).deriv, hscal p hp, zero_mul, sub_zero]
  have hint : ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v →
      HasCompactSupport v → tsupport v ⊆ U →
      ∫ p, v p * (D1 + D0) p ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
        0 := by
    intro v hv hvc hvU
    have : BorelSpace c₀.Carrier := ⟨rfl⟩
    have : IsFiniteMeasureOnCompacts
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    have hi1 : Integrable (fun p => v p * D1 p)
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      (hv.continuous.mul hD1).integrable_of_hasCompactSupport hvc.mul_right
    have hi0 : Integrable (fun p => v p * D0 p)
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      (continuous_mul_of_tsupport_subset hU hv.continuous hD0 hvU).integrable_of_hasCompactSupport
        hvc.mul_right
    simp only [Pi.add_apply, mul_add]
    rw [integral_add hi1 hi0]
    rw [hW Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ D hflat c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁
      hx₁ v hv hvc hvU]
    rw [integral_mul_deriv_chartValue_kernel_right hRo hRl x₁ c₀ h₀ hs₀x hv hvc
      (fun p hp => hscal p (hvU hp))]
    simp only [c₀.chartValue_of_mem _ (interior_subset h₀)]
    exact add_neg_cancel _
  have key := eq_zero_of_forall_integral_mul_eq_zero (c₀.metric s₀) hU
    (hD1.continuousOn.add hD0) hint hx₀
  rw [← hd₁.deriv, ← hd₀.deriv]
  exact key

end RicciFlow.Bamler.Structure
