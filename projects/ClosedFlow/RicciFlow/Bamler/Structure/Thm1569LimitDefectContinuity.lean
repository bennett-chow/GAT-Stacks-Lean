/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FourLimitRouteCloser
import RicciFlow.Bamler.Structure.TimeDepTransportCharacteristicProof
import RicciFlow.Bamler.Structure.FrameDefectHessJetProof
import RicciFlow.Bamler.Structure.Thm1569KernelWeakSmallLeaves
import RicciFlow.Geometry.Operator.Gradient.Support
import RicciFlow.Analysis.IntegralKernel.ManifoldCompactSupportSmoothing

/-! # (Lc-Λ): continuity of the limit translation defect (J761)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), (15.71) by the limit-level route (J744, J752).

## Task 1: the box-2.18 closer with (T-G-E) and (T-c1) discharged

`thm1569_four_coneALE_limitRoute'`: Theorem 15.69 at `Δ = 4` in every dimension over (L-mass),
(Lc-Λ) and `hP`: (T-G-E) is J743's proved `timeDepTransportCharacteristic`, (T-c1) is J758's
proved `frameDefectJetNaturality`, and (L-conc) is `thm1569LimitDefectMassConc_of_continuousAt`
(J752).

## Task 2: (Lc-Λ), proved

`Λ(q) = τ₁ (A(q) - B(q)) + τ₀ D(q)` with
* `A(q) = ∂_σ U(c₁(q, σ))|_{s₁}`: continuous, PROVED (`thm1569ReproducedTimeDerivContinuous`):
  `A(q) = ∫ v(p) ∂_σ K(c₁(q, σ); c₀(p, s₀))|_{s₁} dg_{s₀}`
  (`hasDerivAt_chartValue_thm1569ReproducedValue`), the integrand is jointly continuous
  (`continuous_deriv_chartValue_kernel_left_joint`, a first-variable derivative of the jointly
  smooth kernel) and supported in `supp v`, so `continuousOn_integral_of_compact_support`;
* `B(q) = ⟨∇f, ∇U⟩_{g_{s₁}}(c₁(q, s₁))`: continuous from smoothness of the two slice functions
  (`continuous_inner_gradientFun_of_contMDiff`); `f` is `thm1569PotentialSliceSmooth`, and `U`
  on the slice is (Lc-U) `thm1569ReproducedSliceSmooth` (proved,
  `ContMDiff.integral_smul_compact_support`);
* `D(q) = ∂_h u''^∞_h(c₁(q, s₁))|_{s₀}`: by (K-W-D) (`thm1569TransportedValueDeriv`, every `q`)
  `D(q) = ∫ ((∇f·∇v - R v) K(c₁(q, s₁); c₀(p, s₀)) + v ∂_σ K(c₁(q, s₁); c₀(p, σ))|_{s₀}) dg_{s₀}`;
  the integrand is jointly continuous (`continuous_deriv_chartValue_kernel_right_joint`, the
  second-variable time derivative of the jointly smooth kernel) since the scalar curvature of a
  chart slice is continuous ((Lc-R) `regularChartScalarContinuous`, from `metricScalar_smooth`),
  and it is supported in `supp v`.

* `thm1569LimitDefectContinuousAt_of_children`: (Lc-Λ) over (Lc-U) and (Lc-R);
* `thm1569LimitDefectContinuousAt`: (Lc-Λ), proved; `thm1569LimitDefectMassConc`: (L-conc),
  proved;
* `thm1569_four_coneALE_limitRoute''`: the box-2.18 closer over (L-mass) and `hP` only.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, unproved (g)-type Statement, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport` (direct import), `Thm1569TensorStatement` binder,
`pointedNashBasicProperties_on_interval`, `Thm1569PoleNashConvergenceStatement`,
`Thm1569PoleTopSingularNullStatement`, CSR binder, `hDevWA`, spine box, `d_s|ℛ = d_g` or
time-shift invariance is used.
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

/-! ## Task 1 -/

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (L-mass), (Lc-Λ), `hP`** (box 2.18 binder
shape): (T-c1) is J758's `frameDefectJetNaturality`; (T-G-E) is J743's
`timeDepTransportCharacteristic`; (L-conc) is `thm1569LimitDefectMassConc_of_continuousAt` over
(Lc-Λ). -/
theorem thm1569_four_coneALE_limitRoute'
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectMassZeroStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hΛ : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectContinuousAtStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_limitRoute frameDefectJetNaturality timeDepTransportCharacteristic hmass
    (fun n _ => thm1569LimitDefectMassConc_of_continuousAt (hΛ n)) hP

/-! ## Task 2: joint continuity of kernel time derivatives -/

section Kernel

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **`(q, p) ↦ ∂_σ K(c₁(q, σ); c₀(p, s₀))|_{s₁}` is continuous** for `s₀ < s₁ < T ∈ I`
(`contMDiffOn_regularPartHeatKernel_chartProd`; a first-variable derivative of a jointly smooth
function is continuous, `ContMDiffAt.fderiv_fst`). -/
theorem continuous_deriv_chartValue_kernel_left_joint (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (c₁ c₀ : F.RegularChart)
    {s₁ s₀ T : ℝ} (h₁ : s₁ ∈ interior c₁.times) (h₀ : s₀ ∈ interior c₀.times) (hT : T ∈ I)
    (hs₁T : s₁ < T) (h01 : s₀ < s₁) :
    Continuous fun z : c₁.Carrier × c₀.Carrier => deriv (fun σ => c₁.chartValue (fun x =>
      F.regularPartHeatKernel x (c₀.toSpaceTime (z.2, ⟨s₀, interior_subset h₀⟩))) σ z.1) s₁ := by
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  let V : Set ℝ := {σ | σ ∈ c₁.openTimes ∧ σ < T} ∩ Ioi s₀
  have hV : IsOpen V :=
    (_root_.Bamler.MetricFlow.isOpen_openTimes_inter_Iio hI hIl c₁ T hT).inter isOpen_Ioi
  have hsV : s₁ ∈ V := ⟨⟨hO₁, hs₁T⟩, h01⟩
  let G : ℝ × (c₁.Carrier × c₀.Carrier) → ℝ := fun q => c₁.chartValue (fun x =>
    F.regularPartHeatKernel x (c₀.toSpaceTime (q.2.2, ⟨s₀, interior_subset h₀⟩))) q.1 q.2.1
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 c₁.dim).prod (𝓡 c₀.dim))) 𝓘(ℝ, ℝ) ∞ G
      (V ×ˢ univ) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl c₁ c₀ hT
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 c₁.dim).prod (𝓡 c₀.dim)))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : ℝ × (c₁.Carrier × c₀.Carrier) => ((q.1, q.2.1), (s₀, q.2.2))) :=
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_snd))
    refine (hj.comp hι.contMDiffOn ?_).congr ?_
    · rintro ⟨σ, z⟩ ⟨⟨⟨hσ, hσT⟩, hσ0⟩, -⟩
      exact ⟨hσ, hO₀, hσ0, hσT⟩
    · rintro ⟨σ, z⟩ -
      simp only [Function.comp_apply, G, c₀.chartValue_of_mem _ (interior_subset h₀)]
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hmem : (s₁, z) ∈ V ×ˢ (univ : Set (c₁.Carrier × c₀.Carrier)) := ⟨hsV, mem_univ z⟩
  have h := ((hG.contMDiffAt ((hV.prod isOpen_univ).mem_nhds hmem)).fderiv_fst
    (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  exact h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

/-- **`(q, p) ↦ ∂_σ K(c₁(q, s₁); c₀(p, σ))|_{s₀}` is continuous**, and so is
`(q, p) ↦ K(c₁(q, s₁); c₀(p, s₀))`, for `s₀ < s₁ < T ∈ I` (second-variable time derivative of
the jointly smooth kernel). -/
theorem continuous_deriv_chartValue_kernel_right_joint (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (c₁ c₀ : F.RegularChart)
    {s₁ s₀ T : ℝ} (h₁ : s₁ ∈ interior c₁.times) (h₀ : s₀ ∈ interior c₀.times) (hT : T ∈ I)
    (hs₁T : s₁ < T) (h01 : s₀ < s₁) :
    (Continuous fun z : c₁.Carrier × c₀.Carrier => deriv (fun σ => c₀.chartValue
      (F.regularPartHeatKernel (c₁.toSpaceTime (z.1, ⟨s₁, interior_subset h₁⟩))) σ z.2) s₀) ∧
    Continuous fun z : c₁.Carrier × c₀.Carrier => c₀.chartValue
      (F.regularPartHeatKernel (c₁.toSpaceTime (z.1, ⟨s₁, interior_subset h₁⟩))) s₀ z.2 := by
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  let V : Set ℝ := {σ | σ ∈ c₀.openTimes ∧ σ < s₁}
  have hV : IsOpen V :=
    _root_.Bamler.MetricFlow.isOpen_openTimes_inter_Iio hI hIl c₀ s₁ (c₁.times_subset hO₁.1)
  have hsV : s₀ ∈ V := ⟨hO₀, h01⟩
  let G : ℝ × (c₁.Carrier × c₀.Carrier) → ℝ := fun q => c₀.chartValue
    (F.regularPartHeatKernel (c₁.toSpaceTime (q.2.1, ⟨s₁, interior_subset h₁⟩))) q.1 q.2.2
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 c₁.dim).prod (𝓡 c₀.dim))) 𝓘(ℝ, ℝ) ∞ G
      (V ×ˢ univ) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl c₁ c₀ hT
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 c₁.dim).prod (𝓡 c₀.dim)))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : ℝ × (c₁.Carrier × c₀.Carrier) => ((s₁, q.2.1), (q.1, q.2.2))) :=
      (contMDiff_const.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
    refine (hj.comp hι.contMDiffOn ?_).congr ?_
    · rintro ⟨σ, z⟩ ⟨⟨hσ, hσ1⟩, -⟩
      exact ⟨hO₁, hσ, hσ1, hs₁T⟩
    · rintro ⟨σ, z⟩ -
      simp only [Function.comp_apply, G, c₁.chartValue_of_mem _ (interior_subset h₁)]
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, continuous_iff_continuousAt.2 fun z => ?_⟩
  · have hmem : (s₀, z) ∈ V ×ˢ (univ : Set (c₁.Carrier × c₀.Carrier)) := ⟨hsV, mem_univ z⟩
    have h := ((hG.contMDiffAt ((hV.prod isOpen_univ).mem_nhds hmem)).fderiv_fst
      (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))
    exact h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  · have hmem : (s₀, z) ∈ V ×ˢ (univ : Set (c₁.Carrier × c₀.Carrier)) := ⟨hsV, mem_univ z⟩
    have h := (hG.contMDiffAt ((hV.prod isOpen_univ).mem_nhds hmem)).continuousAt
    exact h.comp (continuousAt_const.prodMk continuousAt_id)

end Kernel

/-! ## Task 2: the children -/

/-- **(Lc-A), the time part, as a statement**: `q ↦ ∂_σ U(c₁(q, σ))|_{s₁}` is continuous,
`U = thm1569ReproducedValue … v`, for `s₀ < s₁ < T ∈ I`. -/
def Thm1569ReproducedTimeDerivContinuousStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ T : ℝ), s₁ ∈ interior c₁.times →
      ∀ h₀ : s₀ ∈ interior c₀.times, T ∈ I → s₁ < T → s₀ < s₁ →
      ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
        Continuous fun q => deriv (fun σ => c₁.chartValue
          (thm1569ReproducedValue F c₀ (interior_subset h₀) v) σ q) s₁

/-- **(Lc-A), proved.** `A(q) = ∫ v(p) ∂_σ K(c₁(q, σ); c₀(p, s₀))|_{s₁} dg_{s₀}`; the integrand is
jointly continuous and vanishes off `supp v`. -/
theorem thm1569ReproducedTimeDerivContinuous :
    Thm1569ReproducedTimeDerivContinuousStatement.{u} := by
  intro I F hI hIl c₁ c₀ s₁ s₀ T h₁ h₀ hT hs₁T h01 v hv hvc
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have heq : (fun q => deriv (fun σ => c₁.chartValue
      (thm1569ReproducedValue F c₀ (interior_subset h₀) v) σ q) s₁) =
      fun q => ∫ p, v p * deriv (fun σ => c₁.chartValue (fun x =>
          F.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ q) s₁
        ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) := by
    funext q
    exact (hasDerivAt_chartValue_thm1569ReproducedValue hI hIl c₁ c₀ h₁ h₀ hT hs₁T h01 q hv
      hvc).deriv
  rw [heq, ← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (k := tsupport v) hvc ?_ ?_
  · exact ((hv.continuous.comp continuous_snd).mul
      (continuous_deriv_chartValue_kernel_left_joint hI hIl c₁ c₀ h₁ h₀ hT hs₁T h01)).continuousOn
  · intro q p _ hp
    simp only [image_eq_zero_of_notMem_tsupport hp, zero_mul]

/-- **(Lc-U): the reproduced value is smooth on a later chart slice.** For `s₀ < s₁ < T ∈ I`
and a compactly supported smooth `v` on the carrier of `c₀`, `q ↦ U(c₁(q, s₁))` is smooth,
`U(x) = ∫ v(p) K(x; c₀(p, s₀)) dg_{s₀}(p)`.

*Why true.* `(q, p) ↦ K(c₁(q, s₁); c₀(p, s₀))` is jointly smooth
(`contMDiffOn_regularPartHeatKernel_chartProd`), `v` is compactly supported, so in a chart of
`c₁` every `q`-derivative passes under the integral (`hasFDerivAt_integral_smul_compact_support`,
iterated; `ContMDiff.integral_smul_compact_support`). -/
def Thm1569ReproducedSliceSmoothStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ T : ℝ) (h₁ : s₁ ∈ interior c₁.times)
      (h₀ : s₀ ∈ interior c₀.times), T ∈ I → s₁ < T → s₀ < s₁ →
      ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
        ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ (fun q => thm1569ReproducedValue F c₀
          (interior_subset h₀) v (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩)))

/-- **(Lc-R): the scalar curvature of a regular chart slice is continuous.**

*Why true.* `g_s` is a smooth Riemannian metric on the carrier; `R = tr_g Ric` is built from the
second derivatives of the metric coefficients in charts, which are continuous
(`metricScalar_smooth`). -/
def RegularChartScalarContinuousStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I) (c : F.RegularChart) (s : ℝ),
    Continuous (metricScalarAt (c.metric s))

/-- **(Lc-R), proved**: `metricScalar_smooth`. -/
theorem regularChartScalarContinuous : RegularChartScalarContinuousStatement.{u} :=
  fun _ _ c s => (metricScalar_smooth (c.metric s)).continuous

/-- **(Lc-U), proved**: `(q, p) ↦ K(c₁(q, s₁); c₀(p, s₀))` is smooth on
`carrier₁ × carrier₀` (`contMDiffOn_regularPartHeatKernel_chartProd`), and a smooth kernel
against a compactly supported continuous weight integrates to a smooth function
(`ContMDiff.integral_smul_compact_support`). -/
theorem thm1569ReproducedSliceSmooth : Thm1569ReproducedSliceSmoothStatement.{u} := by
  intro I F hI hIl c₁ c₀ s₁ s₀ T h₁ h₀ hT hs₁T h01 v hv hvc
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
  have hk : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞
      (fun z : c₁.Carrier × c₀.Carrier => F.regularPartHeatKernel
        (c₁.toSpaceTime (z.1, ⟨s₁, interior_subset h₁⟩))
        (c₀.toSpaceTime (z.2, ⟨s₀, interior_subset h₀⟩))) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl c₁ c₀ hT
    have hι : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun z : c₁.Carrier × c₀.Carrier => ((s₁, z.1), (s₀, z.2))) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd)
    refine contMDiffOn_univ.1 ((hj.comp hι.contMDiffOn
      fun _ _ => ⟨hO₁, hO₀, h01, hs₁T⟩).congr ?_)
    rintro z -
    simp only [Function.comp_apply, c₁.chartValue_of_mem _ (interior_subset h₁),
      c₀.chartValue_of_mem _ (interior_subset h₀)]
  have h := ContMDiff.integral_smul_compact_support
    (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) _ hk v hv.continuous hvc
  simp only [smul_eq_mul] at h
  exact h

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(Lc-D) over (Lc-R)**: the `h`-derivative of the transported value at `c₁(q, s₁)` is
continuous in `q`, from (K-W-D) at every `q` and continuity of compactly supported parameter
integrals. -/
theorem thm1569TransportedDerivContinuous_of_scalar
    (hR : RegularChartScalarContinuousStatement.{u}) [NeZero (Module.finrank ℝ E)]
    (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hWS : Thm1569WindowSetting Z φ R C)
    (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0) (W : ℝ) (hCB : Thm1569CaseB E R x₀ W)
    (hsol : Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀)
    (hsc : Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W)
    (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times) (h01 : s₀ < s₁) (h1x : s₁ < x₀.time)
    (v : c₀.Carrier → ℝ) (hv : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v)
    (Wt : ℝ → c₀.Carrier → ℝ)
    (hWt : Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt) :
    Continuous fun q => deriv (fun h => thm1569TransportedValue R.flow c₀ Wt h
      (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) s₀ := by
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have heq := fun q => thm1569TransportedValueDeriv (E := E) Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB
    hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x q v hv hvc Wt hWt
  rw [show (fun q => deriv (fun h => thm1569TransportedValue R.flow c₀ Wt h
      (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) s₀) = _ from funext heq,
    ← continuousOn_univ]
  have hf0 := thm1569PotentialSliceSmooth (E := E) Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc
    c₀ s₀ h₀ (h01.trans h1x)
  have ha : Continuous fun p => (c₀.metric s₀).inner p
      (gradientFun (c₀.metric s₀) (fun q => thm1569Potential R.flow
        (Module.finrank ℝ E) x₀ (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p)
      (gradientFun (c₀.metric s₀) v p) - metricScalarAt (c₀.metric s₀) p * v p :=
    (continuous_inner_gradientFun_of_contMDiff (c₀.metric s₀) hf0 hv).sub
      ((hR _ R.flow c₀ s₀).mul hv.continuous)
  obtain ⟨hD, hK⟩ := continuous_deriv_chartValue_kernel_right_joint hRo hRl c₁ c₀ h₁ h₀
    x₀.time.2 h1x h01
  refine continuousOn_integral_of_compact_support (k := tsupport v) hvc ?_ ?_
  · exact (((ha.comp continuous_snd).mul hK).add
      ((hv.continuous.comp continuous_snd).mul hD)).continuousOn
  · intro q p _ hp
    simp only [image_eq_zero_of_notMem_tsupport hp,
      RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport _ hp, map_zero,
      mul_zero, sub_zero, zero_mul, add_zero]

/-! ## Task 2: the glue -/

/-- **(Lc-Λ) over (Lc-U) and (Lc-R).** `Λ = τ₁ (A - B) + τ₀ D` with `A` continuous
(`thm1569ReproducedTimeDerivContinuous`), `B = ⟨∇f, ∇U⟩` continuous from the smooth slices
(`thm1569PotentialSliceSmooth`, (Lc-U)), `D` continuous
(`thm1569TransportedDerivContinuous_of_scalar` over (Lc-R)). -/
theorem thm1569LimitDefectContinuousAt_of_children
    (hU : Thm1569ReproducedSliceSmoothStatement.{u})
    (hR : RegularChartScalarContinuousStatement.{u}) :
    Thm1569LimitDefectContinuousAtStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    Wt hWt
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have hA := thm1569ReproducedTimeDerivContinuous _ R.flow hRo hRl c₁ c₀ s₁ s₀ x₀.time h₁ h₀
    x₀.time.2 h1x h01 v hv hvc
  have hf1 := thm1569PotentialSliceSmooth (E := E) Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc
    c₁ s₁ h₁ h1x
  have hU1 := hU _ R.flow hRo hRl c₁ c₀ s₁ s₀ x₀.time h₁ h₀ x₀.time.2 h1x h01 v hv hvc
  have hB := continuous_inner_gradientFun_of_contMDiff (c₁.metric s₁) hf1 hU1
  have hD := thm1569TransportedDerivContinuous_of_scalar hR Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB
    hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc Wt hWt
  unfold thm1569LimitTranslationDefect
  exact ((continuousAt_const.mul (hA.continuousAt.sub hB.continuousAt)).add
    (continuousAt_const.mul hD.continuousAt))

/-- **(Lc-Λ), proved**: `Λ` is continuous at `p₁` ((Lc-U), (Lc-R) proved). -/
theorem thm1569LimitDefectContinuousAt : Thm1569LimitDefectContinuousAtStatement.{u} E :=
  thm1569LimitDefectContinuousAt_of_children thm1569ReproducedSliceSmooth
    regularChartScalarContinuous

/-- **(L-conc), proved**: `thm1569LimitDefectMassConc_of_continuousAt` over the proved (Lc-Λ). -/
theorem thm1569LimitDefectMassConc : Thm1569LimitDefectMassConcStatement.{u} E :=
  thm1569LimitDefectMassConc_of_continuousAt thm1569LimitDefectContinuousAt

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (L-mass), `hP`** (box 2.18 binder shape):
(T-c1), (T-G-E) and (Lc-Λ) are proved. -/
theorem thm1569_four_coneALE_limitRoute''
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectMassZeroStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_limitRoute' hmass (fun _ _ => thm1569LimitDefectContinuousAt) hP

end RicciFlow.Bamler.Structure
