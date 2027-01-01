/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import RicciFlow.Analysis.Heat.StaticHeatPDEConjugate
import RicciFlow.Analysis.Heat.Evolving.KernelGeneratorIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Analysis.Integration.Measure.Family.Continuity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator

/-!
# The conjugate heat equation along an evolving family

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, second half, evolving case: conjugate heat flows correspond to measures
`v_t dg_t` where `v` solves the conjugate heat equation (journal (3.10))
`-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v`. The trace term is the time derivative of the
volume form; it is the contract's `volumeRateWithin` (sign `-a_s K` in `∂ₛK`).

Let `K` satisfy the evolving heat-kernel contract `IsEvolvingHeatKernel g a b K` (heat-kernel
existence, unproved). This file is the analytic layer on the manifold.

- `IsConjugateHeatOn g c d v`: classical solutions of the conjugate heat equation on `[c, d]`
  (joint smoothness at open times, joint continuity on the closed slab, smooth slices, and the
  pointwise equation at open times).
- `conjugateKernelDensity K μ t s y = ∫ K(x, t; y, s) dμ(x)`: the backward evolution of a
  finite measure `μ` given at time `t`. `timeKernel_comp_eq_withDensity_conjugateKernelDensity`:
  `κ_{s,t} ∘ μ = V(s, ·) dg_s`. `isConjugateHeatOn_conjugateKernelDensity`: `V` solves the
  conjugate heat equation on every `[c, d]` with `a ≤ c ≤ d < t` (the derivative is the
  contract's adjoint equation; the Laplacian passes through the integral by
  `scalarGenerator_integral_mul`).
- `timeKernel_comp_withDensity_of_isConjugateHeatOn`: **duality**. If `v` solves the conjugate
  heat equation on `[s, t]` with `v ≥ 0`, then `κ_{s,t} ∘ (v_t dg_t) = v_s dg_s`. The proof
  differentiates `r ↦ ∫ (∫ φ dν_{·,r;s}) v_r dg_r`, which is constant by the heat equation, the
  conjugate heat equation, the first variation of the volume and Green's second identity. Here
  the smoothness of the metric family on `[a, b]` is used.
-/

open MeasureTheory ProbabilityTheory Set Filter Function Bundle
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open DifferentialGeometry.Integral.DivergenceTheorem
  (green_second_integral_smul_laplacian_sub_eq_zero)
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix)
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

section Classical

/-- **Classical solutions of the conjugate heat equation** `-∂_t v = Δ_{g_t} v +
(1/2) tr_{g_t}(∂_t g_t) v` on `[c, d]`: joint smoothness at open times, joint continuity on the
closed slab, smooth slices, and the pointwise equation at open times. -/
structure IsConjugateHeatOn (g : ℝ → SmoothRiemannianMetric I M) (c d : ℝ) (v : ℝ → M → ℝ) :
    Prop where
  /-- Joint smoothness at open times. -/
  jointSmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => v q.1 q.2)
    (Ioo c d ×ˢ univ)
  /-- Joint continuity on the closed slab. -/
  jointCont : ContinuousOn (fun q : ℝ × M => v q.1 q.2) (Icc c d ×ˢ univ)
  /-- Smooth slices at all times of the closed interval. -/
  sliceSmooth : ∀ t ∈ Icc c d, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t)
  /-- The conjugate heat equation at open times. -/
  equation : ∀ t ∈ Ioo c d, ∀ x, HasDerivAt (fun r => v r x)
    (-sliceLaplacian g t (v t) x - (1 / 2) * traceTimeDerivMetric I g t x * v t x) t

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- **Congruence** of classical conjugate heat solutions. -/
theorem IsConjugateHeatOn.congr {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ}
    {v w : ℝ → M → ℝ} (hv : IsConjugateHeatOn g c d v) (hvw : ∀ t ∈ Icc c d, v t = w t) :
    IsConjugateHeatOn g c d w := by
  obtain ⟨hjs, hjc, hss, heq⟩ := hv
  have hpt : ∀ q ∈ Icc c d ×ˢ (univ : Set M), v q.1 q.2 = w q.1 q.2 :=
    fun q hq => congrFun (hvw q.1 hq.1) q.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hjs.congr fun q hq => (hpt q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩).symm
  · exact hjc.congr fun q hq => (hpt q hq).symm
  · intro t ht
    rw [← hvw t ht]
    exact hss t ht
  · intro t ht x
    have h := heq t ht x
    rw [hvw t (Ioo_subset_Icc_self ht)] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (congrFun (hvw r (Ioo_subset_Icc_self hr)) x).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- **Restriction** of classical conjugate heat solutions to a smaller closed interval. -/
theorem IsConjugateHeatOn.mono {g : ℝ → SmoothRiemannianMetric I M} {c d c' d' : ℝ}
    {v : ℝ → M → ℝ} (hv : IsConjugateHeatOn g c d v) (hc : c ≤ c') (hd : d' ≤ d) :
    IsConjugateHeatOn g c' d' v where
  jointSmooth := hv.jointSmooth.mono (prod_mono (Ioo_subset_Ioo hc hd) subset_rfl)
  jointCont := hv.jointCont.mono (prod_mono (Icc_subset_Icc hc hd) subset_rfl)
  sliceSmooth t ht := hv.sliceSmooth t (Icc_subset_Icc hc hd ht)
  equation t ht x := hv.equation t (Ioo_subset_Ioo hc hd ht) x

end Classical

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

section KernelSmooth

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P]
  [ChartedSpace HP P]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
/-- The contract kernel composed with a smooth map into its domain is smooth on open sets. -/
theorem contMDiffOn_kernelUncurry_comp (hK : KernelSmoothOn (I := I) K a b)
    {ι : P → (ℝ × M) × (ℝ × M)}
    (hι : ContMDiff IP ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞ ι) {S : Set P}
    (hS : IsOpen S) (hmaps : MapsTo ι S (kernelDomain M a b)) :
    ContMDiffOn IP 𝓘(ℝ, ℝ) ∞ (fun p => kernelUncurry K (ι p)) S := by
  intro p hp
  obtain ⟨U, hU, F, hF, hEq⟩ := hK (ι p) (hmaps hp)
  have hcomp : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ (F ∘ ι) p :=
    (hF.contMDiffAt hU).comp p hι.contMDiffAt
  refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hS.mem_nhds hp, hι.continuous.continuousAt.preimage_mem_nhds hU]
    with q hqS hqU
  exact (hEq ⟨hqU, hmaps hqS⟩).symm

end KernelSmooth

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
/-- At fixed times `a ≤ s < t ≤ b` the kernel is smooth in `(y, x)` (earlier point first). -/
theorem contMDiff_kernel_earlier_later (hK : KernelSmoothOn (I := I) K a b) {s t : ℝ}
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun q : M × M => K q.2 t q.1 s) := by
  have hι : ContMDiff (I.prod I) ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
      (fun q : M × M => ((t, q.2), (s, q.1))) :=
    (contMDiff_const.prodMk contMDiff_snd).prodMk (contMDiff_const.prodMk contMDiff_fst)
  exact contMDiffOn_univ.mp (contMDiffOn_kernelUncurry_comp hK hι isOpen_univ
    fun _ _ => ⟨has, hst, htb⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
/-- For a fixed later time `t ≤ b`, the kernel is jointly smooth in `((s, y), x)` for
`a < s < t`. -/
theorem contMDiffOn_kernel_earlierTime (hK : KernelSmoothOn (I := I) K a b) {t : ℝ}
    (htb : t ≤ b) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × M => K p.2 t p.1.2 p.1.1) ((Ioo a t ×ˢ univ) ×ˢ univ) := by
  have hι : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
      (fun p : (ℝ × M) × M => ((t, p.2), (p.1.1, p.1.2))) :=
    (contMDiff_const.prodMk contMDiff_snd).prodMk
      (contMDiff_fst.fst.prodMk contMDiff_fst.snd)
  exact contMDiffOn_kernelUncurry_comp hK hι ((isOpen_Ioo.prod isOpen_univ).prod isOpen_univ)
    fun p hp => ⟨hp.1.1.1.le, hp.1.1.2, htb⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
/-- For a fixed later time `t ≤ b` and earlier point `y`, the kernel is jointly smooth in
`(s, x)` for `a < s < t`. -/
theorem contMDiffOn_kernel_earlierTime_point (hK : KernelSmoothOn (I := I) K a b) {t : ℝ}
    (htb : t ≤ b) (y : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => K p.2 t y p.1)
      (Ioo a t ×ˢ univ) := by
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
      (fun p : ℝ × M => ((t, p.2), (p.1, y))) :=
    (contMDiff_const.prodMk contMDiff_snd).prodMk (contMDiff_fst.prodMk contMDiff_const)
  exact contMDiffOn_kernelUncurry_comp hK hι (isOpen_Ioo.prod isOpen_univ)
    fun p hp => ⟨hp.1.1.le, hp.1.2, htb⟩

section Density

/-- **The backward evolution of a measure.** For a finite measure `μ` given at time `t`,
`V(s, y) = ∫ K(x, t; y, s) dμ(x)` is the density at time `s` of `κ_{s,t} ∘ μ`. -/
def conjugateKernelDensity (K : KernelFunction M) (μ : Measure M) (t s : ℝ) (y : M) : ℝ :=
  ∫ x, K x t y s ∂μ

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The backward evolution of a measure is nonnegative. -/
theorem conjugateKernelDensity_nonneg (hK : IsEvolvingHeatKernel g a b K) (μ : Measure M)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    0 ≤ conjugateKernelDensity K μ t s y :=
  integral_nonneg fun x => (hK.positive s t has hst htb x y).le

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- At fixed times the kernel is integrable in its later point against a finite measure. -/
theorem integrable_kernel_later (hK : IsEvolvingHeatKernel g a b K) (μ : Measure M)
    [IsFiniteMeasure μ] {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    Integrable (fun x => K x t y s) μ := by
  have := borelSpace_borelOf M
  exact ((continuous_of_kernelSmoothOn hK.smooth has hst htb).comp
    (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **The conjugate evolution of a measure has the backward density.** For `a ≤ s < t ≤ b` and
a finite measure `μ`, `κ_{s,t} ∘ μ = V(s, ·) dg_s` with `V(s, y) = ∫ K(x, t; y, s) dμ(x)`. -/
theorem timeKernel_comp_eq_withDensity_conjugateKernelDensity
    (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (μ : Measure M) [IsFiniteMeasure μ] :
    timeKernel (sliceVolume g) K s t ∘ₘ μ = (sliceVolume g s).withDensity
      (fun y => ENNReal.ofReal (conjugateKernelDensity K μ t s y)) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), withDensity_apply _ hA]
  have hrow (x : M) : timeKernel (sliceVolume g) K s t x A =
      ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s := by
    rw [timeKernel_eq_withDensity hK has hst htb, withDensity_apply _ hA]
  simp_rw [hrow]
  have hmeas : Measurable (Function.uncurry fun x y => ENNReal.ofReal (K x t y s)) :=
    (continuous_of_kernelSmoothOn hK.smooth has hst htb).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [conjugateKernelDensity, ofReal_integral_eq_lintegral_ofReal
    (integrable_kernel_later hK μ has hst htb y)
    (ae_of_all _ fun x => (hK.positive s t has hst htb x y).le)]

omit [NeZero (Module.finrank ℝ E)] in
/-- **The backward evolution of a measure solves the conjugate heat equation** on every
`[c, d]` with `a ≤ c` and `d < t ≤ b`: `-∂_s V = Δ_{g_s} V + (1/2) tr_{g_s}(∂_s g_s) V`. -/
theorem isConjugateHeatOn_conjugateKernelDensity (hK : IsEvolvingHeatKernel g a b K)
    (μ : Measure M) [IsFiniteMeasure μ] {c d t : ℝ} (hac : a ≤ c) (hdt : d < t) (htb : t ≤ b) :
    IsConjugateHeatOn g c d (fun s => conjugateKernelDensity K μ t s) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hdom (q : (ℝ × M) × M) (hq : q.1.1 ∈ Icc c d) :
      ((t, q.2), (q.1.1, q.1.2)) ∈ kernelDomain M a b :=
    ⟨hac.trans hq.1, hq.2.trans_lt hdt, htb⟩
  have hcont : ContinuousOn (fun q : (ℝ × M) × M => K q.2 t q.1.2 q.1.1)
      ((Icc c d ×ˢ univ) ×ˢ univ) := by
    have hι : Continuous (fun q : (ℝ × M) × M => ((t, q.2), (q.1.1, q.1.2))) :=
      (continuous_const.prodMk continuous_snd).prodMk
        (continuous_fst.fst.prodMk continuous_fst.snd)
    exact (continuousOn_kernelUncurry hK.smooth).comp hι.continuousOn
      fun q hq => hdom q hq.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ContMDiffOn.integral_smul_continuous (isOpen_Ioo.prod isOpen_univ) μ
      (fun p : (ℝ × M) × M => K p.2 t p.1.2 p.1.1)
      (contMDiffOn_kernel_earlierTime hK.smooth htb) (fun _ => (1 : ℝ)) continuous_const
    refine (h.mono (prod_mono (Ioo_subset_Ioo hac hdt.le) subset_rfl)).congr fun q _ => ?_
    simp [conjugateKernelDensity]
  · obtain ⟨C, hC⟩ :=
      ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ).exists_bound_of_continuousOn hcont
    refine continuousOn_of_dominated (bound := fun _ => C) (fun q hq => ?_)
      (fun q hq => ae_of_all _ fun x => hC (q, x) ⟨hq, mem_univ x⟩) (integrable_const C)
      (ae_of_all _ fun x => ?_)
    · exact ((continuous_of_kernelSmoothOn hK.smooth (hac.trans hq.1.1)
        (hq.1.2.trans_lt hdt) htb).comp
          (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun q hq => ⟨hq, mem_univ x⟩
  · intro r hr
    have h := ContMDiff.integral_smul_continuous μ (fun q : M × M => K q.2 t q.1 r)
      (contMDiff_kernel_earlier_later hK.smooth (hac.trans hr.1) (hr.2.trans_lt hdt) htb)
      (fun _ => (1 : ℝ)) continuous_const
    convert h using 1
    funext y
    simp [conjugateKernelDensity]
  · intro r hr y
    have hrt : r ∈ Ioo a t := ⟨hac.trans_lt hr.1, hr.2.trans hdt⟩
    have hrb : r ∈ Ioo a b := ⟨hrt.1, hrt.2.trans_le htb⟩
    have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => K p.2 t y p.1)
        (Ioo a t ×ˢ univ) := contMDiffOn_kernel_earlierTime_point hK.smooth htb y
    have hT : IsOpen (Ioo a t) := isOpen_Ioo
    have hfd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
        (fun p : ℝ × M => fderiv ℝ (fun v => K p.2 t y v) p.1) (Ioo a t ×ˢ univ) := by
      intro p hp
      exact ((hf.contMDiffAt ((hT.prod isOpen_univ).mem_nhds hp)).fderiv_fst
        (m := ∞) (by simp)).contMDiffWithinAt
    have htime := hasFDerivAt_integral_compactOn μ hT (fun v x => K x t y v)
      (fun v x => fderiv ℝ (fun w => K x t y w) v) hf.continuousOn hfd.continuousOn
      (fun v hv x => by
        have hs := (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
          (fun _ hp => ⟨hp, mem_univ x⟩)).contDiffOn.contDiffAt (hT.mem_nhds hv)
        exact (hs.differentiableAt (by simp)).hasFDerivAt) r hrt
    have hcD : Continuous (fun x => fderiv ℝ (fun v => K x t y v) r) :=
      hfd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hrt, mem_univ x⟩)
    have hiD := integrableOn_univ.mp (hcD.continuousOn.integrableOn_compact (μ := μ)
      isCompact_univ)
    have hd : HasDerivAt (fun v => ∫ x, K x t y v ∂μ)
        (∫ x, deriv (fun v => K x t y v) r ∂μ) r := by
      have h := htime.hasDerivAt
      rw [ContinuousLinearMap.integral_apply hiD] at h
      exact h
    have hderiv (x : M) : deriv (fun v => K x t y v) r =
        -sliceLaplacian g r (fun z => K x t z r) y -
          (1 / 2) * traceTimeDerivMetric I g r y * K x t y r := by
      have h := (hK.adjoint r t hrt.1.le hrt.2 htb x y).hasDerivAt (Icc_mem_nhds hrt.1 hrt.2)
      rw [volumeRateWithin_eq_half_traceTimeDerivMetric g hrb y] at h
      exact h.deriv
    have hks : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun q : M × M => K q.2 t q.1 r)
        (univ ×ˢ univ) := by
      rw [univ_prod_univ]
      exact (contMDiff_kernel_earlier_later hK.smooth hrt.1.le hrt.2 htb).contMDiffOn
    obtain ⟨hgi1, hgi2⟩ := scalarGenerator_integral_mul (g r) 0 μ isOpen_univ
      (fun q : M × M => K q.2 t q.1 r) hks (fun _ => (1 : ℝ)) continuous_const (mem_univ y)
    have hlap : sliceLaplacian g r (fun y' => conjugateKernelDensity K μ t r y') y =
        ∫ x, sliceLaplacian g r (fun z => K x t z r) y ∂μ := by
      simpa only [scalarGenerator, Pi.zero_apply, zero_mul, sub_zero, one_mul, sliceLaplacian,
        conjugateKernelDensity] using hgi2
    have hlapi : Integrable (fun x => sliceLaplacian g r (fun z => K x t z r) y) μ := by
      simpa only [scalarGenerator, Pi.zero_apply, zero_mul, sub_zero, one_mul,
        sliceLaplacian] using hgi1
    refine hd.congr_deriv ?_
    rw [integral_congr_ae (ae_of_all _ hderiv),
      integral_sub (f := fun x => -sliceLaplacian g r (fun z => K x t z r) y) hlapi.neg
        ((integrable_kernel_later hK μ hrt.1.le hrt.2 htb y).const_mul _),
      integral_neg, integral_const_mul, hlap]
    rfl

end Density

section Duality

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
/-- Integrals against a composite measure `κ ∘ μ`. -/
private theorem integral_measure_comp (κ : Kernel M M) (μ : Measure M) {f : M → ℝ}
    (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf]
  simp

omit [NeZero (Module.finrank ℝ E)] in
/-- **Duality between the heat and the conjugate heat equation.** Let `g` be smooth on `[a, b]`,
`a ≤ s < t ≤ b`, `v` a classical solution of the conjugate heat equation on `[s, t]` and `φ`
continuous. Then `∫ φ v_s dg_s = ∫ (∫ φ dν_{·,t;s}) v_t dg_t`. -/
theorem integral_mul_eq_of_isConjugateHeatOn (hK : IsEvolvingHeatKernel g a b K) (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) {s t : ℝ} (has : a ≤ s)
    (hst : s < t) (htb : t ≤ b) {v : ℝ → M → ℝ} (hv : IsConjugateHeatOn g s t v)
    {φ : M → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x * v s x ∂sliceVolume g s =
      ∫ x, kernelEvolution g K s φ t x * v t x ∂sliceVolume g t := by
  have := borelSpace_borelOf M
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  have hsol := hK.solvesContinuousData s hs φ hφ
  have hsm := hK.smoothPositiveTimeData s hs φ hφ
  set P := kernelEvolution g K s φ with hP
  set Φ : ℝ → ℝ := fun r => ∫ x, P r x * v r x ∂riemannianMeasureFamily g r with hΦ
  have hsub : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo has htb
  -- continuity on the closed interval
  have hΦc : ContinuousOn Φ (Icc s t) := by
    refine integral_family_cont isCompact_Icc (fun α i j =>
      (hg.chartGramMatrix_continuousOn_carrier α i j).mono
        (prod_mono (Icc_subset_Icc has htb) subset_rfl)) ?_
    exact (hsol.continuous.mono (prod_mono (Icc_subset_Icc le_rfl htb) subset_rfl)).mul
      hv.jointCont
  -- the derivative vanishes at open times
  have hPs (r : ℝ) (hr : r ∈ Ioo s t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (P r) := by
    intro x
    have hin : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun y : M => (r, y) :=
      contMDiff_const.prodMk contMDiff_id
    have hr' : r ∈ Ioc s b := ⟨hr.1, hr.2.le.trans htb⟩
    exact ((hsm (r, x) ⟨hr', mem_univ _⟩).comp x (hin x).contMDiffWithinAt
      (fun y _ => ⟨hr', mem_univ _⟩)).contMDiffAt univ_mem
  have hΦd (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt Φ 0 r := by
    have hG : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
          (Ioo s t ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := fun α i j =>
      MetricFamilySmoothOn.chartGramMatrix_contDiffOn
        (G := (leviCivitaFamily g).restrict (RealTimeInterval.closed a b hab)) hg hsub α i j
    have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => P p.1 p.2 * v p.1 p.2)
        (Ioo s t ×ˢ univ) :=
      ((hsm.mono (prod_mono (fun q hq => ⟨hq.1, hq.2.le.trans htb⟩) subset_rfl)).mul
        hv.jointSmooth).of_le (by simp)
    have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support g isOpen_Ioo hG
      (fun r x => P r x * v r x) hf isCompact_univ (fun _ _ x hx => absurd (mem_univ x) hx) hr
    refine hd.congr_deriv ?_
    have hvr := hv.sliceSmooth r (Ioo_subset_Icc_self hr)
    have hPr := hPs r hr
    have hpt (x : M) : deriv (fun r' => P r' x * v r' x) r +
        (1 / 2) * traceTimeDerivMetric I g r x * (P r x * v r x) =
          -(P r x * ΔG (g r) ⟨_, hvr⟩ x - v r x * ΔG (g r) ⟨_, hPr⟩ x) := by
      have hPd := hsol.equation r ⟨hr.1, hr.2.trans_le htb⟩ x
      have hvd := hv.equation r hr x
      have hm : HasDerivAt (fun r' => P r' x * v r' x)
          (sliceLaplacian g r (P r) x * v r x + P r x * (-sliceLaplacian g r (v r) x -
            (1 / 2) * traceTimeDerivMetric I g r x * v r x)) r := hPd.mul hvd
      have hl1 : sliceLaplacian g r (P r) x = ΔG (g r) ⟨_, hPr⟩ x :=
        laplacian_levi_eq (g r) hPr x
      have hl2 : sliceLaplacian g r (v r) x = ΔG (g r) ⟨_, hvr⟩ x :=
        laplacian_levi_eq (g r) hvr x
      rw [hm.deriv, hl1, hl2]
      ring
    have hgreen := green_second_integral_smul_laplacian_sub_eq_zero (g r) hPr hvr
    rw [integral_congr_ae (ae_of_all _ hpt), integral_neg]
    change -(∫ x, (P r x * ΔG (g r) ⟨_, hvr⟩ x - v r x * ΔG (g r) ⟨_, hPr⟩ x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) = 0
    rw [hgreen, neg_zero]
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Φ (fun _ => (0 : ℝ)) hst hΦc hΦd
  have hΦeq : Φ t = Φ s := by
    have hts : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
    have := hc.symm
    rw [div_eq_zero_iff, sub_eq_zero] at this
    exact this.resolve_right hts
  have hΦs : Φ s = ∫ x, φ x * v s x ∂sliceVolume g s := by
    simp only [hΦ, hP, kernelEvolution_self]
    rfl
  rw [← hΦs, ← hΦeq]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- **Conjugate heat solutions are transported by the conjugate heat kernel.** Let `g` be smooth
on `[a, b]`, `a ≤ s < t ≤ b`, and `v` a classical solution of the conjugate heat equation on
`[s, t]` with `v_s, v_t ≥ 0`. Then `κ_{s,t} ∘ (v_t dg_t) = v_s dg_s`. -/
theorem timeKernel_comp_withDensity_of_isConjugateHeatOn (hK : IsEvolvingHeatKernel g a b K)
    (hab : a ≤ b) (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) {s t : ℝ}
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) {v : ℝ → M → ℝ} (hv : IsConjugateHeatOn g s t v)
    (hv0s : ∀ x, 0 ≤ v s x) (hv0t : ∀ x, 0 ≤ v t x) :
    timeKernel (sliceVolume g) K s t ∘ₘ
        (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x)) =
      (sliceVolume g s).withDensity (fun x => ENNReal.ofReal (v s x)) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := isMarkovKernel_timeKernel_of_isEvolvingHeatKernel hK has hst.le htb
  have hvt : Continuous (v t) := (hv.sliceSmooth t (right_mem_Icc.mpr hst.le)).continuous
  have hvs : Continuous (v s) := (hv.sliceSmooth s (left_mem_Icc.mpr hst.le)).continuous
  have := isFiniteMeasure_withDensity_ofReal
    (hvt.integrable_of_hasCompactSupport (μ := sliceVolume g t)
      (.of_compactSpace _)).hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal
    (hvs.integrable_of_hasCompactSupport (μ := sliceVolume g s)
      (.of_compactSpace _)).hasFiniteIntegral
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hfc : Continuous fun x : M => f x := f.continuous
  rw [integral_measure_comp _ _ (hfc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_withDensity_eq_integral_toReal_smul hvt.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hvs.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hdual := integral_mul_eq_of_isConjugateHeatOn hK hab hg has hst htb hv hfc
  have e1 : ∫ x, (ENNReal.ofReal (v t x)).toReal • ∫ y, f y ∂timeKernel (sliceVolume g) K s t x
      ∂sliceVolume g t = ∫ x, kernelEvolution g K s (fun y => f y) t x * v t x
      ∂sliceVolume g t := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hv0t x)]
    rw [integral_timeKernel_eq_kernelEvolution hK has hst.le htb, mul_comm]
  have e2 : ∫ x, (ENNReal.ofReal (v s x)).toReal • f x ∂sliceVolume g s =
      ∫ x, f x * v s x ∂sliceVolume g s := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hv0s x)]
    ring
  rw [e1, e2, hdual]

end Duality

end RicciFlow.Analysis.Heat.SmoothKernel

end
