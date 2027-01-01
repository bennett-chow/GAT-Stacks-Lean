/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.SmoothKernelEvolvingFlow
import RicciFlow.Analysis.Parabolic.CompactComparison
import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent

/-!
# Classical solutions of the evolving heat equation and the heat-kernel contract

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, first half, for an evolving family `g_t` on a compact boundaryless manifold.
This is the analytic layer on the manifold. Let `K` satisfy the heat-kernel contract
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel g a b K`; its existence is NOT proved.

Classical solutions of `∂_t v = Δ_{g_t} v` on `[c, d]` are DifferentialGeometry's
`IsHeatOn (RealTimeInterval.closed c d _) (leviCivitaFamily g) v`: joint smoothness at open
times, joint continuity on the closed slab, smooth slices, and the pointwise equation with the
Laplacian of the Levi-Civita connection of `g_t` at open times.

Main results:
- `leviCivitaFamily`: the metric-connection family `(g_t, ∇^{g_t})`; its Laplacian is the
  contract's `sliceLaplacian` (`laplacianAt_leviCivitaFamily`).
- `continuousOn_kernelUncurry`: the contract kernel is continuous on its domain.
- `eq_kernelEvolution_of_isHeatOn`: **uniqueness**. A classical solution on `[s, t]` is the
  kernel evolution of its initial slice. The proof is the compact maximum principle
  `compact_potential_supersolution_nonneg`, not the contract's uniqueness field (which only
  covers solutions up to the final time `b`).
- `isHeatOn_kernelEvolution`: **existence**. The kernel evolution of continuous data at `s` is a
  classical solution on every `[c, d]` with `s < c ≤ d ≤ b`.
- `integrable_sliceVolume_of_integrable_kernel`, `integrable_kernel_of_integrable`: integrability
  against one strictly earlier row is volume integrability.
- `continuous_integral_kernel_mul_of_integrable`: the evolution of `L¹` data is continuous.
-/

open MeasureTheory ProbabilityTheory Set Filter Function Bundle
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn IsHeatPotOn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The metric-connection family of a family of metrics with its Levi-Civita connections. -/
def leviCivitaFamily (g : ℝ → SmoothRiemannianMetric I M) :
    MetricConnectionFamily (I := I) (M := M) ℝ where
  metric := g
  connection t := DifferentialGeometry.Geometry.Connection.LeviCivita (g t)
  metricCompatible t :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible (g t)

/-- The metrics of `leviCivitaFamily g` are those of `g`. -/
@[simp] theorem leviCivitaFamily_metric (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    (leviCivitaFamily g).metric t = g t :=
  rfl

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The Laplacian of the Levi-Civita family is the contract's slice Laplacian. -/
theorem laplacianAt_leviCivitaFamily (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (f : M → ℝ) (x : M) :
    laplacianAt (leviCivitaFamily g) t f x = sliceLaplacian g t f x :=
  rfl

section Classical

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- **Restriction** of classical solutions to a smaller closed interval. -/
theorem isHeatOn_mono_closed {G : MetricConnectionFamily (I := I) (M := M) ℝ} {c d c' d' : ℝ}
    {hcd : c ≤ d} {v : ℝ → M → ℝ} (hv : IsHeatOn (RealTimeInterval.closed c d hcd) G v)
    (hc : c ≤ c') (hd : d' ≤ d) (hcd' : c' ≤ d') :
    IsHeatOn (RealTimeInterval.closed c' d' hcd') G v :=
  hv.mono (Icc_subset_Icc hc hd) (Ioo_subset_Ioo hc hd)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- **Congruence** of classical solutions on a closed interval. -/
theorem isHeatOn_congr_closed {G : MetricConnectionFamily (I := I) (M := M) ℝ} {c d : ℝ}
    {hcd : c ≤ d} {v w : ℝ → M → ℝ} (hv : IsHeatOn (RealTimeInterval.closed c d hcd) G v)
    (hvw : ∀ t ∈ Icc c d, v t = w t) :
    IsHeatOn (RealTimeInterval.closed c d hcd) G w := by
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
    have ht' : t ∈ Ioo c d := ht
    have h := heq t ht x
    rw [hvw t (Ioo_subset_Icc_self ht')] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
    exact (congrFun (hvw r (Ioo_subset_Icc_self hr)) x).symm

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
/-- One half of the comparison of two finite-regularity solutions with equal initial data. -/
private theorem le_of_heat_of_heat (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {s t : ℝ} {u w : ℝ → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s t ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc s t ×ˢ univ))
    (hu2 : ∀ r ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (u r))
    (hw2 : ∀ r ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w r))
    (hue : ∀ r ∈ Ioo s t, ∀ x, HasDerivAt (fun r' => u r' x) (laplacianAt G r (u r) x) r)
    (hwe : ∀ r ∈ Ioo s t, ∀ x, HasDerivAt (fun r' => w r' x) (laplacianAt G r (w r) x) r)
    (h0 : ∀ x, u s x = w s x) : ∀ r ∈ Icc s t, ∀ x, w r x ≤ u r x := by
  have h := DifferentialGeometry.Analysis.Parabolic.compact_potential_supersolution_nonneg G s t 0
    (fun _ _ => 0) (fun r x => u r x - w r x) (hu.sub hw)
    (fun r hr => (hu2 r hr).sub (hw2 r hr))
    (fun r hr x => ((hue r hr x).sub (hwe r hr x)).differentiableAt)
    (fun _ _ _ => by simp)
    (fun r hr x => by
      have hgu : MDiffAt (T% fun y : M => gradientFun (G.metric r) (u r) y) x :=
        (gradientFun_contMDiffAt_one (G.metric r) (hu2 r hr).contMDiffAt).mdifferentiableAt
          one_ne_zero
      have hgw : MDiffAt (T% fun y : M => gradientFun (G.metric r) (w r) y) x :=
        (gradientFun_contMDiffAt_one (G.metric r) (hw2 r hr).contMDiffAt).mdifferentiableAt
          one_ne_zero
      have hlap := laplacianAt_sub G r
        (fun _ => (hu2 r hr).mdifferentiableAt (by norm_num))
        (fun _ => (hw2 r hr).mdifferentiableAt (by norm_num)) hgu hgw
      have hd : HasDerivAt (fun r' => u r' x - w r' x)
          (laplacianAt G r (u r) x - laplacianAt G r (w r) x) r := (hue r hr x).sub (hwe r hr x)
      change 0 ≤ deriv (fun r' => u r' x - w r' x) r - laplacianAt G r (fun y => u r y - w r y) x
        + 0 * (u r x - w r x)
      rw [hd.deriv, hlap]
      simp)
    (fun x => by simp [h0 x])
  intro r hr x
  exact sub_nonneg.mp (h r hr x)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
/-- **Comparison of two finite-regularity solutions.** Two functions that are jointly continuous
on `[s, t] × M`, have `C²` slices at open times and solve the heat equation of `G` at open times,
and agree at time `s`, agree on `[s, t]`. -/
theorem eq_of_heat_of_heat (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {s t : ℝ} {u w : ℝ → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s t ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc s t ×ˢ univ))
    (hu2 : ∀ r ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (u r))
    (hw2 : ∀ r ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w r))
    (hue : ∀ r ∈ Ioo s t, ∀ x, HasDerivAt (fun r' => u r' x) (laplacianAt G r (u r) x) r)
    (hwe : ∀ r ∈ Ioo s t, ∀ x, HasDerivAt (fun r' => w r' x) (laplacianAt G r (w r) x) r)
    (h0 : ∀ x, u s x = w s x) : ∀ r ∈ Icc s t, ∀ x, u r x = w r x := fun r hr x =>
  le_antisymm (le_of_heat_of_heat G hw hu hw2 hu2 hwe hue (fun y => (h0 y).symm) r hr x)
    (le_of_heat_of_heat G hu hw hu2 hw2 hue hwe h0 r hr x)

end Classical

attribute [local instance] borelOf

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

section Kernel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
/-- A kernel with local smooth extensions is continuous on its positive time-separation domain,
in the order `((t, x), (s, y))`. -/
theorem continuousOn_kernelUncurry (hK : KernelSmoothOn (I := I) K a b) :
    ContinuousOn (kernelUncurry K) (kernelDomain M a b) := by
  intro p hp
  obtain ⟨U, hU, F, hF, hEq⟩ := hK p hp
  have hFc : ContinuousAt F p := hF.continuousOn.continuousAt hU
  refine (hFc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_)
  · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin]
      with q hqU hqD using (hEq ⟨hqU, hqD⟩).symm
  · exact (hEq ⟨mem_of_mem_nhds hU, hp⟩).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
/-- For a fixed earlier time `s`, the kernel is jointly continuous in the later time and the two
space variables on `(s, b] × M × M`. -/
theorem continuousOn_kernel_later (hK : KernelSmoothOn (I := I) K a b) {s : ℝ} (has : a ≤ s) :
    ContinuousOn (fun q : ℝ × M × M => K q.2.1 q.1 q.2.2 s) (Ioc s b ×ˢ univ) := by
  set ι : ℝ × M × M → (ℝ × M) × (ℝ × M) := fun q => ((q.1, q.2.1), (s, q.2.2)) with hι
  have hιc : Continuous ι :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk (continuous_const.prodMk continuous_snd.snd)
  exact (continuousOn_kernelUncurry hK).comp hιc.continuousOn
    fun q hq => (⟨has, hq.1.1, hq.1.2⟩ : ι q ∈ kernelDomain M a b)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A positive lower bound for the kernel at fixed times. -/
theorem exists_pos_le_kernel (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ} (has : a ≤ s)
    (hst : s < t) (htb : t ≤ b) : ∃ c > 0, ∀ x y, c ≤ K x t y s := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
  have hc := continuous_of_kernelSmoothOn hK.smooth has hst htb
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  refine ⟨K q.1 t q.2 s, hK.positive s t has hst htb q.1 q.2, fun x y => ?_⟩
  exact hq (mem_univ (x, y))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- An upper bound for the kernel at fixed times. -/
theorem exists_kernel_le (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ} (has : a ≤ s)
    (hst : s < t) (htb : t ≤ b) : ∃ C, ∀ x y, K x t y s ≤ C := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun x => isEmptyElim x⟩
  have hc := continuous_of_kernelSmoothOn hK.smooth has hst htb
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨K q.1 t q.2 s, fun x y => hq (mem_univ (x, y))⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A strictly earlier row of the evolving conjugate heat-kernel measures has density
`K(x, t; ·, s)` against the volume of `g_s`. -/
theorem timeKernel_eq_withDensity (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ} (has : a ≤ s)
    (hst : s < t) (htb : t ≤ b) (x : M) :
    timeKernel (sliceVolume g) K s t x =
      (sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K x t y s)) := by
  have hm := (isReproducingDensity_of_isEvolvingHeatKernel hK).measurable s
    ⟨has, hst.le.trans htb⟩ t ⟨has.trans hst.le, htb⟩ hst
  rw [timeKernel_of_lt _ _ hst, densityKernel]
  exact Kernel.withDensity_apply _ (measurable_uncurry_ofReal hm) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Integrability against one strictly earlier row is volume integrability.** -/
theorem integrable_sliceVolume_of_integrable_kernel (hK : IsEvolvingHeatKernel g a b K)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) {φ : M → ℝ} {x : M}
    (h : Integrable φ (timeKernel (sliceVolume g) K s t x)) :
    Integrable φ (sliceVolume g s) := by
  have := borelSpace_borelOf M
  obtain ⟨c, hc, hcle⟩ := exists_pos_le_kernel hK has hst htb
  have hKc : Continuous fun y => K x t y s :=
    (continuous_of_kernelSmoothOn hK.smooth has hst htb).comp (continuous_const.prodMk
      continuous_id)
  rw [timeKernel_eq_withDensity hK has hst htb,
    integrable_withDensity_iff_integrable_smul' hKc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have hpos (y : M) : 0 < K x t y s := hc.trans_le (hcle x y)
  have heq : φ = fun y => (K x t y s)⁻¹ • ((ENNReal.ofReal (K x t y s)).toReal • φ y) := by
    funext y
    rw [ENNReal.toReal_ofReal (hpos y).le, smul_smul, inv_mul_cancel₀ (hpos y).ne', one_smul]
  have hmeas : AEStronglyMeasurable φ (sliceVolume g s) := by
    rw [heq]
    exact (hKc.inv₀ fun y => (hpos y).ne').aestronglyMeasurable.smul h.aestronglyMeasurable
  refine Integrable.mono' (h.norm.const_mul c⁻¹) hmeas (ae_of_all _ fun y => ?_)
  rw [norm_smul, ENNReal.toReal_ofReal (hpos y).le, Real.norm_of_nonneg (hpos y).le,
    ← mul_assoc]
  have h1 : 1 ≤ c⁻¹ * K x t y s := by
    rw [le_inv_mul_iff₀ hc, mul_one]
    exact hcle x y
  calc ‖φ y‖ = 1 * ‖φ y‖ := (one_mul _).symm
    _ ≤ c⁻¹ * K x t y s * ‖φ y‖ := by gcongr

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Volume-integrable data are integrable against every strictly earlier row.** -/
theorem integrable_kernel_of_integrable (hK : IsEvolvingHeatKernel g a b K)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) {φ : M → ℝ}
    (h : Integrable φ (sliceVolume g s)) (x : M) :
    Integrable φ (timeKernel (sliceVolume g) K s t x) := by
  have := borelSpace_borelOf M
  obtain ⟨C, hC⟩ := exists_kernel_le hK has hst htb
  have hKc : Continuous fun y => K x t y s :=
    (continuous_of_kernelSmoothOn hK.smooth has hst htb).comp (continuous_const.prodMk
      continuous_id)
  rw [timeKernel_eq_withDensity hK has hst htb,
    integrable_withDensity_iff_integrable_smul' hKc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpos (y : M) : 0 ≤ K x t y s := (hK.positive s t has hst htb x y).le
  have heq : (fun y => (ENNReal.ofReal (K x t y s)).toReal • φ y) =
      fun y => K x t y s * φ y := funext fun y => by
    rw [ENNReal.toReal_ofReal (hpos y), smul_eq_mul]
  rw [heq]
  refine h.bdd_mul (c := C) hKc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (hpos y)]
  exact hC x y

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Integrals against a strictly earlier row of the evolving measures. -/
theorem integral_timeKernel_eq_integral_mul (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (φ : M → ℝ) (x : M) :
    ∫ y, φ y ∂timeKernel (sliceVolume g) K s t x = ∫ y, K x t y s * φ y ∂sliceVolume g s := by
  rw [integral_timeKernel_eq_kernelEvolution hK has hst.le htb]
  simp only [kernelEvolution, hst.ne', ↓reduceIte]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Positive-time continuity for `L¹` data.** -/
theorem continuous_integral_kernel_mul_of_integrable (hK : IsEvolvingHeatKernel g a b K)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) {φ : M → ℝ}
    (h : Integrable φ (sliceVolume g s)) :
    Continuous fun x => ∫ y, φ y ∂timeKernel (sliceVolume g) K s t x := by
  have := borelSpace_borelOf M
  obtain ⟨C, hC⟩ := exists_kernel_le hK has hst htb
  have hKc := continuous_of_kernelSmoothOn hK.smooth has hst htb
  have hfun : (fun x => ∫ y, φ y ∂timeKernel (sliceVolume g) K s t x) =
      fun x => ∫ y, K x t y s * φ y ∂sliceVolume g s :=
    funext fun x => integral_timeKernel_eq_integral_mul hK has hst htb φ x
  rw [hfun]
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hpos (x y : M) : 0 ≤ K x t y s := (hK.positive s t has hst htb x y).le
  refine continuous_of_dominated (bound := fun y => C * ‖φ y‖) (fun x => ?_)
    (fun x => ae_of_all _ fun y => ?_) (h.norm.const_mul C) (ae_of_all _ fun y => ?_)
  · exact (hKc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      h.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (hpos x y)]
    gcongr
    exact hC x y
  · exact (hKc.comp (continuous_id.prodMk continuous_const)).mul continuous_const

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The evolving conjugate heat-kernel measures are Markov kernels at times `a ≤ s ≤ t ≤ b`. -/
theorem isMarkovKernel_timeKernel_of_isEvolvingHeatKernel (hK : IsEvolvingHeatKernel g a b K)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IsMarkovKernel (timeKernel (sliceVolume g) K s t) :=
  (isReproducingDensity_of_isEvolvingHeatKernel hK).isMarkovKernel_timeKernel
    ⟨has, hst.trans htb⟩ ⟨has.trans hst, htb⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **The semigroup law for integrals.** For `a ≤ s ≤ m ≤ t ≤ b` and data integrable against
the row `ν_{x,t;s}`, `∫ φ dν_{x,t;s} = ∫ (∫ φ dν_{·,m;s}) dν_{x,t;m}`. -/
theorem integral_timeKernel_semigroup (hK : IsEvolvingHeatKernel g a b K) {s m t : ℝ}
    (has : a ≤ s) (hsm : s ≤ m) (hmt : m ≤ t) (htb : t ≤ b) {φ : M → ℝ} {x : M}
    (h : Integrable φ (timeKernel (sliceVolume g) K s t x)) :
    ∫ y, φ y ∂timeKernel (sliceVolume g) K s t x =
      ∫ z, (∫ y, φ y ∂timeKernel (sliceVolume g) K s m z)
        ∂timeKernel (sliceVolume g) K m t x := by
  have := isMarkovKernel_timeKernel_of_isEvolvingHeatKernel hK has hsm (hmt.trans htb)
  have := isMarkovKernel_timeKernel_of_isEvolvingHeatKernel hK (has.trans hsm) hmt htb
  have hcomp := (isReproducingDensity_of_isEvolvingHeatKernel hK).timeKernel_comp
    (r := s) (s := m) (t := t) ⟨has, (hsm.trans hmt).trans htb⟩
    ⟨has.trans hsm, hmt.trans htb⟩ ⟨(has.trans hsm).trans hmt, htb⟩ hsm hmt
  rw [← hcomp, Kernel.integral_comp]
  rw [hcomp]
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Continuous functions are integrable against every row of the evolving measures. -/
theorem integrable_timeKernel_of_continuous (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    Integrable φ (timeKernel (sliceVolume g) K s t x) := by
  have := borelSpace_borelOf M
  have := isMarkovKernel_timeKernel_of_isEvolvingHeatKernel hK has hst htb
  exact hφ.integrable_of_hasCompactSupport (.of_compactSpace _)

end Kernel

section Solutions

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Existence.** For continuous data `φ` at time `s ∈ [a, b)`, the kernel evolution is a
classical solution of `∂_t u = Δ_{g_t} u` on every `[c, d]` with `s < c ≤ d ≤ b`. -/
theorem isHeatOn_kernelEvolution (hK : IsEvolvingHeatKernel g a b K) {s : ℝ} (hs : s ∈ Ico a b)
    {φ : M → ℝ} (hφ : Continuous φ) {c d : ℝ} (hsc : s < c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
      (kernelEvolution g K s φ) := by
  have hsm := hK.smoothPositiveTimeData s hs φ hφ
  have hsub : Icc c d ⊆ Ioc s b := fun r hr => ⟨hsc.trans_le hr.1, hr.2.trans hdb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsm.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) subset_rfl)
  · exact hsm.continuousOn.mono (prod_mono hsub subset_rfl)
  · intro t ht x
    have hin : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun y : M => (t, y) :=
      contMDiff_const.prodMk contMDiff_id
    exact ((hsm (t, x) ⟨hsub ht, mem_univ _⟩).comp x (hin x).contMDiffWithinAt
      (fun y _ => ⟨hsub ht, mem_univ _⟩)).contMDiffAt univ_mem
  · intro t ht x
    have ht' : t ∈ Ioo c d := ht
    exact (hK.solvesContinuousData s hs φ hφ).equation t
      ⟨hsc.trans ht'.1, ht'.2.trans_le hdb⟩ x |>.congr_deriv
        (by simp only [zero_mul, add_zero]; rfl)

omit [NeZero (Module.finrank ℝ E)] in
/-- **Uniqueness.** A classical solution on `[s, t]` (with `a ≤ s ≤ t ≤ b`) is the kernel
evolution of its initial slice on `[s, t]`. -/
theorem eq_kernelEvolution_of_isHeatOn (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) {v : ℝ → M → ℝ}
    (hv : IsHeatOn (RealTimeInterval.closed s t hst) (leviCivitaFamily g) v) :
    ∀ r ∈ Icc s t, ∀ x, v r x = kernelEvolution g K s (v s) r x := by
  rcases hst.eq_or_lt with rfl | hlt
  · intro r hr x
    obtain rfl : r = s := le_antisymm hr.2 hr.1
    simp
  have hs : s ∈ Ico a b := ⟨has, hlt.trans_le htb⟩
  have hφ : Continuous (v s) := (hv.sliceSmooth s (left_mem_Icc.mpr hst)).continuous
  have hsol := hK.solvesContinuousData s hs (v s) hφ
  have hsub : Ioo s t ⊆ Ioo s b := Ioo_subset_Ioo le_rfl htb
  refine eq_of_heat_of_heat (leviCivitaFamily g) hv.jointCont
    (hsol.continuous.mono (prod_mono (Icc_subset_Icc le_rfl htb) subset_rfl))
    (fun r hr => (hv.sliceSmooth r (Ioo_subset_Icc_self hr)).of_le (by norm_num))
    (fun r hr => hsol.spatialC2 r (hsub hr))
    (fun r hr x => by simpa only [zero_mul, add_zero] using hv.equation r hr x)
    (fun r hr x => hsol.equation r (hsub hr) x) (fun x => (hsol.initial x).symm)

omit [NeZero (Module.finrank ℝ E)] in
/-- **Uniqueness, integral form.** A classical solution on `[s, t]` (with `a ≤ s ≤ t ≤ b`)
satisfies `v_t(x) = ∫ v_s dν_{x,t;s}`. -/
theorem eq_integral_timeKernel_of_isHeatOn (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) {v : ℝ → M → ℝ}
    (hv : IsHeatOn (RealTimeInterval.closed s t hst) (leviCivitaFamily g) v) (x : M) :
    v t x = ∫ y, v s y ∂timeKernel (sliceVolume g) K s t x := by
  rw [integral_timeKernel_eq_kernelEvolution hK has hst htb]
  exact eq_kernelEvolution_of_isHeatOn hK has hst htb hv t (right_mem_Icc.mpr hst) x

end Solutions

end RicciFlow.Analysis.Heat.SmoothKernel

end
