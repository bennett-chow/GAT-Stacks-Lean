/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.StaticSemigroupJointSmooth

/-!
# Static heat evolutions are classical solutions of the heat equation

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, static case: heat flows on the metric flow of a static metric `g` are
solutions of the heat equation `∂_t u = Δ_g u` on `M × I`.

This file is the analytic layer on the manifold. Classical solutions are DifferentialGeometry's
`IsHeatOnStationary D g v` (joint smoothness on the open part of `D`, joint continuity on `D`,
smooth slices, and `∂_t v = Δ_g v` at the open times).
- `isHeatOnStationary_closed_comp_add`, `isHeatOnStationary_congr_closed`: time translation and
  congruence of classical solutions on closed intervals.
- `integral_staticHeatKernel_eq_scalarHeatFlow_of_memLp`: for `L²` data the heat-kernel evolution
  is DifferentialGeometry's spectral flow.
- `eq_integral_staticHeatKernel_of_isHeatOnStationary`: **uniqueness**. A classical solution on
  `[s, t]` is the heat-kernel evolution of its initial slice.
- `integrable_volume_of_integrable_staticHeatKernel`, `integrable_staticHeatKernel_of_integrable`:
  integrability against one strictly earlier kernel row is integrability for the volume, which
  is integrability against every strictly earlier row.
- `continuous_integral_staticHeatKernel_of_integrable`: the evolution of `L¹` data is continuous.
- `isHeatOnStationary_integral_staticHeatKernel`: **existence**. For `L¹` data at time `s`, the
  evolution `(t, x) ↦ ∫ φ dν_{x,t;s}` is a classical solution on every `[a, b]` with `s < a`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar)
open DifferentialGeometry.Analysis.Spectral (scalar_eigen_tail)
open DifferentialGeometry.Analysis.Parabolic (IsHeatOnStationary IsHeatPotOn)
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

section Classical

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The time translation `(t, x) ↦ (t + c, x)` of space-time is smooth. -/
theorem contMDiff_timeTranslate (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (fun q : ℝ × M => (q.1 + c, q.2)) :=
  (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd

/-- **Time translation** of classical static heat solutions on closed intervals. -/
theorem isHeatOnStationary_closed_comp_add (g : SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a ≤ b) {v : ℝ → M → ℝ}
    (hv : IsHeatOnStationary (RealTimeInterval.closed a b hab) g v) {a' b' c : ℝ}
    (ha : a = a' + c) (hb : b = b' + c) (hab' : a' ≤ b') :
    IsHeatOnStationary (RealTimeInterval.closed a' b' hab') g (fun t => v (t + c)) := by
  subst ha hb
  obtain ⟨hjs, hjc, hss, heq⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hjs.comp (contMDiff_timeTranslate (I := I) c).contMDiffOn ?_
    rintro q ⟨hq, -⟩
    change a' < q.1 ∧ q.1 < b' at hq
    exact ⟨show a' + c < q.1 + c ∧ q.1 + c < b' + c by constructor <;> linarith, mem_univ _⟩
  · refine hjc.comp (contMDiff_timeTranslate (I := I) c).continuous.continuousOn ?_
    rintro q ⟨hq, -⟩
    change a' ≤ q.1 ∧ q.1 ≤ b' at hq
    exact ⟨show a' + c ≤ q.1 + c ∧ q.1 + c ≤ b' + c by constructor <;> linarith, mem_univ _⟩
  · intro t ht
    change a' ≤ t ∧ t ≤ b' at ht
    exact hss (t + c) (show a' + c ≤ t + c ∧ t + c ≤ b' + c by constructor <;> linarith)
  · intro t ht x
    change a' < t ∧ t < b' at ht
    have h := heq (t + c) (show a' + c < t + c ∧ t + c < b' + c by constructor <;> linarith) x
    exact h.comp_add_const t c

/-- **Restriction** of classical static heat solutions to a smaller closed interval. -/
theorem isHeatOnStationary_mono_closed {g : SmoothRiemannianMetric I M} {a b a' b' : ℝ}
    {hab : a ≤ b} {v : ℝ → M → ℝ}
    (hv : IsHeatOnStationary (RealTimeInterval.closed a b hab) g v) (ha : a ≤ a') (hb : b' ≤ b)
    (hab' : a' ≤ b') : IsHeatOnStationary (RealTimeInterval.closed a' b' hab') g v := by
  obtain ⟨hjs, hjc, hss, heq⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hjs.mono (prod_mono (Ioo_subset_Ioo ha hb) subset_rfl)
  · exact hjc.mono (prod_mono (Icc_subset_Icc ha hb) subset_rfl)
  · exact fun t ht => hss t (Icc_subset_Icc ha hb ht)
  · exact fun t ht x => heq t (Ioo_subset_Ioo ha hb ht) x

/-- **Congruence** of classical static heat solutions on a closed interval. -/
theorem isHeatOnStationary_congr_closed {g : SmoothRiemannianMetric I M} {a b : ℝ}
    {hab : a ≤ b} {v w : ℝ → M → ℝ}
    (hv : IsHeatOnStationary (RealTimeInterval.closed a b hab) g v)
    (hvw : ∀ t ∈ Icc a b, v t = w t) :
    IsHeatOnStationary (RealTimeInterval.closed a b hab) g w := by
  obtain ⟨hjs, hjc, hss, heq⟩ := hv
  have hpt : ∀ q ∈ Icc a b ×ˢ (univ : Set M), v q.1 q.2 = w q.1 q.2 :=
    fun q hq => congrFun (hvw q.1 hq.1) q.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hjs.congr fun q hq => (hpt q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩).symm
  · exact hjc.congr fun q hq => (hpt q hq).symm
  · intro t ht
    rw [← hvw t ht]
    exact hss t ht
  · intro t ht x
    have ht' : t ∈ Ioo a b := ht
    have h := heq t ht x
    rw [hvw t (Ioo_subset_Icc_self ht')] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
    exact (congrFun (hvw r (Ioo_subset_Icc_self hr)) x).symm

end Classical

section Evolution

/-- For `L²` data, the static heat evolution is DifferentialGeometry's spectral heat flow. -/
theorem integral_staticHeatKernel_eq_scalarHeatFlow_of_memLp (g : SmoothRiemannianMetric I M)
    {s t : ℝ} (hst : s < t) {φ : M → ℝ} (hφ : MemLp φ 2 (riemannianVolumeMeasure I M g))
    (x : M) :
    ∫ y, φ y ∂staticHeatKernel g s t x = scalarHeatFlow g (hφ.toLp φ) (t - s) x := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  rw [integral_staticHeatKernel g hst,
    ← integral_heatKernel_mul_eq_scalarHeatFlow g _ (sub_pos.mpr hst) x]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with y hy
  rw [hy]

/-- **Uniqueness.** A classical solution of the static heat equation on `[s, t]` is, at time
`t`, the heat-kernel evolution of its slice at time `s`: `v t x = ∫ v s dν_{x,t;s}`. -/
theorem eq_integral_staticHeatKernel_of_isHeatOnStationary (g : SmoothRiemannianMetric I M)
    {s t : ℝ} (hst : s ≤ t) {v : ℝ → M → ℝ}
    (hv : IsHeatOnStationary (RealTimeInterval.closed s t hst) g v) (x : M) :
    v t x = ∫ y, v s y ∂staticHeatKernel g s t x := by
  have hw := isHeatOnStationary_closed_comp_add g hst hv (a' := 0) (b' := t - s) (c := s)
    (by ring) (by ring) (sub_nonneg.mpr hst)
  let φ : SmoothScalar g := ⟨v s, hv.sliceSmooth s (left_mem_Icc.mpr hst)⟩
  have huniq := scalarHeatFlowTensor_smoothInitial_unique g φ (scalar_eigen_tail g)
    (sub_nonneg.mpr hst) (fun r => v (r + s)) hw (fun y => by simp [φ])
    (t - s) ⟨sub_nonneg.mpr hst, le_rfl⟩ x
  have hint := integral_staticHeatKernel_eq_scalarHeatFlowTensor g s φ (sub_nonneg.mpr hst) x
  rw [add_sub_cancel] at hint
  simp only [sub_add_cancel] at huniq
  rw [huniq, ← hint]

/-- Strictly earlier static kernel rows are the volume with the heat-kernel density. -/
theorem staticHeatKernel_eq_withDensity (g : SmoothRiemannianMetric I M) {s t : ℝ}
    (hst : s < t) (x : M) :
    staticHeatKernel g s t x = (riemannianVolumeMeasure I M g).withDensity
      (fun y => ENNReal.ofReal (heatKernel g (t - s) x y)) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hm : Measurable
      (Function.uncurry fun x y => ENNReal.ofReal (staticHeatDensity g x t y s)) :=
    measurable_uncurry_ofReal (continuous_heatKernel_uncurry g (sub_pos.mpr hst)).measurable
  rw [staticHeatKernel, timeKernel_of_lt _ _ hst, densityKernel]
  exact Kernel.withDensity_apply _ hm x

/-- At a positive time the heat kernel is bounded above. -/
theorem exists_heatKernel_le (g : SmoothRiemannianMetric I M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ x y, heatKernel g τ x y ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_heatKernel_uncurry g hτ)).bddAbove
  exact ⟨C, fun x y => hC ⟨(x, y), rfl⟩⟩

/-- On a connected manifold, at a positive time the heat kernel has a positive lower bound. -/
theorem exists_pos_le_heatKernel [ConnectedSpace M] (g : SmoothRiemannianMetric I M) {τ : ℝ}
    (hτ : 0 < τ) : ∃ c : ℝ, 0 < c ∧ ∀ x y, c ≤ heatKernel g τ x y := by
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_heatKernel_uncurry g hτ).continuousOn
  refine ⟨heatKernel g τ q.1 q.2, heatKernel_pos g hτ q.1 q.2, fun x y => ?_⟩
  have hxy := hq (mem_univ (x, y))
  exact hxy

/-- **Integrability against one row gives `L¹` of the volume.** On a connected manifold, a
function integrable against one strictly earlier static kernel row is integrable for the
Riemannian volume. -/
theorem integrable_volume_of_integrable_staticHeatKernel [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t) {φ : M → ℝ} {x : M}
    (h : Integrable φ (staticHeatKernel g s t x)) :
    Integrable φ (riemannianVolumeMeasure I M g) := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have := borelSpace_borelOf M
  obtain ⟨c, hc, hcle⟩ := exists_pos_le_heatKernel g hτ
  have hHc : Continuous fun y => heatKernel g (t - s) x y :=
    (heatKernel_right_contMDiff g hτ x).continuous
  rw [staticHeatKernel_eq_withDensity g hst,
    integrable_withDensity_iff_integrable_smul' hHc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have hpos (y : M) : 0 < heatKernel g (t - s) x y := hc.trans_le (hcle x y)
  have heq : φ = fun y => (heatKernel g (t - s) x y)⁻¹ •
      ((ENNReal.ofReal (heatKernel g (t - s) x y)).toReal • φ y) := by
    funext y
    rw [ENNReal.toReal_ofReal (hpos y).le, smul_smul, inv_mul_cancel₀ (hpos y).ne', one_smul]
  have hmeas : AEStronglyMeasurable φ (riemannianVolumeMeasure I M g) := by
    rw [heq]
    exact (hHc.inv₀ fun y => (hpos y).ne').aestronglyMeasurable.smul h.aestronglyMeasurable
  refine Integrable.mono' (h.norm.const_mul c⁻¹) hmeas (ae_of_all _ fun y => ?_)
  rw [norm_smul, ENNReal.toReal_ofReal (hpos y).le, Real.norm_of_nonneg (hpos y).le,
    ← mul_assoc]
  have h1 : 1 ≤ c⁻¹ * heatKernel g (t - s) x y := by
    rw [le_inv_mul_iff₀ hc, mul_one]
    exact hcle x y
  calc ‖φ y‖ = 1 * ‖φ y‖ := (one_mul _).symm
    _ ≤ c⁻¹ * heatKernel g (t - s) x y * ‖φ y‖ := by gcongr

/-- **`L¹` data are integrable against every strictly earlier static kernel row.** -/
theorem integrable_staticHeatKernel_of_integrable (g : SmoothRiemannianMetric I M) {s t : ℝ}
    (hst : s < t) {φ : M → ℝ} (h : Integrable φ (riemannianVolumeMeasure I M g)) (x : M) :
    Integrable φ (staticHeatKernel g s t x) := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have := borelSpace_borelOf M
  obtain ⟨C, hC⟩ := exists_heatKernel_le g hτ
  have hHc : Continuous fun y => heatKernel g (t - s) x y :=
    (heatKernel_right_contMDiff g hτ x).continuous
  rw [staticHeatKernel_eq_withDensity g hst,
    integrable_withDensity_iff_integrable_smul' hHc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun y => (ENNReal.ofReal (heatKernel g (t - s) x y)).toReal • φ y) =
      fun y => heatKernel g (t - s) x y * φ y := funext fun y => by
    rw [ENNReal.toReal_ofReal (heatKernel_nonneg g hτ x y), smul_eq_mul]
  rw [heq]
  refine h.bdd_mul (c := C) hHc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (heatKernel_nonneg g hτ x y)]
  exact hC x y

/-- Continuous functions are integrable against every static kernel row. -/
theorem integrable_staticHeatKernel_of_continuous [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (s t : ℝ) {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    Integrable φ (staticHeatKernel g s t x) := by
  have := borelSpace_borelOf M
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun y => hC y (mem_univ y))

/-- **Positive-time continuity for `L¹` data.** -/
theorem continuous_integral_staticHeatKernel_of_integrable (g : SmoothRiemannianMetric I M)
    {s t : ℝ} (hst : s < t) {φ : M → ℝ} (h : Integrable φ (riemannianVolumeMeasure I M g)) :
    Continuous fun x => ∫ y, φ y ∂staticHeatKernel g s t x := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have := borelSpace_borelOf M
  obtain ⟨C, hC⟩ := exists_heatKernel_le g hτ
  have hfun : (fun x => ∫ y, φ y ∂staticHeatKernel g s t x) =
      fun x => ∫ y, heatKernel g (t - s) x y * φ y ∂riemannianVolumeMeasure I M g :=
    funext fun x => integral_staticHeatKernel g hst φ x
  rw [hfun]
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine continuous_of_dominated (bound := fun y => C * ‖φ y‖) (fun x => ?_)
    (fun x => ae_of_all _ fun y => ?_) (h.norm.const_mul C) (ae_of_all _ fun y => ?_)
  · exact (heatKernel_right_contMDiff g hτ x).continuous.aestronglyMeasurable.mul
      h.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg g hτ x y)]
    gcongr
    exact hC x y
  · exact (heatKernel_left_contMDiff g hτ y).continuous.mul continuous_const

/-- **The semigroup law for integrals.** For `L¹` data and `s < m < t`,
`∫ φ dν_{x,t;s} = ∫ (∫ φ dν_{·,m;s}) dν_{x,t;m}`. -/
theorem integral_staticHeatKernel_semigroup [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    {s m t : ℝ} (hsm : s < m) (hmt : m < t) {φ : M → ℝ}
    (h : Integrable φ (riemannianVolumeMeasure I M g)) (x : M) :
    ∫ y, φ y ∂staticHeatKernel g s t x =
      ∫ z, (∫ y, φ y ∂staticHeatKernel g s m z) ∂staticHeatKernel g m t x := by
  have hcomp := staticHeatKernel_comp g hsm.le hmt.le
  rw [← hcomp, Kernel.integral_comp]
  rw [hcomp]
  exact integrable_staticHeatKernel_of_integrable g (hsm.trans hmt) h x

/-- **Existence and regularity.** On a connected manifold, for `L¹` data `φ` at time `s`, the
static heat evolution `(t, x) ↦ ∫ φ dν_{x,t;s}` is a classical solution of the heat equation
`∂_t u = Δ_g u` on every closed interval `[a, b]` with `s < a`. -/
theorem isHeatOnStationary_integral_staticHeatKernel [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {s a b : ℝ} (hsa : s < a) (hab : a ≤ b) {φ : M → ℝ}
    (h : Integrable φ (riemannianVolumeMeasure I M g)) :
    IsHeatOnStationary (RealTimeInterval.closed a b hab) g
      (fun t x => ∫ y, φ y ∂staticHeatKernel g s t x) := by
  set m : ℝ := (s + a) / 2 with hm
  have hsm : s < m := by linarith
  have hma : m < a := by linarith
  have hw := continuous_integral_staticHeatKernel_of_integrable g hsm h
  set u₀ := continuousToL2 g hw
  have hS := scalarHeatFlow_isHeatOnStationary g u₀ (a := a - m) (b := b + 1 - m)
    (by linarith) (by linarith)
  have hT := isHeatOnStationary_mono_closed (isHeatOnStationary_closed_comp_add g _ hS
    (a' := a) (b' := b + 1) (c := -m) (by ring) (by ring) (by linarith)) le_rfl (by linarith) hab
  refine isHeatOnStationary_congr_closed hT fun t ht => funext fun x => ?_
  have hmt : m < t := hma.trans_le ht.1
  rw [integral_staticHeatKernel_semigroup g hsm hmt h x,
    integral_staticHeatKernel_eq_scalarHeatFlow g hmt hw x, sub_eq_add_neg]

end Evolution

end RicciFlow.Analysis.Heat.SmoothKernel

end
