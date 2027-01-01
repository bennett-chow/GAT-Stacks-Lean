/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolving
import RicciFlow.Bamler.MetricFlow.SmoothFlowPhiCoordinate
import RicciFlow.Analysis.Heat.EvolvingPhiCore
import RicciFlow.Analysis.Heat.SmoothKernelEvolvingGradient
import RicciFlow.Analysis.Heat.SmoothKernelEvolvingFlow

/-!
# The `Φ`-coordinate evolution along an evolving metric

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
Property (6), evolving case. The setting is a family `g_t` on a compact connected boundaryless
manifold, with a kernel `K` satisfying the (unproved) heat-kernel contract
`IsEvolvingHeatKernel g a b K`. Let `U` be the heat evolution of `Φ ∘ f` from time `s`, in
elapsed time `r` (`evolvingPhiEvolution`), and let `W = √(r + c) Φ⁻¹(U)`
(`evolvingPhiCoordinate`). This file proves:
- `evolvingPhiEvolution_mem_Ioo`: `U` takes values in `(0, 1)`;
- `contMDiffOn_evolvingPhiCoordinate`: `W` is jointly smooth on `[0, b - s] × M`, from the
  contract field `smoothInitial`;
- `deriv_evolvingPhiCoordinate`: the transformed equation
  `∂_r W = Δ_{g_{s+r}} W - (2(r + c))⁻¹ W (|∇W|²_{g_{s+r}} - 1)`;
- `abs_quantile_sub_le_of_smooth_evolving`: under the super Ricci flow inequality, smooth data
  with `|dh| ≤ A` in `g_s` evolve to `Φ⁻¹(U(D))` that is `(D + A⁻²)^{-1/2}`-Lipschitz for
  `d_{g_{s+D}}`.

The last result uses two hypotheses beyond the heat-kernel contract:
- `MetricFamilyTimeDifferentiableOn g (Ioo a b)`: time differentiability of the metric pairing,
  part of the source's smoothness of the flow;
- `MetricFamilyGradientNormContinuousOn g a b`: an unproved regularity contract. It asks that
  `|∇V_r|²_{g_{s+r}}` be continuous on the closed slab for jointly smooth `V`. The pinned
  DifferentialGeometry proves this on open time sets only (`gradSq_joint`).
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The evolving heat evolution of `Φ ∘ f` from time `s`, after elapsed time `r`. -/
def evolvingPhiEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (s : ℝ)
    (f : M → ℝ) (r : ℝ) (x : M) : ℝ :=
  ∫ y, gaussianProfile (f y) ∂timeKernel (sliceVolume g) K s (s + r) x

/-- The evolving heat evolution in `Φ`-coordinates: `W(r, x) = √(r + c) Φ⁻¹(U(r, x))`. -/
def evolvingPhiCoordinate (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (s : ℝ)
    (f : M → ℝ) (c r : ℝ) (x : M) : ℝ :=
  Real.sqrt (r + c) * gaussianQuantileReal (evolvingPhiEvolution g K s f r x)

/-- Time differentiability of the metric pairing `r ↦ (g r).inner x` on a set of times, part of
the smoothness of a smooth family of metrics. -/
def MetricFamilyTimeDifferentiableOn (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∀ x : M, DifferentiableAt ℝ (fun r => (g r).inner x) t

/-- **Regularity contract (unproved).** For every starting time `s ∈ [a, b)` and every `V`
jointly smooth on `[0, b - s] × M`, the squared gradient norm `|∇V_r|²_{g_{s+r}}` is continuous
on `[0, b - s] × M`, including the closed ends. DifferentialGeometry's `gradSq_joint` gives
this on open time sets. -/
def MetricFamilyGradientNormContinuousOn (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    Prop :=
  ∀ s ∈ Ico a b, ∀ V : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => V p.1 p.2)
      (Icc 0 (b - s) ×ˢ univ) →
    ContinuousOn (fun p : ℝ × M => normGradSqFun (I := I) (g (s + p.1)) (V p.1) p.2)
      (Icc 0 (b - s) ×ˢ univ)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- At elapsed time `0` the evolution is the initial value. -/
theorem evolvingPhiEvolution_zero (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s : ℝ) (f : M → ℝ) (x : M) : evolvingPhiEvolution g K s f 0 x = gaussianProfile (f x) := by
  have := borelSpace_borelOf M
  rw [evolvingPhiEvolution, add_zero, timeKernel_self, Kernel.id_apply, integral_dirac]

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The evolution of continuous data takes values in `(0, 1)`. -/
theorem evolvingPhiEvolution_mem_Ioo (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (hs : a ≤ s) (hr : 0 ≤ r) (hrb : s + r ≤ b) {f : M → ℝ} (hf : Continuous f) (x : M) :
    evolvingPhiEvolution g K s f r x ∈ Ioo (0 : ℝ) 1 := by
  have := borelSpace_borelOf M
  have := (isReproducingDensity_of_isEvolvingHeatKernel hK).isMarkovKernel_timeKernel
    (s := s) (t := s + r) ⟨hs, by linarith⟩ ⟨by linarith, hrb⟩
  exact integral_gaussianProfile_mem_Ioo _ hf.measurable

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Evolutions of uniformly close data are uniformly close. -/
theorem abs_evolvingPhiEvolution_sub_le (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (hs : a ≤ s) (hr : 0 ≤ r) (hrb : s + r ≤ b) {f h : M → ℝ} (hf : Continuous f)
    (hh : Continuous h) {ε : ℝ} (hε : ∀ y, |h y - f y| ≤ ε) (x : M) :
    |evolvingPhiEvolution g K s h r x - evolvingPhiEvolution g K s f r x| ≤
      gaussianSlope * ε := by
  have := borelSpace_borelOf M
  have := (isReproducingDensity_of_isEvolvingHeatKernel hK).isMarkovKernel_timeKernel
    (s := s) (t := s + r) ⟨hs, by linarith⟩ ⟨by linarith, hrb⟩
  set μ := timeKernel (sliceVolume g) K s (s + r) x
  have hb (k : M → ℝ) (hk : Continuous k) : Integrable (fun y => gaussianProfile (k y)) μ :=
    Integrable.of_bound (continuous_gaussianProfile.comp hk).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;>
          linarith [(gaussianProfile_mem_Ioo (k y)).1, (gaussianProfile_mem_Ioo (k y)).2])
  rw [evolvingPhiEvolution, evolvingPhiEvolution, ← integral_sub (hb h hh) (hb f hf)]
  calc |∫ y, (gaussianProfile (h y) - gaussianProfile (f y)) ∂μ|
      ≤ ∫ y, |gaussianProfile (h y) - gaussianProfile (f y)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, (gaussianSlope : ℝ) * ε ∂μ := by
        refine integral_mono ((hb h hh).sub (hb f hf)).abs (integrable_const _) fun y => ?_
        have := lipschitzWith_gaussianProfile.dist_le_mul (h y) (f y)
        rw [Real.dist_eq, Real.dist_eq] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hε y) gaussianSlope.coe_nonneg)
    _ = gaussianSlope * ε := by simp

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Joint smoothness of the evolution of smooth data on `[0, b - s] × M`. -/
theorem contMDiffOn_evolvingPhiEvolution (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => evolvingPhiEvolution g K s f p.1 p.2) (Icc 0 (b - s) ×ˢ univ) :=
  contMDiffOn_integral_timeKernel_shift hK hs (contDiff_gaussianProfile.comp_contMDiff hf)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The slices of the evolution of smooth data are smooth on `[0, b - s]`. -/
theorem contMDiff_evolvingPhiEvolution (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {r : ℝ}
    (hr : r ∈ Icc 0 (b - s)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (evolvingPhiEvolution g K s f r) :=
  contMDiff_integral_timeKernel_slice hK hs (contDiff_gaussianProfile.comp_contMDiff hf) hr

omit [NeZero (Module.finrank ℝ E)] in
/-- The heat equation for the evolution of smooth data, with the Laplacian of `g_{s+r}`. -/
theorem hasDerivAt_evolvingPhiEvolution (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {r : ℝ}
    (hr : r ∈ Ioo 0 (b - s)) (x : M) :
    HasDerivAt (fun r' => evolvingPhiEvolution g K s f r' x)
      (ΔG (I := I) (g (s + r)) ⟨evolvingPhiEvolution g K s f r,
        contMDiff_evolvingPhiEvolution hK hs hf ⟨hr.1.le, hr.2.le⟩⟩ x) r :=
  hasDerivAt_integral_timeKernel_shift hK hs (contDiff_gaussianProfile.comp_contMDiff hf) hr x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Joint smoothness of the `Φ`-coordinate evolution on `[0, b - s] × M`. -/
theorem contMDiffOn_evolvingPhiCoordinate (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} (hc : 0 < c) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => evolvingPhiCoordinate g K s f c p.1 p.2) (Icc 0 (b - s) ×ˢ univ) := by
  intro p hp
  have hU := contMDiffOn_evolvingPhiEvolution hK hs hf p hp
  have hmem := evolvingPhiEvolution_mem_Ioo hK hs.1 hp.1.1 (by linarith [hp.1.2]) hf.continuous
    p.2
  have hq : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => gaussianQuantileReal (evolvingPhiEvolution g K s f q.1 q.2))
      (Icc 0 (b - s) ×ˢ univ) p :=
    (contDiffOn_gaussianQuantileReal.contDiffAt
      (Ioo_mem_nhds hmem.1 hmem.2)).comp_contMDiffWithinAt
        (f := fun q : ℝ × M => evolvingPhiEvolution g K s f q.1 q.2) (x := p) hU
  have hsq : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => Real.sqrt (q.1 + c)) (Icc 0 (b - s) ×ˢ univ) p :=
    (((Real.contDiffAt_sqrt (by linarith [hp.1.1] : p.1 + c ≠ 0)).comp p.1
      (contDiffAt_id.add contDiffAt_const)).comp_contMDiffAt contMDiffAt_fst).contMDiffWithinAt
  exact hsq.mul hq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The slices of the `Φ`-coordinate evolution of smooth data are smooth on `[0, b - s]`. -/
theorem contMDiff_evolvingPhiCoordinate (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    {r : ℝ} (hr : r ∈ Icc 0 (b - s)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (evolvingPhiCoordinate g K s f c r) := by
  have hmem := evolvingPhiEvolution_mem_Ioo hK hs.1 hr.1 (by linarith [hr.2]) hf.continuous
  exact contMDiff_const.mul (contMDiff_gaussianQuantileReal_comp
    (contMDiff_evolvingPhiEvolution hK hs hf hr) hmem)

omit [NeZero (Module.finrank ℝ E)] in
/-- The time derivative of the `Φ`-coordinate evolution at interior times. -/
theorem hasDerivAt_evolvingPhiCoordinate (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} (hc : 0 < c) {r : ℝ}
    (hr : r ∈ Ioo 0 (b - s)) (x : M) :
    HasDerivAt (fun r' => evolvingPhiCoordinate g K s f c r' x)
      (gaussianQuantileReal (evolvingPhiEvolution g K s f r x) / (2 * Real.sqrt (r + c)) +
        Real.sqrt (r + c) *
          (quantileSlope (gaussianQuantileReal (evolvingPhiEvolution g K s f r x)) *
            ΔG (I := I) (g (s + r)) ⟨evolvingPhiEvolution g K s f r,
              contMDiff_evolvingPhiEvolution hK hs hf ⟨hr.1.le, hr.2.le⟩⟩ x)) r := by
  have hrc : r + c ≠ 0 := by linarith [hr.1]
  have h1 : HasDerivAt (fun r' => Real.sqrt (r' + c)) (1 / (2 * Real.sqrt (r + c))) r := by
    simpa using ((hasDerivAt_id r).add_const c).sqrt hrc
  have h2 := (hasDerivAt_gaussianQuantileReal (evolvingPhiEvolution_mem_Ioo hK hs.1 hr.1.le
    (by linarith [hr.2]) hf.continuous x)).comp r (hasDerivAt_evolvingPhiEvolution hK hs hf hr x)
  have h3 := h1.mul h2
  refine HasDerivAt.congr_deriv (f := fun r' => evolvingPhiCoordinate g K s f c r' x) h3 ?_
  simp only [Function.comp_apply, quantileSlope]
  ring

omit [NeZero (Module.finrank ℝ E)] in
/-- **The transformed heat equation along the evolving metric.** At interior times,
`∂_r W = Δ_{g_{s+r}} W - (2(r + c))⁻¹ W (|∇W|²_{g_{s+r}} - 1)`. -/
theorem deriv_evolvingPhiCoordinate (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} (hc : 0 < c) {r : ℝ}
    (hr : r ∈ Ioo 0 (b - s)) (hW : ContMDiff I 𝓘(ℝ, ℝ) ∞ (evolvingPhiCoordinate g K s f c r))
    (x : M) :
    deriv (fun r' => evolvingPhiCoordinate g K s f c r' x) r =
      ΔG (I := I) (g (s + r)) ⟨evolvingPhiCoordinate g K s f c r, hW⟩ x -
        (2 * (r + c))⁻¹ * (evolvingPhiCoordinate g K s f c r x *
          (normGradSqFun (I := I) (g (s + r)) (evolvingPhiCoordinate g K s f c r) x - 1)) := by
  have hU := contMDiff_evolvingPhiEvolution hK hs hf ⟨hr.1.le, hr.2.le⟩
  have hmem := evolvingPhiEvolution_mem_Ioo hK hs.1 hr.1.le (by linarith [hr.2]) hf.continuous
  have ha2 : Real.sqrt (r + c) ^ 2 = r + c := Real.sq_sqrt (by linarith [hr.1])
  have hWfun : evolvingPhiCoordinate g K s f c r =
      fun y => Real.sqrt (r + c) * gaussianQuantileReal (evolvingPhiEvolution g K s f r y) :=
    rfl
  have hWs : ContMDiff I 𝓘(ℝ, ℝ) ∞
      fun y => Real.sqrt (r + c) * gaussianQuantileReal (evolvingPhiEvolution g K s f r y) :=
    hWfun ▸ hW
  rw [(hasDerivAt_evolvingPhiCoordinate hK hs hf hc hr x).deriv,
    laplacian_congr (g (s + r)) hW hWs hWfun x,
    laplacian_const_mul_quantile (g (s + r)) (Real.sqrt (r + c)) hU hmem hWs x, hWfun,
    normGradSqFun_const_mul_quantile (g (s + r)) (Real.sqrt (r + c))
      ((hU x).mdifferentiableAt (by simp)) (hmem x)]
  rw [show (2 * (r + c))⁻¹ = (2 * Real.sqrt (r + c) ^ 2)⁻¹ by rw [ha2]]
  field_simp
  ring

end Bamler.SmoothFlow

end
