/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Heat.Kernel.Positivity
import DifferentialGeometry.Analysis.Heat.Kernel.Semigroup
import RicciFlow.Analysis.Heat.SmoothKernelMeasure

/-!
# The heat kernel of a static metric is a reproducing density

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7,
displays (3.9)–(3.11), for the constant family `g_t ≡ g` on a compact connected boundaryless
manifold (a super Ricci flow exactly when `Ric_g ≥ 0`). Then the heat kernel of (3.9) is
`K(x,t;y,s) = H_g(t - s, x, y)`, where `H_g` is the spectral heat kernel
`DifferentialGeometry.Analysis.HeatEquation.heatKernel` of the pinned DifferentialGeometry
library, and every `dg_s` is the Riemannian volume of `g`.

This file proves, for every set of times, the four density inputs of
`RicciFlow.Analysis.Heat.SmoothKernel.IsReproducingDensity`, from the library's proved facts:
- joint measurability, from `continuousOn_heatKernel` and second countability of the manifold;
- positivity, `heatKernel_pos` (this uses connectedness);
- unit mass `∫ K(x,t;·,s) dg = 1`, `integral_heatKernel`;
- the reproduction formula, `heatKernel_convolution` with `(t - s) + (s - r) = t - r`.

Consequently the static conjugate heat-kernel measures form a reproducing Markov family:
journal Definition 3.1(4),(5),(7) for static flows (`isMarkovKernel_staticHeatKernel`,
`staticHeatKernel_comp`). This is the static case of the heat-kernel input of Theorem 3.36;
the evolving case is the separate, still unproved contract
`RicciFlow.Analysis.Heat.Evolving.CompactEvolvingHeatKernelConclusion`.
-/

open MeasureTheory ProbabilityTheory Set
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The static heat-kernel density `K(x,t;y,s) = H_g(t - s, x, y)`. -/
def staticHeatDensity (g : SmoothRiemannianMetric I M) : M → ℝ → M → ℝ → ℝ :=
  fun x t y s => heatKernel g (t - s) x y

/-- The static background measures: the Riemannian volume of `g` at every time. -/
def staticVolume (g : SmoothRiemannianMetric I M) : ℝ → Measure M :=
  fun _ => riemannianVolumeMeasure I M g

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The static background measures are finite. -/
instance isFiniteMeasure_staticVolume (g : SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (staticVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- At a fixed positive time the heat kernel is jointly continuous in its two space variables. -/
theorem continuous_heatKernel_uncurry (g : SmoothRiemannianMetric I M) {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun q : M × M => heatKernel g τ q.1 q.2 :=
  (continuousOn_heatKernel g).comp_continuous (continuous_const.prodMk continuous_id)
    fun _ => ⟨hτ, mem_univ _⟩

/-- **Static heat kernels are reproducing densities.** On a compact connected boundaryless
manifold, `K(x,t;y,s) = H_g(t - s, x, y)` against the Riemannian volume satisfies joint
measurability, positivity, unit mass and the reproduction formula at all times. -/
theorem isReproducingDensity_staticHeatDensity [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (J : Set ℝ) :
    IsReproducingDensity (staticVolume g) (staticHeatDensity g) J where
  measurable s _ t _ hst := by
    have := borelSpace_borelOf M
    have := I.secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact H M
    exact (continuous_heatKernel_uncurry g (sub_pos.mpr hst)).measurable
  pos s _ t _ hst x y := heatKernel_pos g (sub_pos.mpr hst) x y
  mass s _ t _ hst x := integral_heatKernel g (sub_pos.mpr hst) x
  reproduction r _ s _ t _ hrs hst x z := by
    have h := heatKernel_convolution g (sub_pos.mpr hrs) (sub_pos.mpr hst) x z
    simp only [staticHeatDensity, staticVolume]
    rw [h, sub_add_sub_cancel]

/-- The static conjugate heat-kernel measures `ν_{x,t;s} = H_g(t - s, x, ·) dg` for `s < t`
and `δ_x` for `s = t`. -/
def staticHeatKernel (g : SmoothRiemannianMetric I M) (s t : ℝ) : Kernel M M :=
  timeKernel (staticVolume g) (staticHeatDensity g) s t

/-- Every static conjugate heat-kernel measure is a probability measure. -/
instance isMarkovKernel_staticHeatKernel [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (s t : ℝ) : IsMarkovKernel (staticHeatKernel g s t) :=
  (isReproducingDensity_staticHeatDensity g univ).isMarkovKernel_timeKernel (mem_univ s)
    (mem_univ t)

/-- **The reproduction formula** (journal Definition 3.1(7)) for static heat kernels, for all
`r ≤ s ≤ t`. -/
theorem staticHeatKernel_comp [ConnectedSpace M] (g : SmoothRiemannianMetric I M) {r s t : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    staticHeatKernel g r s ∘ₖ staticHeatKernel g s t = staticHeatKernel g r t :=
  (isReproducingDensity_staticHeatDensity g univ).timeKernel_comp (mem_univ r) (mem_univ s)
    (mem_univ t) hrs hst

/-- Equal-time static kernels are point masses (journal Definition 3.1(5)). -/
@[simp] theorem staticHeatKernel_self (g : SmoothRiemannianMetric I M) (t : ℝ) :
    staticHeatKernel g t t = Kernel.id :=
  timeKernel_self _ _ t

/-- Strictly earlier static kernel rows have the heat-kernel density against the volume. -/
theorem staticHeatKernel_apply (g : SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (x : M) (A : Set M) :
    staticHeatKernel g s t x A =
      ∫⁻ y in A, ENNReal.ofReal (heatKernel g (t - s) x y) ∂riemannianVolumeMeasure I M g := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  rw [staticHeatKernel, timeKernel_of_lt _ _ hst]
  exact densityKernel_apply _ (continuous_heatKernel_uncurry g (sub_pos.mpr hst)).measurable x A

end RicciFlow.Analysis.Heat.SmoothKernel

end
