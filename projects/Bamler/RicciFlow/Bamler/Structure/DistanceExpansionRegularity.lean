/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionTest
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.ExponentialDensity

/-! # Regularity of the distance-expansion test -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Positivity only needs a positive forward scale. -/
theorem selfsimilarHeatTest_pos (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T s : ℝ) (p : M) (W : ℝ) {t : ℝ} (hst : s < t) (x : M) :
    0 < selfsimilarHeatTest g K T s p W t x :=
  mul_pos (prefactor_pos _ (sub_pos.mpr hst)) (Real.exp_pos _)

variable [T2Space M] [CompactSpace M]

/-- Spatial smoothness holds at every valid earlier kernel time. -/
theorem selfsimilarHeatTest_contMDiff
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (p : M) (W : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (selfsimilarHeatTest g K T s p W t) := by
  have hf := kernelPotential_contMDiff hK has htT hTb p
  exact contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp
    (((contMDiff_const.mul (hf.sub contMDiff_const)).div_const (t - s)).neg))

/-- Joint smoothness on any earlier-time domain with positive forward scale,
including the initial kernel slab face. No flow equation is needed. -/
theorem selfsimilarHeatTest_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (p : M) (W : ℝ)
    {J : Set ℝ} (hJ : J ⊆ Ico a T) (hs : ∀ t ∈ J, s < t) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (selfsimilarHeatTest g K T s p W)) (J ×ˢ univ) := by
  let n := Module.finrank ℝ E
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono hJ Subset.rfl)
  have he : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => Real.exp
        (-((T - q.1) * (kernelPotential g K q.1 T p q.2 - W) / (q.1 - s)) -
          (n : ℝ) / 2 * Real.log (q.1 - s) - (n : ℝ) / 2 * Real.log (4 * Real.pi)))
      (J ×ˢ univ) := by
    intro q hq
    have hσ : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun r : ℝ × M => r.1 - s) (J ×ˢ univ) q :=
      contMDiffWithinAt_fst.sub contMDiffWithinAt_const
    have hσ0 := (sub_pos.mpr (hs q.1 hq.1)).ne'
    have hlog := (Real.contDiffAt_log.mpr hσ0).comp_contMDiffWithinAt
      (f := fun r : ℝ × M => r.1 - s) (x := q) hσ
    have hF : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun r : ℝ × M => (T - r.1) * (kernelPotential g K r.1 T p r.2 - W))
        (J ×ˢ univ) q := (contMDiffWithinAt_const.sub contMDiffWithinAt_fst).mul
          ((hf q hq).sub contMDiffWithinAt_const)
    exact Real.contDiff_exp.contMDiff.contMDiffAt.comp_contMDiffWithinAt q
      ((((hF.div₀ hσ hσ0).neg).sub (contMDiffWithinAt_const.mul hlog)).sub contMDiffWithinAt_const)
  apply he.congr
  intro q hq
  exact congrFun (perelmanDensity_eq_exp_log n (sub_pos.mpr (hs q.1 hq.1))
    (fun x => (T - q.1) * (kernelPotential g K q.1 T p x - W) / (q.1 - s))) q.2

end RicciFlow.Bamler.Structure
