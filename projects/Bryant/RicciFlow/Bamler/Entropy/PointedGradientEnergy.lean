/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Continuity of the actual weighted gradient and exponential terms -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted gradient and exponential terms are continuous on every
nondegenerate closed band before the pole, including the earliest face. -/
theorem integral_exp_kernelPotential_gradient_terms_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b) (p : M) (α : ℝ) :
    ContinuousOn (fun t =>
      let f := kernelPotential g K t T p
      let q := normGradSqFun (g t) f
      ∫ x, (q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) +
        1 / (T - t)) * Real.exp (2 * α * f x) ∂conjugateKernelMeasure g K T p t)
      (Icc s d) := by
  let f := fun t => kernelPotential g K t T p
  let q := fun t => normGradSqFun (g t) (f t)
  have htime : Icc s d ⊆ Ico a T := fun _ ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc s d ⊆ Icc a b from fun _ ht => ⟨(htime ht).1, (htime ht).2.le.trans hTb⟩)
    Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono (prod_mono htime Subset.rfl)
  have hq : ContinuousOn (fun z : ℝ × M => q z.1 z.2) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hm f hf
  have he (c : ℝ) : ContinuousOn (fun z : ℝ × M => Real.exp (c * f z.1 z.2))
      (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hτ : ContinuousOn (fun z : ℝ × M => T - z.1) (Icc s d ×ˢ univ) :=
    continuousOn_const.sub continuous_fst.continuousOn
  have hinv : ContinuousOn (fun z : ℝ × M => 1 / (T - z.1)) (Icc s d ×ˢ univ) :=
    continuousOn_const.div hτ (fun z hz => (sub_pos.mpr (htime hz.1).2).ne')
  let F : ℝ → M → ℝ := fun t x =>
    (q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) +
      1 / (T - t)) * Real.exp (2 * α * f t x)
  have hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (((hq.add (hτ.mul (hq.pow 2))).add (hinv.mul (he α))).add hinv).mul (he (2 * α))
  have hJ : Icc s d ⊆ Icc a T := fun _ ht => ⟨(htime ht).1, (htime ht).2.le⟩
  exact hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans hdT)) hTb p hJ F hF

end RicciFlow.Bamler.Entropy
