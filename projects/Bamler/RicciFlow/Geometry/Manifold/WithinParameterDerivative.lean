/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.PartialMfderiv.TimeDerivative
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Time differentiation within the original domain

The within-time derivative preserves joint regularity with a manifold
parameter. Ordinary time derivatives agree almost everywhere on a closed
interval, regardless of the function's behavior outside that interval.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating in the first variable within its original time domain
loses one derivative and preserves joint manifold regularity. -/
theorem ContMDiffOn.derivWithin_fst {J : Set ℝ} {U : Set M} {m n : ℕ∞ω}
    {f : ℝ × M → F}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) n f (J ×ˢ U))
    (hJ : UniqueDiffOn ℝ J) (hmn : m + 1 ≤ n) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) m
      (fun p : ℝ × M => derivWithin (fun t => f (t, p.2)) J p.1) (J ×ˢ U) := by
  intro p₀ hp₀
  have harg : ContMDiffWithinAt ((𝓘(ℝ).prod I).prod 𝓘(ℝ))
      (𝓘(ℝ).prod I) n (fun q : (ℝ × M) × ℝ => (q.2, q.1.2))
      ((J ×ˢ U) ×ˢ J) (p₀, p₀.1) :=
    contMDiffWithinAt_snd.prodMk contMDiffWithinAt_fst.snd
  have hC : ContMDiffWithinAt ((𝓘(ℝ).prod I).prod 𝓘(ℝ))
      𝓘(ℝ, F) n (fun q : (ℝ × M) × ℝ => f (q.2, q.1.2))
      ((J ×ˢ U) ×ˢ J) (p₀, p₀.1) :=
    (hf p₀ hp₀).comp (f := fun q : (ℝ × M) × ℝ => (q.2, q.1.2)) (g := f)
      (p₀, p₀.1) harg (fun q hq => ⟨hq.2, hq.1.2⟩)
  have hd := ContMDiffWithinAt.mfderivWithin_apply
    (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, F))
    (f := fun (p : ℝ × M) (t : ℝ) => f (t, p.2))
    (g := fun p : ℝ × M => p.1) (g₁ := fun p : ℝ × M => p)
    (g₂ := fun _ : ℝ × M => (1 : ℝ)) (x₀ := p₀)
    hC contMDiffWithinAt_fst contMDiffWithinAt_id contMDiffWithinAt_const hmn
    (mapsTo_id _) hp₀ (fun _ hp => hp.1) hJ.uniqueMDiffOn
  convert hd using 1
  funext p
  simp only [inTangentCoordinates, mfderivWithin_eq_fderivWithin]
  dsimp only [ContinuousLinearMap.inCoordinates]
  simp only [Prod.mk.eta, TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space]
  change derivWithin (fun t => f (t, p.2)) J p.1 =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2))).symm
        (fderivWithin ℝ (fun t => f (t, p.2)) J p.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1))))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl

namespace RicciFlow.Analysis.Calculus

/-- Off-interval behavior does not change time integrals of derivatives:
ordinary and within derivatives agree simultaneously for every parameter
away from the two time endpoints. No regularity hypothesis is needed. -/
theorem eventually_deriv_eq_derivWithin_Icc
    {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → X → V) (s d : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc s d),
      ∀ x, deriv (fun r => f r x) t = derivWithin (fun r => f r x) (Icc s d) t := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  intro x
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

end RicciFlow.Analysis.Calculus
