/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth actual integration of compact continuous families

The original finite-measure integral is a bounded linear functional on the
compact supremum-norm space. Multiplying two smooth compact families and
applying this functional yields their genuine jointly smooth integral pairing.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold
namespace ContinuousMap
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P]

/-- The actual finite-measure integral, as a bounded linear functional on
the original compact continuous-map space. -/
def compactIntegralCLM (μ : Measure P) [IsFiniteMeasure μ] : C(P, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ p, f p ∂μ
       map_add' := fun f g => integral_add
        (integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ))
        (integrableOn_univ.mp (g.continuous.continuousOn.integrableOn_compact isCompact_univ))
       map_smul' := fun c f => integral_smul c f } : C(P, ℝ) →ₗ[ℝ] ℝ)
    (μ.real univ) (fun f => by
      change ‖∫ p, f p ∂μ‖ ≤ μ.real univ * ‖f‖
      simpa only [mul_comm] using norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall (fun p => norm_coe_le_norm f p)))

/-- The bounded functional evaluates to the original Bochner integral. -/
theorem compactIntegralCLM_apply (μ : Measure P) [IsFiniteMeasure μ] (f : C(P, ℝ)) :
    compactIntegralCLM μ f = ∫ p, f p ∂μ := rfl

/-- Genuine smooth compact families have a genuinely smooth integral
pairing against a fixed finite measure. -/
theorem contMDiffOn_integral_pairing
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] {n : ℕ∞ω}
    (μ : Measure P) [IsFiniteMeasure μ] {S : Set X} {f g : X → C(P, ℝ)}
    (hf : ContMDiffOn I 𝓘(ℝ, C(P, ℝ)) n f S)
    (hg : ContMDiffOn I 𝓘(ℝ, C(P, ℝ)) n g S) :
    ContMDiffOn I 𝓘(ℝ, ℝ) n (fun x => ∫ p, f x p * g x p ∂μ) S := by
  have hm : ContDiff ℝ n (fun p : C(P, ℝ) × C(P, ℝ) => p.1 * p.2) :=
    contDiff_fst.mul contDiff_snd
  exact (compactIntegralCLM μ).contDiff.contMDiff.comp_contMDiffOn
    (hm.contMDiff.comp_contMDiffOn (hf.prodMk_space hg))

end ContinuousMap
