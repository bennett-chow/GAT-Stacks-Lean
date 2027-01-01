import Mathlib.Geometry.Manifold.Algebra.SMul
import Continuation.SignatureSmoothContractible.Contraction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The smooth contraction and the canonical homology comparison on a star-convex open subset. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : TopologicalSpace.Opens E} {c : E}

/-- The straight-line contraction of a star-shaped open set onto its centre `c`,
reparametrised by a smooth transition function so that it is defined for all times:
`(s, x) ↦ (1 - φ s) • c + φ s • x`. -/
def starContraction (hU : StarConvex ℝ c (U : Set E)) : ℝ × U → U :=
  fun p => ⟨(1 - Real.smoothTransition p.1) • c + Real.smoothTransition p.1 • (p.2 : E),
    hU p.2.2 (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)⟩

theorem contMDiff_starContraction (hU : StarConvex ℝ c (U : Set E)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (starContraction hU) := by
  intro p
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × U => 1 - Real.smoothTransition p.1) :=
    (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × U => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × U => (p.2 : E)) :=
    contMDiff_subtype_val.comp contMDiff_snd
  exact ((hψ.smul contMDiff_const).add (hφ.smul hx)) p

theorem starContraction_zero (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) (x : U) :
    starContraction hU (0, x) = ⟨c, hc⟩ := by
  apply Subtype.ext
  simp [starContraction, Real.smoothTransition.zero]

theorem starContraction_one (hU : StarConvex ℝ c (U : Set E)) (x : U) :
    starContraction hU (1, x) = x := by
  apply Subtype.ext
  simp [starContraction, Real.smoothTransition.one]

/-- The canonical smooth-to-continuous map is bijective on star-shaped opens, in every degree. -/
theorem smoothToSingularHomologyMap_bijective_of_starConvex
    (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := 𝓘(ℝ, E)) (M := U) k) :=
  smoothToSingularHomologyMap_bijective_of_contraction (contMDiff_starContraction hU)
    (starContraction_zero hU hc) (starContraction_one hU) k

end IndexTheory.DeRham
