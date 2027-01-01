import IndexTheory.Tensor.ModelForms
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel
import DifferentialGeometry.Tensor.Exterior.Pullback
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-! # Compactly supported extensions of forms on open Euclidean sets -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A smooth form on an open subset of its vector-space model has smooth
alternating-map coefficients in the canonical model coordinates. -/
theorem contMDiff_opens_coefficients (U : TopologicalSpace.Opens E)
    (β : DifferentialForm 𝓘(ℝ,E) U k) :
    ContMDiff (M := U) (M' := E [⋀^Fin k]→L[ℝ] ℝ) 𝓘(ℝ,E) 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      ((fun x : U => β x) : U → E [⋀^Fin k]→L[ℝ] ℝ) := by
  intro x
  have h := (contMDiffAt_section (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ,E))
      ℝ (Bundle.Trivial U ℝ)) x).mp (β.contMDiff x)
  apply h.congr_of_eventuallyEq
  filter_upwards [] with y
  rw [continuousAlternatingMap_trivializationAt_apply, symmL_opens_model]
  ext v
  rfl

variable [FiniteDimensional ℝ E]

/-- Every smooth differential form on an open Euclidean set extends to a global
compactly supported smooth form agreeing on a neighborhood of a prescribed
compact subset. This holds in every degree, including top degree. -/
theorem exists_compactSupport_extension_on_isCompact
    (U : TopologicalSpace.Opens E) (β : DifferentialForm 𝓘(ℝ,E) U k)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ γ : DifferentialForm 𝓘(ℝ,E) E k,
      And (HasCompactSupport (α := E) (β := E [⋀^Fin k]→L[ℝ] ℝ) ((fun x : E => γ x) : E → E [⋀^Fin k]→L[ℝ] ℝ))
      (∃ V : TopologicalSpace.Opens E, And (K ⊆ V) (
        ∃ hVU : V ≤ U,
          DifferentialForm.pullback (Subtype.val : V → E) contMDiff_subtype_val γ =
            DifferentialForm.pullback (TopologicalSpace.Opens.inclusion hVU)
              (contMDiff_inclusion hVU) β)) := by
  let f : E → E [⋀^Fin k]→L[ℝ] ℝ :=
    Function.extend (Subtype.val : U → E) (fun x => β x) (fun _ => 0)
  have hf : ContDiffOn ℝ ∞ f U := by
    intro x hx
    have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (f ∘ (Subtype.val : U → E)) ⟨x,hx⟩ := by
      rw [show f ∘ (Subtype.val : U → E) = (fun x => β x) from
        Function.extend_comp Subtype.val_injective _ _]
      exact (contMDiff_opens_coefficients U β).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hs)).contDiffWithinAt
  obtain ⟨A,hA,hAc,hAe⟩ :=
    Analysis.exists_contDiff_compactSupport_extension_on_isCompact hK U.isOpen hKU hf
  obtain ⟨V,hVo,hKV,hVA⟩ := mem_nhdsSet_iff_exists.mp hAe
  let W : TopologicalSpace.Opens E := ⟨V ∩ U,hVo.inter U.isOpen⟩
  have hWU : W ≤ U := inter_subset_right
  refine ⟨ofContDiff A hA,hAc,W,fun x hx => ⟨hKV hx,hKU hx⟩,hWU,?_⟩
  apply ContMDiffSection.ext
  intro x
  rw [pullback_apply, pullback_apply, mfderiv_subtype_val, mfderiv_opens_incl]
  change A x.val = β (TopologicalSpace.Opens.inclusion hWU x)
  rw [hVA x.property.1]
  exact congrFun (Function.extend_comp
    (f := (Subtype.val : U → E)) Subtype.val_injective
    ((fun x : U => β x) : U → E [⋀^Fin k]→L[ℝ] ℝ)
    (fun _ : E => (0 : E [⋀^Fin k]→L[ℝ] ℝ)))
    (TopologicalSpace.Opens.inclusion hWU x)

end DifferentialGeometry.DifferentialForm
