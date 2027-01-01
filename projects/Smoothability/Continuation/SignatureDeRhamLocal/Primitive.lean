import Continuation.SignatureDeRhamLocal.Coordinates
import Continuation.SignatureDeRhamCone.Cone

/-! A smooth primitive on the whole open star-shaped set in its own tangent bundle. -/

noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm ContinuousAlternatingMap
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

theorem formCoord_modelSpace (x₀ : E) (F : E → E [⋀^Fin k]→L[ℝ] ℝ) :
    formCoord 𝓘(ℝ, E) x₀ F = F := by
  funext x
  ext v
  simp only [formCoord, TangentBundle.symmL_model_space]
  rfl

omit [NormedSpace ℝ E] in
theorem mem_chartAt_source_opens_modelSpace (W : Opens E) (p z : W) :
    z ∈ (chartAt E p).source := by
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  simp

theorem symmL_opens_modelSpace (W : Opens E) (p z : W) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ z = (1 : E →L[ℝ] E) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chartAt_source_opens_modelSpace W p z),
    tangentCoordChange_opens p z z (by simp), TangentBundle.coordChange_model_space]

theorem trivializationAt_opens_modelSpace_apply (W : Opens E) (p z : W)
    (L : Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial W ℝ) z) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Bundle.Trivial W ℝ)) p ⟨z, L⟩).2 = L := by
  rw [continuousAlternatingMap_trivializationAt_apply (m := k) (IM := 𝓘(ℝ, E)) (M := W)
    (x₀ := p) (x := z) (L := L), symmL_opens_modelSpace]
  ext v
  rfl

theorem extChartAt_opens_modelSpace_apply (W : Opens E) (p z : W) :
    extChartAt 𝓘(ℝ, E) p z = z := rfl

theorem extChartAt_opens_modelSpace_symm (W : Opens E) (p : W) {y : E} (hy : y ∈ W) :
    (extChartAt 𝓘(ℝ, E) p).symm y = ⟨y, hy⟩ := by
  have h := (extChartAt 𝓘(ℝ, E) p).left_inv (x := ⟨y, hy⟩)
    (by rw [extChartAt_source]; exact mem_chartAt_source_opens_modelSpace W p _)
  rwa [extChartAt_opens_modelSpace_apply] at h

theorem exteriorDerivative_opens_modelSpace_apply (W : Opens E)
    (α : DifferentialForm 𝓘(ℝ, E) W k) (p : W) :
    exteriorDerivative α p = extDeriv (extendByZero 𝓘(ℝ, E) α) (p : E) := by
  have h := exteriorDerivative_localRepresentation α (x₀ := p) (x := p)
    (mem_extChartAt_source p)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)) (M := W) (x := p))
  rw [trivializationAt_opens_modelSpace_apply, extChartAt_opens_modelSpace_apply] at h
  refine h.trans (Filter.EventuallyEq.extDeriv_eq ?_)
  filter_upwards [W.isOpen.mem_nhds p.2] with y hy
  rw [extChartAt_opens_modelSpace_symm W p hy, trivializationAt_opens_modelSpace_apply,
    extendByZero_of_mem 𝓘(ℝ, E) α hy]

theorem contDiffOn_extendByZero_modelSpace (W : Opens E) (α : DifferentialForm 𝓘(ℝ, E) W k) :
    ContDiffOn ℝ ∞ (extendByZero 𝓘(ℝ, E) α) W := by
  intro x hx
  have h := contMDiffAt_formCoord_extendByZero 𝓘(ℝ, E) α hx
  rw [formCoord_modelSpace] at h
  exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt

/-- A model form smooth on the open set `W`, as a library form on `W`. -/
def ofModelForm (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A W) :
    DifferentialForm 𝓘(ℝ, E) W k :=
  formOnOpensOfCoord 𝓘(ℝ, E) W A fun x hx => by
    rw [formCoord_modelSpace]
    exact contMDiffAt_iff_contDiffAt.mpr (hA.contDiffAt (W.isOpen.mem_nhds hx))

theorem ofModelForm_apply (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A W) (p : W) : ofModelForm W A hA p = A p :=
  rfl

theorem exteriorDerivative_ofModelForm_apply (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A W) (p : W) :
    exteriorDerivative (ofModelForm W A hA) p = extDeriv A p := by
  rw [exteriorDerivative_opens_modelSpace_apply]
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [W.isOpen.mem_nhds p.2] with y hy
  exact extendByZero_of_mem _ _ hy

theorem extendByZero_exteriorDerivative_modelSpace (W : Opens E)
    (α : DifferentialForm 𝓘(ℝ, E) W k) {x : E} (hx : x ∈ W) :
    extendByZero 𝓘(ℝ, E) (exteriorDerivative α) x = extDeriv (extendByZero 𝓘(ℝ, E) α) x :=
  (extendByZero_of_mem 𝓘(ℝ, E) _ hx).trans (exteriorDerivative_opens_modelSpace_apply W α ⟨x, hx⟩)

theorem ofModelForm_extendByZero (W : Opens E) (α : DifferentialForm 𝓘(ℝ, E) W k) :
    ofModelForm W (extendByZero 𝓘(ℝ, E) α) (contDiffOn_extendByZero_modelSpace W α) = α :=
  ContMDiffSection.ext fun p => extendByZero_val 𝓘(ℝ, E) α p

theorem extendByZero_ofModelForm (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A W) {x : E} (hx : x ∈ W) :
    extendByZero 𝓘(ℝ, E) (ofModelForm W A hA) x = A x :=
  extendByZero_of_mem 𝓘(ℝ, E) _ hx

/-! ### Star-shaped open sets: closed forms of positive degree are exact -/

theorem extDeriv_extendByZero_eq_zero (W : Opens E) (α : DifferentialForm 𝓘(ℝ, E) W k)
    (hα : exteriorDerivative α = 0) {x : E} (hx : x ∈ W) :
    extDeriv (extendByZero 𝓘(ℝ, E) α) x = 0 := by
  have h := exteriorDerivative_opens_modelSpace_apply W α ⟨x, hx⟩
  rw [hα] at h
  exact h.symm

theorem exists_exteriorDerivative_eq_of_starConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (α : DifferentialForm 𝓘(ℝ, E) U (k + 1))
    (hα : exteriorDerivative α = 0) :
    ∃ β : DifferentialForm 𝓘(ℝ, E) U k, exteriorDerivative β = α := by
  obtain ⟨η, hη, hdη⟩ := exists_extDeriv_eq_of_starConvex U.isOpen hc
    (extendByZero 𝓘(ℝ, E) α) (contDiffOn_extendByZero_modelSpace U α)
    fun x hx => extDeriv_extendByZero_eq_zero U α hα hx
  refine ⟨ofModelForm U η hη, ContMDiffSection.ext fun p => ?_⟩
  rw [exteriorDerivative_ofModelForm_apply, hdη p p.2, extendByZero_val]

end IndexTheory.DeRham
