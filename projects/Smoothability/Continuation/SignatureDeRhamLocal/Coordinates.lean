import Continuation.SignatureDeRhamComplex.Pullback
import Continuation.SignatureDeRhamLocal.Tangent

/-! Original smooth forms in ambient coordinates on the open submanifold. -/
noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ}

/-- The coordinate expression, in the tangent trivialisation of `M` at `x₀`, of a family of
alternating maps on the tangent spaces of `M`. -/
def formCoord (x₀ : M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ) (x : M) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (F x).compContinuousLinearMap ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x)

/-- Smoothness of a raw section of the bundle of `k`-forms on `M`, in coordinates. -/
theorem contMDiffAt_section_iff_formCoord (F : M → E [⋀^Fin k]→L[ℝ] ℝ) (x₀ : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) x (F x)) x₀ ↔
      ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x₀ F) x₀ := by
  refine (Bundle.Trivialization.contMDiffAt_section_iff
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀)
    (mem_baseSet_trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x₀)).trans ?_
  apply Filter.EventuallyEq.contMDiffAt_iff
  exact Filter.Eventually.of_forall fun x =>
    continuousAlternatingMap_trivializationAt_apply (m := k) (IM := I) (M := M) (x₀ := x₀)
      (x := x) (L := F x)

/-- Smoothness of a raw section of the bundle of `k`-forms on an open subset `W`, in the
coordinates of `M`. -/
theorem contMDiffAt_opens_section_iff (W : Opens M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ) (p₀ : W) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun p : W => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial W ℝ)) p (F p)) p₀ ↔
      ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I (p₀ : M) F) p₀ := by
  refine (Bundle.Trivialization.contMDiffAt_section_iff
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial W ℝ)) p₀)
    (mem_baseSet_trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial W ℝ)) p₀)).trans (Iff.trans ?_ contMDiffAt_subtype_iff)
  apply Filter.EventuallyEq.contMDiffAt_iff
  filter_upwards [(chartAt H p₀).open_source.mem_nhds (mem_chart_source H p₀)] with p hp
  refine (continuousAlternatingMap_trivializationAt_apply (m := k) (IM := I) (M := W) (x₀ := p₀)
    (x := p) (L := F p)).trans ?_
  have hp' : (p : M) ∈ (chartAt H (p₀ : M)).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hp
    exact hp
  have hsymm : (trivializationAt E (TangentSpace I) p₀).symmL ℝ p =
      (trivializationAt E (TangentSpace I) (p₀ : M)).symmL ℝ (p : M) := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hp,
      TangentBundle.symmL_trivializationAt_eq_core hp', tangentCoordChange_opens p₀ p p hp']
  exact congrArg (fun T => (F p).compContinuousLinearMap T) hsymm

/-- Extension by zero of a form on an open subset, as a raw family of alternating maps. -/
def extendByZero {W : Opens M} (α : DifferentialForm I W k) (x : M) : E [⋀^Fin k]→L[ℝ] ℝ :=
  open Classical in if h : x ∈ W then α ⟨x, h⟩ else 0

theorem extendByZero_of_mem {W : Opens M} (α : DifferentialForm I W k) {x : M} (h : x ∈ W) :
    extendByZero I α x = α ⟨x, h⟩ :=
  dite_eq_left h

theorem extendByZero_val {W : Opens M} (α : DifferentialForm I W k) (p : W) :
    extendByZero I α p = α p :=
  extendByZero_of_mem I α p.2

theorem contMDiffAt_formCoord_extendByZero {W : Opens M} (α : DifferentialForm I W k) {x : M}
    (hx : x ∈ W) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x (extendByZero I α)) x := by
  refine (contMDiffAt_opens_section_iff I W (extendByZero I α) ⟨x, hx⟩).mp ?_
  have hfun : (fun p : W => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial W ℝ)) p (extendByZero I α p)) =
      fun p => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) p (α p) := by
    funext p
    rw [extendByZero_val]
  rw [hfun]
  exact α.contMDiff_toFun ⟨x, hx⟩

/-- A form on `M` from a raw family that is smooth in coordinates. -/
def formOfCoord (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) :
    DifferentialForm I M k :=
  ⟨F, fun x => (contMDiffAt_section_iff_formCoord I F x).mpr (hF x)⟩

theorem formOfCoord_apply (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) (x : M) :
    formOfCoord I F hF x = F x := rfl

/-- A form on an open subset `W` from a raw family on `M` that is smooth in coordinates at the
points of `W`. -/
def formOnOpensOfCoord (W : Opens M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) :
    DifferentialForm I W k :=
  ⟨fun p => F p, fun p => (contMDiffAt_opens_section_iff I W F p).mpr (hF p p.2)⟩

theorem formOnOpensOfCoord_apply (W : Opens M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) (p : W) :
    formOnOpensOfCoord I W F hF p = F p := rfl

end IndexTheory.DeRham
