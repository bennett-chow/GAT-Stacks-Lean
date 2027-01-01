import DifferentialGeometry.Tensor.Exterior.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Actual open-inclusion derivatives detect forms and give germ locality for exterior differentiation. These are geometric facts about the pinned differential-form implementation, with no cohomology or index assumptions. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.OpenSubsetExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual derivative of an open-subset inclusion is bijective at each point. -/
theorem subtype_val_mfderiv_bijective (U : TopologicalSpace.Opens M) (x : U) :
    Function.Bijective (mfderiv I I (Subtype.val : U → M) x) := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have htarget : e.target = (U : Set M) := U.openPartialHomeomorphSubtypeCoe_target ⟨x⟩
  have he : e.MDifferentiable I I := by
    constructor
    · intro y _
      exact ((contMDiff_subtype_val (I := I) (n := ∞) (U := U) y).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · intro y hy
      have hyU : y ∈ U := by rwa [htarget] at hy
      have hi : ContMDiffAt I I ∞ e.symm y := by
        apply (ContMDiffAt.subtypeVal_comp_iff U e.symm y).mp
        apply contMDiffAt_id.congr_of_eventuallyEq
        filter_upwards [U.isOpen.mem_nhds hyU] with z hz
        exact e.right_inv (by rwa [htarget])
      exact (hi.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  exact he.mfderiv_bijective (by trivial)

variable [IsManifold I ∞ M] {k : ℕ}

/-- Pullback to an open subset detects the value of a form at every included point. -/
theorem form_eq_of_pullback_eq (U : TopologicalSpace.Opens M) (x : U)
    (α β : DifferentialForm I M k)
    (h : DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α x =
      DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val β x) :
    α x.val = β x.val := by
  classical
  have hs := (subtype_val_mfderiv_bijective (I := I) U x).2
  apply ContinuousAlternatingMap.ext
  intro v
  let w : Fin k → TangentSpace I x := fun j => Classical.choose (hs (v j))
  have hw : (mfderiv I I (Subtype.val : U → M) x) ∘ w = v := by
    funext j
    exact Classical.choose_spec (hs (v j))
  have hv := congrArg (fun L => L w) h
  change α x.val ((mfderiv I I (Subtype.val : U → M) x) ∘ w) =
    β x.val ((mfderiv I I (Subtype.val : U → M) x) ∘ w) at hv
  rw [hw] at hv
  exact hv

variable [BoundarylessManifold I M]
/-- Exterior differentiation depends only on the germ of the actual smooth form. -/
theorem exteriorDerivative_congr (α β : DifferentialForm I M k) (x : M)
    (h : ∀ᶠ y in 𝓝 x, α y = β y) :
    DifferentialForm.exteriorDerivative α x = DifferentialForm.exteriorDerivative β x := by
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp h
  let U : TopologicalSpace.Opens M := ⟨s,ho⟩
  let xU : U := ⟨x,hx⟩
  have hp : DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α =
      DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val β := by
    ext y v
    change α y.val ((mfderiv I I (Subtype.val : U → M) y) ∘ v) =
      β y.val ((mfderiv I I (Subtype.val : U → M) y) ∘ v)
    rw [hs y.property]
  apply form_eq_of_pullback_eq U xU
  have hd := congrArg DifferentialForm.exteriorDerivative hp
  rw [← DifferentialForm.exteriorDerivative_pullback, ← DifferentialForm.exteriorDerivative_pullback] at hd
  exact congrArg (fun η => η xU) hd

end IndexTheory.SpinCIndex.OpenSubsetExterior
