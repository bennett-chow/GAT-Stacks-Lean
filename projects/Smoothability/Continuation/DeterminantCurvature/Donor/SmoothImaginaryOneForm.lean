import Continuation.DeterminantCurvature.Donor.ImaginaryOneForm
import Continuation.DeterminantCurvature.Donor.SmoothRealOneForm

/-! Exact donor determinant perturbation slice; see Difference/provenance.json. -/

namespace IndexTheory.Index.Spin4.VariationWeitzenbock4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

/-- Multiplication by the imaginary unit, as a fixed real continuous linear map. -/
def imaginaryInclusion : ℝ →L[ℝ] ℂ := (Complex.I : ℂ) • Complex.ofRealCLM

@[simp] theorem imaginaryInclusion_apply (t : ℝ) :
    imaginaryInclusion t = Complex.I * (t : ℂ) := rfl

section SmoothPerturbation
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiffAt_realOneForm_apply (b : SmoothRealOneForm (I := I) (M := M))
    {X : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => b y (X y)) x := by
  have h := b.contMDiff.contMDiffAt.clm_bundle_apply hX
  rw [contMDiffAt_section] at h
  exact h

theorem contMDiffAt_imaginaryOneForm_apply (b : SmoothRealOneForm (I := I) (M := M))
    {X : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => imaginaryOneForm b y (X y)) x :=
  (imaginaryInclusion.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x
    (contMDiffAt_realOneForm_apply b hX)

end SmoothPerturbation

end
end IndexTheory.Index.Spin4.VariationWeitzenbock4
