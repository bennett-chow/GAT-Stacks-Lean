import IndexTheory.Index.JoinedMovingKernelComparison
import IndexTheory.Index.CurvatureCompactQuotientStabilization
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureJoinedBundle
open Set Topology Bundle
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Exact genuine global joined bundle and all original nested fiber CLEs.
The later local comparison is a whole inherited-topology homeomorphism. -/
def BundleData (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (K : Set (P × E)) (rank : ℤ) : Prop :=
    ∃ n : ℕ, ∃ V : VectorBundleCore ℝ (K × Set.Icc (0 : ℝ) 1) (Fin n → ℝ) (K × Set.Icc (0 : ℝ) 1),
      ∃ H : V.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
        (fun xt : K × Set.Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)),
      ∃ φ : ∀ xt : K × Set.Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
        (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker,
        (∀ xt v, (H ⟨xt,v⟩).val.2 = ((φ xt v).val.1.val,(φ xt v).val.2)) ∧
        (∀ z, (H z).val.1 = z.1) ∧
        (∀ xt : K × Set.Icc (0 : ℝ) 1, (n : ℤ) =
          (Module.finrank ℝ (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker : ℤ) ∧ (n : ℤ) = rank)

end IndexTheory.Index.CurvatureJoinedBundle
namespace IndexTheory.Index.CurvatureJoinedBundle
open Set Topology Bundle
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)] [CompleteSpace Z]

/-- Over the proved compact full original preimage of a compact actual
regular Circle quotient region, construct a global joined-equation bundle,
exact original nested fibers and whole local moving-frame comparisons. -/
theorem of_projection
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (f1 f2 : P × E → Z) (L : P →L[ℝ] Z)
    (hfirst : ∀ x : P × E, u+x.2≠0 → G x=0 →
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).toLinearMap.index =
        2*(D x.1).toLinearMap.index ∧
      (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x) →
        Function.Surjective (D x.1)))
    (ind : ℤ) (hi : ∀ p, (D p).toLinearMap.index = ind)
    (hsecond : ∀ x, HasFDerivAt f2 (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x))
    (hG : ContDiff ℝ ∞ G) (hc1 : ContDiff ℝ ∞ f1) (hc2 : ContDiff ℝ ∞ f2)
    (hsplit : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (hcont : @ContinuousSMul Circle {x : P × E | u+x.2≠0 ∧ G x=0}
      a.toSMul inferInstance inferInstance) :
    letI := a

    ∀ (T3 : Z →L[ℝ] P),
    L.comp T3 = ContinuousLinearMap.id ℝ Z →
    T3.comp L = ContinuousLinearMap.id ℝ P →
    ∀ (K : Set (UniversalCircleQuotient4.orbitQuotient a)), IsCompact K →
    let S := {x : P × E | u+x.2≠0 ∧ G x=0}
    let K₀ : Set (P × E) := Subtype.val '' ((Quotient.mk (MulAction.orbitRel Circle S)) ⁻¹' K)
    IsCompact K₀ ∧
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      BundleData G f1 f2 W K₀ (2*ind + Module.finrank ℝ W) ∧
      ∀ x₀ ∈ K₀, ∃ R₀ : F →L[ℝ] P × E,
        ∃ hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F,
          JoinedMovingKernelComparison.Package G f1 f2 x₀ R₀ hR₀ W := by
  let := a
  intro T3 hr hl K hK
  let S := {x : P × E | u+x.2≠0 ∧ G x=0}
  let K₀ : Set (P × E) := Subtype.val '' ((Quotient.mk (MulAction.orbitRel Circle S)) ⁻¹' K)
  have hk : IsCompact K₀ := (CompactCircleQuotientProper.compact_original S a hcont).2 K hK |>.2
  obtain ⟨W,hW,hw⟩ := CurvatureCompactQuotientStabilization.of_projection
    G D u f1 f2 L hfirst ind hi hsecond hcompact hG hc1 hc2 hsplit a hcont T3 hr hl K hK
  let : FiniteDimensional ℝ W := hW
  have hs : ∀ x ∈ K₀, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F := by
    rintro x ⟨y,_,rfl⟩
    exact hsplit y.val y.property.1 y.property.2
  have hd : ∀ x ∈ K₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
        (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f1 f2 x t)).comp R = ContinuousLinearMap.id ℝ Z) ∧
      FiniteDimensional ℝ (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f1 f2 x t)).ker ∧
      (Module.finrank ℝ (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f1 f2 x t)).ker : ℤ) = 2*ind+Module.finrank ℝ W := by
    rintro x ⟨y,hy,rfl⟩ t ht
    exact hw y hy t ht
  refine ⟨hk,W,hW,JoinedCurvatureKernelFamily.of_common_data
    G f1 f2 hG hc1 hc2 K₀ W hs (2*ind+Module.finrank ℝ W) hd,?_⟩
  intro x hx
  obtain ⟨R,hR⟩ := hs x hx
  exact ⟨R,hR,JoinedMovingKernelComparison.package G f1 f2 x R hR hG W⟩
end IndexTheory.Index.CurvatureJoinedBundle
#lint- only unusedArguments simpNF synTaut
