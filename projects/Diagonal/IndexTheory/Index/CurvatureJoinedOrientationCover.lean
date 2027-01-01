import IndexTheory.Index.CurvatureJoinedBundle
import IndexTheory.Index.KernelOrientationCover
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureJoinedOrientationCover
open Set Topology Bundle
open scoped ContDiff
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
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
            (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker : ℤ) ∧ (n : ℤ) = rank) ∧
        ∃ Ψ : ∀ xt : K × Set.Icc (0 : ℝ) 1,
          Orientation ℝ (Fin n → ℝ) (Fin n) ≃
            Orientation ℝ (CompactFredholmStabilization.augmented W
              (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker (Fin n),
          (∀ xt o, Ψ xt o = Orientation.map (Fin n) (φ xt).toLinearEquiv o) ∧
          IsCoveringMap (KernelOrientationCover.core V (n := n) (by simp)).proj

/-- The SAME global joined kernel bundle and SAME whole original carrier
homeomorphism induce an actual covering of determinant-form orientation
rays. No new bundle witness or orientation compatibility is assumed. -/
theorem of_bundle_data (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (K : Set (P × E)) (rank : ℤ) (h : CurvatureJoinedBundle.BundleData G f₁ f₂ W K rank) :
    BundleData G f₁ f₂ W K rank := by
  obtain ⟨n,V,H,φ,hφ,hbase,hrank⟩ := h
  exact ⟨n,V,H,φ,hφ,hbase,hrank,
    (fun xt => Orientation.map (Fin n) (φ xt).toLinearEquiv),
    (by intro xt o; rfl),KernelOrientationCover.isCoveringMap V (n := n) (by simp)⟩
end IndexTheory.Index.CurvatureJoinedOrientationCover
namespace IndexTheory.Index.CurvatureJoinedOrientationCover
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
  obtain ⟨hk,W,hW,hb,hlocal⟩ := CurvatureJoinedBundle.of_projection
    G D u f1 f2 L hfirst ind hi hsecond hcompact hG hc1 hc2 hsplit a hcont T3 hr hl K hK
  exact ⟨hk,W,hW,of_bundle_data G f1 f2 W _ _ hb,hlocal⟩
end IndexTheory.Index.CurvatureJoinedOrientationCover
#lint- only unusedArguments simpNF synTaut
