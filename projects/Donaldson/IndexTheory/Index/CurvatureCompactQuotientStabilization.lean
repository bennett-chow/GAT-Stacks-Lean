import IndexTheory.Index.CurvatureGlobalStabilization
import IndexTheory.Index.CompactCircleQuotientProper
import IndexTheory.Index.CurvatureProjectionFredholm
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureCompactQuotientStabilization
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)] [CompleteSpace Z]

/-- A compact subset of the SAME actual regular Circle quotient has one
finite original real curvature stabilizer over every representative and time.
Compactness of the full original preimage is PROVED from the actual compact
continuous action. No global section or compact-lift premise is introduced. -/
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
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∀ x : {x : P × E | u+x.2≠0 ∧ G x=0},
      Quotient.mk (MulAction.orbitRel Circle _) x ∈ K → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∃ R : Z →L[ℝ] (fderiv ℝ G x.val).ker × W,
          (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f1 f2 x.val t)).comp R =
              ContinuousLinearMap.id ℝ Z) ∧
        FiniteDimensional ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f1 f2 x.val t)).ker ∧
        (Module.finrank ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f1 f2 x.val t)).ker : ℤ) =
          2*ind + Module.finrank ℝ W := by
  let := a
  intro T3 hr hl K hK
  let S := {x : P × E | u+x.2≠0 ∧ G x=0}
  let q := Quotient.mk (MulAction.orbitRel Circle S)
  let K₀ : Set (P × E) := Subtype.val '' (q ⁻¹' K)
  have hk : IsCompact K₀ := (CompactCircleQuotientProper.compact_original S a hcont).2 K hK |>.2
  have hreg : ∀ x ∈ K₀, u+x.2≠0 ∧ G x=0 := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  obtain ⟨W,hW,hw⟩ := CurvatureGlobalStabilization.of_projection
    G D u f1 f2 L hfirst ind hi hsecond hcompact hG hc1 hc2 hsplit
    T3 hr hl K₀ hk hreg
  refine ⟨W,hW,?_⟩
  intro x hx t ht
  exact hw x.val ⟨x,hx,rfl⟩ t ht
end IndexTheory.Index.CurvatureCompactQuotientStabilization
#lint- only unusedArguments simpNF synTaut
