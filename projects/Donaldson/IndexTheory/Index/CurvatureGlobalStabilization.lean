import IndexTheory.Index.CompactVaryingKernelStabilization
import IndexTheory.Index.CurvatureProjectionFredholm
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureGlobalStabilization
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)] [CompleteSpace Z]

/-- A compact set of actual regular SW points has one finite original
real target stabilizer across ALL points and the full homotopy interval.
The literal tangent kernels vary with the actual point. Actual Fredholm,
compact correction, split and index inputs are supplied by the geometry;
compactness and the genuine two-sided T3 laws remain explicit. -/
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
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F) :
    ∀ (T3 : Z →L[ℝ] P),
    L.comp T3 = ContinuousLinearMap.id ℝ Z →
    T3.comp L = ContinuousLinearMap.id ℝ P →
    ∀ (K : Set (P × E)), IsCompact K →
    (∀ x ∈ K, u+x.2≠0 ∧ G x=0) →
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∀ x ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
          (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f1 f2 x t)).comp R =
              ContinuousLinearMap.id ℝ Z) ∧
        FiniteDimensional ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f1 f2 x t)).ker ∧
        (Module.finrank ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f1 f2 x t)).ker : ℤ) =
          2*ind + Module.finrank ℝ W := by
  intro T3 hr hl K hK hreg
  have hb (x : P × E) (hx : x ∈ K) :
      (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).toLinearMap.index = 2*ind := by
    have h := hfirst x (hreg x hx).1 (hreg x hx).2
    have hh := CurvatureProjectionFredholm.two_curvature_derivatives
      G f1 f2 L T3 hr hl x h.1 (hsecond x) (hcompact x)
    refine ⟨hh.2.1,?_⟩
    rw [hh.2.2.2.1,h.2.1,hi]
  obtain ⟨W,hW,hw⟩ := CompactVaryingKernelStabilization.exists_common_curvature_data
    G f1 f2 hG hc1 hc2 K hK (fun x hx => (hb x hx).1)
    (fun x _ => hcompact x)
    (fun x hx => hsplit x (hreg x hx).1 (hreg x hx).2)
  refine ⟨W,hW,?_⟩
  intro x hx t ht
  obtain ⟨hR,hfin,hd⟩ := hw x hx t ht
  rw [(hb x hx).2] at hd
  exact ⟨hR,hfin,hd⟩
end IndexTheory.Index.CurvatureGlobalStabilization
#lint- only unusedArguments simpNF synTaut
