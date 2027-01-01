import IndexTheory.Index.ReducibleEquationRecenter
import IndexTheory.Index.EquivariantRadialLink
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleProjectiveLink
open Set Filter Topology Metric
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantRadialLink
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A genuine recentered SW equation and genuine onto Dirac yield the actual
projective radial link by equivariant IFT. Its kernel coordinate is the SAME
complex Dirac kernel and the ambient product retains its original maximum norm.
The radial link is local; no global excision boundary or compact moduli space
is assumed or concluded. -/
theorem exists_projective_link
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p)) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      Nonempty (Quotient (ambientOrbitSetoid (fixedFirst P E)
        (radialLink f (kernelProjection (fderiv ℝ f 0) R hR) δ r)) ≃ₜ
          Projectivization ℂ (D p).ker) := by
  dsimp only
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  obtain ⟨hsm,hzero,hd,heq⟩ := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z) := by
    change (fderiv ℝ (equation G f1 p u η) 0).comp R=_
    rw [hd]
    exact comp_rightInverse (D p) hD L T3 hr
  let eK : (D p).ker ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker :=
    (kernelEquiv (D p) L T3 hl).trans
      (LinearIsometryEquiv.ofEq (block (D p) L).ker (fderiv ℝ f 0).ker
        (congrArg (fun A : (P × E) →L[ℝ] F × Z => A.ker) hd.symm))
  refine ⟨hR,?_⟩
  apply exists_projective_radialLink (s := Set.univ) isOpen_univ hsm.contDiffOn
    (Set.mem_univ _) hzero R hR (fixedFirst P E) (fixedSecond F Z) heq
    (rightInverse_circle (D p) hD T3) eK
  intro z v
  rfl
end IndexTheory.Index.ReducibleProjectiveLink
#lint- only unusedArguments simpNF synTaut
