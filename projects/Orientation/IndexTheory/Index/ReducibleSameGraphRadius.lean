import IndexTheory.Index.ReducibleEquationRecenter
import IndexTheory.Index.SameGraphRadiusContract
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleSameGraphRadius
open Set Filter Topology Metric
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantRadialLink EquivariantRadiusPhaseChart
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual recentered SW equation and finite SAME Dirac kernel construct
ONE graph giving its entire projective frontier AND actual radius-phase
charts at that SAME graph. The nearby split is derived from the actual implicit
chart; no independent graph, radius or nearby-surjectivity premise is used. -/
theorem exists_same_graph_radius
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
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hfinite : FiniteDimensional ℂ (D p).ker) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
      SameGraphRadiusContract.Data (W := (D p).ker) f Set.univ R hR (fixedFirst P E) := by
  let := hfinite
  dsimp only
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hsm := ha.1
  have hzero := ha.2.1
  have hd := ha.2.2.1
  have heq := ha.2.2.2
  have hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z) := by
    change (fderiv ℝ (equation G f1 p u η) 0).comp R=_
    rw [hd]
    exact comp_rightInverse (D p) hD L T3 hr
  let eK : (D p).ker ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker :=
    (kernelEquiv (D p) L T3 hl).trans
      (LinearIsometryEquiv.ofEq (block (D p) L).ker (fderiv ℝ f 0).ker
        (congrArg (fun A : (P × E) →L[ℝ] F × Z => A.ker) hd.symm))
  refine ⟨hR,?_⟩
  apply SameGraphRadiusContract.exists_data (s := Set.univ) isOpen_univ hsm.contDiffOn
    (Set.mem_univ _) hzero R hR (fixedFirst P E) (fixedSecond F Z) (fun _ _ => rfl) heq
    (rightInverse_circle (D p) hD T3) eK
  intro z v
  rfl
end IndexTheory.Index.ReducibleSameGraphRadius
#lint- only unusedArguments simpNF synTaut
