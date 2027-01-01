import IndexTheory.Index.OriginalPhaseBoundaryModel
import IndexTheory.Index.PhaseIndexProductModel
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalPhaseInteriorModel
open ReducibleEquationRecenter RegularPhaseSlice MixedRadiusPhaseTransition
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- At every actual nonzero regular point, the genuine interior derivative is
split and its own kernel has the SAME product model used for the boundary.
The original equation, physical spinor, norm and reference index are retained. -/
theorem actual_interior_model (G : P × E → F) (f1 : P × E → Z)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hf1 : f1=fun y => B (u+y.2) (u+y.2)-(c+L y.1))
    (hg : ContDiff ℝ ∞ G) (k : ℤ) (H : OriginalPhaseBoundaryModel.SelfPhaseData G f1 u k)
    (p : P) (η : Z) (x : P × E) (hx : equation G f1 p u η x=0) (hn : x.2≠0)
    (hreg : Function.Surjective
      (LevelSetFredholmCriticalValues.restrictedDerivative G f1 (recenter p u x))) :
    let A := fderiv ℝ (interiorEquation (equation G f1 p u η) (innerSL ℂ x.2)) x
    ∃ R : ((F × Z) × ℝ) →L[ℝ] P × E,
      A.comp R=ContinuousLinearMap.id ℝ _ ∧
      FiniteDimensional ℝ A.ker ∧ (Module.finrank ℝ A.ker : ℤ)=2*k-1 ∧
      Nonempty (A.ker ≃L[ℝ] (EuclideanSpace ℝ (Fin (2*k-2).toNat) × ℝ)) ∧ 1≤k := by
  have hs : ContDiff ℝ ∞ f1 := by
    rw [hf1]
    exact ((QuadraticBilinearCalculus.contDiff_diagonal B).comp
      (contDiff_const.add contDiff_snd)).sub
      (contDiff_const.add (L.contDiff.comp contDiff_fst))
  have ht := RecenteredPhaseKernel.hasFDerivAt_recenter p u x
  have hd := ((hg.differentiable (by simp) _).hasFDerivAt.comp x ht).prodMk
    (((hs.differentiable (by simp) _).hasFDerivAt.comp x ht).sub_const η)
  have hf : DifferentiableAt ℝ (equation G f1 p u η) x := hd.differentiableAt
  dsimp only
  rw [PhaseIndexProductModel.interiorEquation_fderiv _ _ x hf]
  obtain ⟨R,hR,hfinite,hdim⟩ := OriginalPhaseBoundaryModel.recentered_data
    G f1 L B c u hf1 hg k H p η x hx hn hreg
  let := hfinite
  exact ⟨R,hR,hfinite,hdim,⟨PhaseIndexProductModel.coordinatesOfIndex k hdim⟩,
    (PhaseIndexProductModel.index_product_dimension k hdim).2⟩
end IndexTheory.Index.OriginalPhaseInteriorModel
#lint- only unusedArguments simpNF synTaut
