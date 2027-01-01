import IndexTheory.Index.OriginalFreeExcision
import IndexTheory.Index.RetainedSliceAtlas
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalFreeSliceAtlas
open Set Metric Topology
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Transport ONE actual free-excision witness to the original physical SW
fiber and its genuine orbit quotient. The SAME retained set is invariant, compact,
has a free shifted action, a positive physical-spinor norm lower bound, and an
entire projective topological frontier, and a finite positive-slice atlas on its literal quotient image. No independently chosen region is equated. -/
theorem exists_original_free_frontier_and_finite_atlas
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
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η}) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
    ∃ heq : ∀ z x, f (fixedFirst P E z x)=fixedSecond F Z z (f x),
    ∃ hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η},
    let := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
    let := originalSolutionAction G f1 u η hs
    let eS := solutionHomeomorph G f1 p u η
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      let upstairs := eS '' LocalGraphExcision.exterior f
        (kernelProjection (fderiv ℝ f 0) R hR) δ r
      let retained := Quotient.mk
        (MulAction.orbitRel Circle {x : P × E // G x=0 ∧ f1 x=η}) '' upstairs
      ((∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
        z • x ∈ upstairs ↔ x ∈ upstairs) ∧
      IsCompact upstairs ∧ IsCompact retained ∧
      Nonempty (frontier retained ≃ₜ Projectivization ℂ (D p).ker) ∧
      (∀ x ∈ upstairs, u+x.val.2≠0) ∧
      (∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
        x ∈ upstairs → z • x=x → z=1) ∧
      (∃ b : ℝ, 0<b ∧ ∀ x ∈ upstairs, b≤‖u+x.val.2‖)) ∧
      RetainedSliceAtlas.HasFiniteRetainedAtlas {x : P × E | G x=0 ∧ f1 x=η} u
        (originalSolutionAction G f1 u η hs) upstairs := by
  dsimp only
  obtain ⟨hR,heq,hs,ε,hε,δ,hδ,hdata⟩ :=
    OriginalFreeExcision.exists_original_free_compact_projective_frontier
      G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  refine ⟨hR,heq,hs,ε,hε,δ,hδ,?_⟩
  intro r hr0 hrε
  have hd := hdata r hr0 hrε
  refine ⟨hd,?_⟩
  exact RetainedSliceAtlas.exists_finite_retained_atlas _ u hs
    (originalSolutionAction G f1 u η hs) (fun _ _ => rfl) _ hd.1 hd.2.1 hd.2.2.2.2.1

end IndexTheory.Index.OriginalFreeSliceAtlas
#lint- only unusedArguments simpNF synTaut
