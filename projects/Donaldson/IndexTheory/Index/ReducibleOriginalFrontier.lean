import IndexTheory.Index.RecenterSolutionQuotient
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleOriginalFrontier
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

/-- Compact excision and its ENTIRE projective topological frontier in the
original physical SW solution quotient, transported by the genuine equivariant
translation. Original carrier, Circle action, and quotient topology are retained. -/
theorem exists_original_compact_projective_frontier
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
    letI := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
    letI := originalSolutionAction G f1 u η hs
    let eQ := quotientHomeomorph G f1 p u η heq hs
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      let retained := eQ '' (Quotient.mk (MulAction.orbitRel Circle {x : P × E // f x=0}) ''
        LocalGraphExcision.exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ r)
      IsCompact retained ∧ Nonempty (frontier retained ≃ₜ Projectivization ℂ (D p).ker) := by
  dsimp only
  obtain ⟨hR,heq,ε,hε,δ,hδ,hdata⟩ := ReducibleCompactExcision.exists_compact_projective_frontier
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  have hGeq (z : Circle) (x : P × E) :
      G (UniversalCircle4.shiftCircle u z x)=(z : ℂ) • G x := by
    rw [hG]
    change D x.1 (u+((z : ℂ) • (u+x.2)-u))=(z : ℂ) • D x.1 (u+x.2)
    have hphys : u+((z : ℂ) • (u+x.2)-u)=(z : ℂ) • (u+x.2) := by abel
    rw [hphys,map_smul]
  have hfeq (z : Circle) (x : P × E) :
      f1 (UniversalCircle4.shiftCircle u z x)=f1 x := by
    rw [hf1]
    change B (u+((z : ℂ) • (u+x.2)-u)) (u+((z : ℂ) • (u+x.2)-u))-(c+L x.1)=_
    have hphys : u+((z : ℂ) • (u+x.2)-u)=(z : ℂ) • (u+x.2) := by abel
    rw [hphys,hinv]
  let hs := CompactCircleSolutionQuotient.solution_set_invariant
    G f1 (UniversalCircle4.shiftCircle u) hGeq hfeq η
  refine ⟨hR,heq,hs,ε,hε,δ,hδ,?_⟩
  intro r hr0 hrε
  exact transport_compact_frontier (quotientHomeomorph G f1 p u η heq hs) _
    (hdata r hr0 hrε).1 (hdata r hr0 hrε).2
end IndexTheory.Index.ReducibleOriginalFrontier
#lint- only unusedArguments simpNF synTaut
