import IndexTheory.Index.ReducibleOriginalFrontier
import IndexTheory.Index.CompactProjectiveZeroFrontier
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalRankOneFrontier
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
translation. At SAME kernel rank one, use the existing genuine CP0. No orientation is asserted. -/
theorem exists_original_compact_zero_frontier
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
    (hdim : (Module.finrank ℂ (D p).ker : ℤ)=1)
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
      IsCompact retained ∧ Nonempty (frontier retained ≃ₜ Donaldson.ComplexProjectiveZero) := by
  dsimp only
  let := hfinite
  obtain ⟨hR,heq,hs,ε,hε,δ,hδ,hdata⟩ :=
    ReducibleOriginalFrontier.exists_original_compact_projective_frontier
      G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  refine ⟨hR,heq,hs,ε,hε,δ,hδ,?_⟩
  intro r hr0 hrε
  exact CompactProjectiveZeroFrontier.entire_frontier_rank_one _
    (hdata r hr0 hrε).1 (hdata r hr0 hrε).2 hdim
end IndexTheory.Index.OriginalRankOneFrontier
#lint- only unusedArguments simpNF synTaut
