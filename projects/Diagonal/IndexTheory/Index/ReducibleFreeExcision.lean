import IndexTheory.Index.ReducibleCompactExcision
import IndexTheory.Index.ExcisionPhysicalNonzero
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleFreeExcision
open Set Metric Topology
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet ZeroSetCircleExcision LocalGraphExcision
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem exists_free_compact_projective_frontier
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
    let := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      let π := kernelProjection (fderiv ℝ f 0) R hR
      IsCompact (Quotient.mk (MulAction.orbitRel Circle {x : P × E // f x=0}) ''
        exterior f π δ r) ∧
      Nonempty (frontier
        (Quotient.mk (MulAction.orbitRel Circle {x : P × E // f x=0}) ''
          exterior f π δ r) ≃ₜ Projectivization ℂ (D p).ker) ∧
      (∀ x ∈ exterior f π δ r, x.val.2≠0) ∧
      (∀ (z : Circle) (x : {x : P × E // f x=0}),
        x ∈ exterior f π δ r → z • x=x → z=1) ∧
      (∃ b : ℝ, 0<b ∧ ∀ x ∈ exterior f π δ r, b≤‖x.val.2‖) := by
  dsimp only
  obtain ⟨hR,heq,ε,hε,δ,hδ,hdata⟩ :=
    ReducibleCompactExcision.exists_compact_projective_frontier
      G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  refine ⟨hR,heq,ε,hε,δ,hδ,?_⟩
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  let π := kernelProjection (fderiv ℝ f 0) R hR
  let := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
  intro r hr0 hrε
  have hn : ∀ x ∈ exterior f π δ r, x.val.2≠0 :=
    fun x hx => ExcisionPhysicalNonzero.exterior_spinor_ne_zero
      G f1 L T3 hl B c u hf1 p η hη π δ r hδ hr0 x hx
  refine ⟨(hdata r hr0 hrε).1,(hdata r hr0 hrε).2,hn,?_,?_⟩
  · intro z x hx hz
    apply ExcisionPhysicalNonzero.fixedFirst_free x.val (hn x hx) z
    exact congrArg Subtype.val hz
  · have hc := ReducibleCompactExcision.compact_recentered_zeroSet G f1 p u η hcompact
    exact ExcisionPhysicalNonzero.compact_nonzero_uniform_lower_bound
      (exterior f π δ r) (isCompact_exterior f π π.continuous δ r hc)
      (fun x => x.val.2) continuous_subtype_val.snd.continuousOn hn
end IndexTheory.Index.ReducibleFreeExcision
#lint- only unusedArguments simpNF synTaut
