import IndexTheory.Index.ReducibleEquationRecenter
import IndexTheory.Index.SameGraphRetainedContract
import IndexTheory.Index.ReducibleSameGraphRadius
import IndexTheory.Index.ReducibleCompactExcision
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleSameGraphRetained
open Set Filter Topology Metric
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantRadialLink EquivariantRadiusPhaseChart
open ZeroSetCircleExcision LocalGraphExcision
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- ONE actual graph simultaneously supplies entire projective frontier, local
radius-phase charts, compact free retained region and derived positive spinor
norm lower bound. All witnesses are shared literally. -/
theorem exists_same_graph_retained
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
      SameGraphRetainedContract.Data (W := (D p).ker) f Set.univ R hR
        (fixedFirst P E) (fixedSecond F Z) heq := by
  let := hfinite
  dsimp only
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  obtain ⟨hR,hdata⟩ := ReducibleSameGraphRadius.exists_same_graph_radius
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have heq := ha.2.2.2
  have hU : Continuous (fun z : Circle × (P × E) => fixedFirst P E z.1 z.2) :=
    continuous_snd.fst.prodMk ((continuous_subtype_val.comp continuous_fst).smul continuous_snd.snd)
  have hc := ReducibleCompactExcision.compact_recentered_zeroSet G f1 p u η hcompact
  refine ⟨hR,heq,?_⟩
  obtain ⟨ε,hε,δ,hδ,φ,hs,h0,hval,hrec,hlocal,hcharts⟩ := hdata
  refine ⟨ε,hε,δ,hδ,φ,hs,h0,hval,hrec,hlocal,hcharts,?_⟩
  let π := kernelProjection (fderiv ℝ f 0) R hR
  let := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
  intro r hr0 hrε
  have hloc := hlocal r hr0 hrε
  have hquot := quotient_frontier_projective f (ha.1.differentiable (by simp) 0)
    R hR (fixedFirst P E) (fixedSecond F Z) heq
    (rightInverse_circle (D p) hD T3) hU hc δ r hloc.2.1 hloc.2.2.2
  have hn : ∀ x ∈ exterior f π δ r, x.val.2≠0 :=
    fun x hx => ExcisionPhysicalNonzero.exterior_spinor_ne_zero
      G f1 L T3 hl B c u hf1 p η hη π δ r hδ hr0 x hx
  refine ⟨hloc.2.2.1 hc,hquot.1,hquot.2,hn,?_,?_⟩
  · intro z x hx hz
    apply ExcisionPhysicalNonzero.fixedFirst_free x.val (hn x hx) z
    exact congrArg Subtype.val hz
  · exact ExcisionPhysicalNonzero.compact_nonzero_uniform_lower_bound
      (exterior f π δ r) (hloc.2.2.1 hc)
      (fun x => x.val.2) continuous_subtype_val.snd.continuousOn hn
end IndexTheory.Index.ReducibleSameGraphRetained
#lint- only unusedArguments simpNF synTaut
