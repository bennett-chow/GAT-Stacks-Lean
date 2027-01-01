import IndexTheory.Index.ReducibleExcisionGraph
import IndexTheory.Index.ZeroSetCircleExcision
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleCompactExcision
open Set Metric Topology
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open scoped ContDiff

/-- The genuine recentering is a homeomorphism of the original product carrier. -/
def recenterHomeomorph {P E : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup E] (p : P) (u : E) :
    (P × E) ≃ₜ (P × E) where
  toFun := recenter p u
  invFun x := (x.1-p,x.2+u)
  left_inv x := by apply Prod.ext <;> dsimp [recenter] <;> abel
  right_inv x := by apply Prod.ext <;> dsimp [recenter] <;> abel
  continuous_toFun := (continuous_const.add continuous_fst).prodMk
    (continuous_snd.sub continuous_const)
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    (continuous_snd.add continuous_const)

/-- Actual compactness is transported through the genuine recentering, not
postulated for a substitute local equation. -/
theorem compact_recentered_zeroSet {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup Z]
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (hc : IsCompact {x | G x=0 ∧ f1 x=η}) :
    IsCompact {x | equation G f1 p u η x=0} := by
  let e := recenterHomeomorph p u
  have hset : {x | equation G f1 p u η x=0}=
      e.symm '' {x | G x=0 ∧ f1 x=η} := by
    ext x
    constructor
    · intro hx
      refine ⟨e x,?_,e.symm_apply_apply x⟩
      change (G (recenter p u x),f1 (recenter p u x)-η)=(0,0) at hx
      have h1 := congrArg Prod.fst hx
      have h2 := congrArg Prod.snd hx
      exact ⟨h1,sub_eq_zero.mp h2⟩
    · rintro ⟨y,hy,rfl⟩
      change (G (e (e.symm y)),f1 (e (e.symm y))-η)=(0,0)
      rw [e.apply_symm_apply,hy.1,hy.2,sub_self]
  rw [hset]
  exact hc.image e.symm.continuous

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual compact full SW fiber produces a compact retained subset in its
genuine recentered Circle quotient, whose ENTIRE topological frontier is the
projectivization of the SAME complex Dirac kernel. Smooth boundary and Chern
orientation calibration remain separate; no substitute quotient is supplied. -/
theorem exists_compact_projective_frontier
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
    letI := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      IsCompact (Quotient.mk (MulAction.orbitRel Circle {x : P × E // f x=0}) ''
        LocalGraphExcision.exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ r) ∧
      Nonempty (frontier
        (Quotient.mk (MulAction.orbitRel Circle {x : P × E // f x=0}) ''
          LocalGraphExcision.exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ r) ≃ₜ
            Projectivization ℂ (D p).ker) := by
  dsimp only
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  obtain ⟨hR,hdata⟩ := ReducibleExcisionGraph.exists_excision_graph
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hU : Continuous (fun z : Circle × (P × E) => fixedFirst P E z.1 z.2) :=
    continuous_snd.fst.prodMk ((continuous_subtype_val.comp continuous_fst).smul continuous_snd.snd)
  have hc := compact_recentered_zeroSet G f1 p u η hcompact
  refine ⟨hR,ha.2.2.2,?_⟩
  obtain ⟨ε,hε,δ,hδ,hlocal⟩ := hdata
  refine ⟨ε,hε,δ,hδ,?_⟩
  intro r hr0 hrε
  have h := hlocal r hr0 hrε
  exact quotient_frontier_projective f (ha.1.differentiable (by simp) 0)
    R hR (fixedFirst P E) (fixedSecond F Z) ha.2.2.2
    (rightInverse_circle (D p) hD T3) hU hc δ r h.2.1 h.2.2.2
end IndexTheory.Index.ReducibleCompactExcision
#lint- only unusedArguments simpNF synTaut
