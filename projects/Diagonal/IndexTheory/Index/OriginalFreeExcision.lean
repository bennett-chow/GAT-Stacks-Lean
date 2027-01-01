import IndexTheory.Index.RecenterSolutionQuotient
import IndexTheory.Index.ReducibleFreeExcision
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalFreeExcision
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
entire projective topological frontier. No independently chosen region is equated. -/
theorem exists_original_free_compact_projective_frontier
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
      (∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
        z • x ∈ upstairs ↔ x ∈ upstairs) ∧
      IsCompact upstairs ∧ IsCompact retained ∧
      Nonempty (frontier retained ≃ₜ Projectivization ℂ (D p).ker) ∧
      (∀ x ∈ upstairs, u+x.val.2≠0) ∧
      (∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
        x ∈ upstairs → z • x=x → z=1) ∧
      (∃ b : ℝ, 0<b ∧ ∀ x ∈ upstairs, b≤‖u+x.val.2‖) := by
  dsimp only
  obtain ⟨hR,heq,ε,hε,δ,hδ,hdata⟩ := ReducibleFreeExcision.exists_free_compact_projective_frontier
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
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  let π := kernelProjection (fderiv ℝ f 0) R hR
  let := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
  let := originalSolutionAction G f1 u η hs
  let eS := solutionHomeomorph G f1 p u η
  let eQ := quotientHomeomorph G f1 p u η heq hs
  let A := LocalGraphExcision.exterior f π δ r
  obtain ⟨hc,hfront,hn,hfree,b,hb,hbound⟩ := hdata r hr0 hrε
  have hq : Quotient.mk
      (MulAction.orbitRel Circle {x : P × E // G x=0 ∧ f1 x=η}) '' (eS '' A)=
      eQ '' (Quotient.mk (MulAction.orbitRel Circle {x : P × E // f x=0}) '' A) := by
    rw [Set.image_image,Set.image_image]
    rfl
  have htrans := transport_compact_frontier eQ _ hc hfront
  rw [← hq] at htrans
  have hzero := ReducibleCompactExcision.compact_recentered_zeroSet G f1 p u η hcompact
  have hcA := LocalGraphExcision.isCompact_exterior f π π.continuous δ r hzero
  have hEq (z : Circle) (y : {x : P × E // f x=0}) : eS (z • y)=z • eS y := by
    apply Subtype.ext
    exact recenter_circle p u z y.val
  have hmem (y : {x : P × E // f x=0}) : eS y ∈ eS '' A ↔ y ∈ A := by
    constructor
    · rintro ⟨w,hw,he⟩
      simpa only [eS.injective he] using hw
    · intro hy
      exact ⟨y,hy,rfl⟩
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hball := zeroBall_invariant f (ha.1.differentiable (by simp) 0)
    R hR (fixedFirst P E) (fixedSecond F Z) heq
    (rightInverse_circle (D p) hD T3) δ r
  have hinvariant : ∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
      z • x ∈ eS '' A ↔ x ∈ eS '' A := by
    intro z x
    obtain ⟨y,rfl⟩ := eS.surjective x
    rw [← hEq,hmem,hmem]
    exact not_congr (hball z y)
  refine ⟨hinvariant,hcA.image eS.continuous,htrans.1,htrans.2,?_,?_,b,hb,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    change u+(y.val.2-u)≠0
    have hp : u+(y.val.2-u)=y.val.2 := by abel
    rw [hp]
    exact hn y hy
  · intro z x hx hz
    obtain ⟨y,hy,rfl⟩ := hx
    apply hfree z y hy
    apply eS.injective
    apply Subtype.ext
    change recenter p u (fixedFirst P E z y.val)=recenter p u y.val
    rw [recenter_circle]
    exact congrArg Subtype.val hz
  · rintro x ⟨y,hy,rfl⟩
    change b≤‖u+(y.val.2-u)‖
    have hp : u+(y.val.2-u)=y.val.2 := by abel
    rw [hp]
    exact hbound y hy
end IndexTheory.Index.OriginalFreeExcision
#lint- only unusedArguments simpNF synTaut
