import IndexTheory.Index.OriginalFreeExcision
import Mathlib.Tactic.Linter

/-!
# The actual retained Seiberg–Witten configuration set is a compact framed circle space

This module works in the original Coulomb-slice SW model: the original maps `G` and `f1`,
the original Dirac family `D`, the constant phase action `shiftCircle u` on the physical
spinor `u + ψ`, a regular parameter `p` with onto Dirac operator and finite-dimensional
kernel, and compactness of the solution fibre.

Codex's free-excision theorem gives a retained, circle-invariant compact set of solutions
whose physical spinor never vanishes. With the original action restricted to that set:
- the action is continuous;
- the set is compact and Hausdorff;
- the physical spinor `y ↦ u + ψ(y)` is a continuous, nowhere-vanishing, weight-one
  equivariant map.

These are exactly the framed-space hypotheses of
`SpinorFramedConeEndConsumer.no_spinor_framed_cone_end`, so the actual retained set carries
the constructed principal circle structure and its Euler class.

The interior manifold structure, orientation, collar and equivariant link lift are not
constructed here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualRetainedFramedSpace
open Set Metric Topology
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open scoped ContDiff

theorem continuous_shiftCircle {P E : Type} [NormedAddCommGroup P] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (u : E) :
    Continuous (fun q : Circle × (P × E) => UniversalCircle4.shiftCircle u q.1 q.2) := by
  unfold UniversalCircle4.shiftCircle
  exact continuous_snd.fst.prodMk
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_const.add continuous_snd.snd) |>.sub continuous_const)

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual retained configuration set is a compact Hausdorff framed circle space whose
physical spinor is a nowhere-vanishing weight-one map. -/
theorem actual_retained_framed_space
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
    ∃ hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η},
    let := originalSolutionAction G f1 u η hs
    let eS := solutionHomeomorph G f1 p u η
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      let upstairs := eS '' LocalGraphExcision.exterior f
        (kernelProjection (fderiv ℝ f 0) R hR) δ r
      ∃ hup : ∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}), z • x ∈ upstairs ↔ x ∈ upstairs,
      let := CompactCircleSolutionQuotient.invariantSetAction upstairs (fun z x => z • x)
        (fun x => one_smul Circle x) (fun z t x => mul_smul z t x) hup
      ContinuousSMul Circle upstairs ∧ CompactSpace upstairs ∧ T2Space upstairs ∧
        ∃ s : C(upstairs, E), (∀ (z : Circle) (y : upstairs), s (z • y) = (z : ℂ) • s y) ∧
          ∀ y, s y ≠ 0 := by
  intro f R
  obtain ⟨hR, -, hs, ε, hε, δ, hδ, hdata⟩ :=
    OriginalFreeExcision.exists_original_free_compact_projective_frontier
      G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  refine ⟨hR, hs, ?_⟩
  intro _ eS
  refine ⟨ε, hε, δ, hδ, fun r hr0 hrε => ?_⟩
  intro upstairs
  have hd := hdata r hr0 hrε
  dsimp only at hd
  obtain ⟨hup, hcU, -, -, hne, -, -⟩ := hd
  refine ⟨hup, ?_⟩
  intro _
  refine ⟨⟨Continuous.subtype_mk (Continuous.subtype_mk ((continuous_shiftCircle u).comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))) _) _⟩,
    isCompact_iff_compactSpace.mp hcU, inferInstance, ?_⟩
  refine ⟨⟨fun y => u + y.1.1.2,
    continuous_const.add (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))⟩,
    fun z y => ?_, fun y => hne y.1 y.2⟩
  change u + ((z : ℂ) • (u + y.1.1.2) - u) = (z : ℂ) • (u + y.1.1.2)
  abel

end IndexTheory.Index.ActualRetainedFramedSpace
#lint- only unusedArguments simpNF checkType synTaut
