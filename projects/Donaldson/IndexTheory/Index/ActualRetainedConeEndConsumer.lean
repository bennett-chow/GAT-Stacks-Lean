import IndexTheory.Index.ActualRetainedFramedSpace
import IndexTheory.Index.SpinorFramedConeEndConsumer
import Mathlib.Tactic.Linter

/-!
# The whole-boundary contradiction on the actual retained Seiberg–Witten set

This works in the original Coulomb-slice SW model, at a regular parameter with onto Dirac
operator, finite-dimensional kernel `K = ker D_p` with `dim_ℂ K = m + 1`, and compact
solution fibre. Take any retained radius `r` from Codex's free excision. Consider the
orbit base of the actual retained configuration set, with the original phase action. No
open subset `U` of that base can carry all of the following:
- the structure of a smoothly oriented `(2m+1)`-manifold;
- a proper cone end on the actual link `CircleQuotient K`, with compact complement of the
  end region;
- a quarter slice that lifts equivariantly to the unit sphere of `K`.

This combines `ActualRetainedFramedSpace` (the actual retained set is a compact Hausdorff
framed circle space with physical spinor) with
`SpinorFramedConeEndConsumer.no_spinor_framed_cone_end`.

What remains to derive `index ≤ 0` from this is to construct, on the actual retained set:
- the interior manifold structure and its orientation;
- the cone collar from the radial charts;
- the equivariant slice lift.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualRetainedConeEndConsumer
open Set Metric Topology Bundle OrbitPrincipalFiber
open scoped Manifold ContDiff
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.ConeEndBoundary IndexTheory.Index.SmoothHomologicalOrientation
open IndexTheory.Index.SpinorFramedConeEndConsumer IndexTheory.Index.ActualRetainedFramedSpace

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The quarter radius of the end, as a point of `(0,1)`. -/
def quarter : Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The orbit base of the circle space `X` has no open subset that is a smoothly oriented
`(2m+1)`-manifold with a proper cone end on the link `CircleQuotient K`, compact complement
of the end region, and an equivariant sphere lift of the quarter slice into `X`. -/
def NoOrientedHopfConeEnd (X : Type) [TopologicalSpace X] [MulAction Circle X]
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] (m : ℕ) : Prop :=
  ∀ (U : Set (QuotientBase (X := X))) (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] [ChartedSpace M U] [IsManifold 𝓘(ℝ, M) 1 U],
    Module.finrank ℝ M = 2 * m + 1 →
    ∀ (o : ∀ x : U, Orientation ℝ (TangentSpace 𝓘(ℝ, M) x) (Fin (Module.finrank ℝ M))),
    IsLocallyConstantOrientation o →
    ∀ (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, U)), IsOpenEmbedding e →
    IsClosed (e '' {q | (q.1 : ℝ) ≤ 3 / 4}) → IsCompact (endSet e (1 / 2))ᶜ →
    ∀ (h : C(UnitSphere K, X)), (∀ (z : Circle) x, h (z • x) = z • h x) →
    (∀ x : UnitSphere K, ((e (quarter, Quotient.mk _ x) : U) : QuotientBase (X := X)) =
      OrbitPrincipalFiber.projection (h x)) → False

/-- A compact Hausdorff circle space with a nowhere-vanishing weight-one spinor map has no
oriented Hopf cone end. -/
theorem noOrientedHopfConeEnd_of_spinor (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : C(X, V)) (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) (hne : ∀ x, s x ≠ 0) :
    NoOrientedHopfConeEnd X K m := by
  intro U M _ _ _ _ _ hE o ho e he hclosed hcompact h heq hlift
  exact no_spinor_framed_cone_end K m hm s hs hne U hE o ho e he hclosed hcompact h heq hlift

/-- **Whole-boundary contradiction on the actual retained SW configuration set.** -/
theorem no_actual_retained_cone_end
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
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (m : ℕ) (hm : Module.finrank ℂ (D p).ker = m + 1) :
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
      NoOrientedHopfConeEnd upstairs (D p).ker m := by
  intro f R
  obtain ⟨hR, hs, ε, hε, δ, hδ, hdata⟩ := actual_retained_framed_space
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  refine ⟨hR, hs, ?_⟩
  intro _ eS
  refine ⟨ε, hε, δ, hδ, fun r hr0 hrε => ?_⟩
  intro upstairs
  obtain ⟨hup, hdata'⟩ := hdata r hr0 hrε
  refine ⟨hup, ?_⟩
  intro _
  obtain ⟨hcont, hcU, ht2, s, hs_eq, hs_ne⟩ := hdata'
  have := hfinite
  exact noOrientedHopfConeEnd_of_spinor (D p).ker m hm s hs_eq hs_ne

end IndexTheory.Index.ActualRetainedConeEndConsumer
#lint- only unusedArguments simpNF checkType synTaut
