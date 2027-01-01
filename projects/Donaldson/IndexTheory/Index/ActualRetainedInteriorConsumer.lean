import IndexTheory.Index.ActualRetainedCollar
import IndexTheory.Index.ActualRetainedConeEndConsumer
import Mathlib.Tactic.Linter

/-!
# The actual retained interior is not a smoothly oriented manifold

This works in the original Coulomb-slice SW model, at a regular parameter with onto Dirac
operator, finite-dimensional kernel `K = ker D_p` with `dim_ℂ K = m + 1`, and compact
solution fibre. Take any small excision radius `r`. Let `U` be the orbit base of the
actual retained configuration set minus the orbit image of its whole frontier, which equals
the image of the actual equivariant radius-`r` link.

Then `U` admits no `C¹` atlas modelled on a `(2m+1)`-dimensional real normed space together
with a locally constant tangent orientation (`no_actual_retained_oriented_interior`).

The reason is that `U` has the actual proper collar of `ActualRetainedCollar`, and the
framed whole-boundary obstruction applies. So index nonpositivity reduces to showing that
`U` is such a manifold. Codex's `PhaseIrreducibleManifold.regular_irreducible_manifold`
supplies smooth charts on the irreducible locus at a regular value; an orientation must
come from S06.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualRetainedInteriorConsumer
open Set Metric Topology Bundle OrbitPrincipalFiber
open scoped Manifold ContDiff
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.ConeEndBoundary IndexTheory.Index.SmoothHomologicalOrientation
open IndexTheory.Index.RadialGraphCollar IndexTheory.Index.ActualRetainedCollar
open IndexTheory.Index.ActualRetainedConeEndConsumer

/-- The space `U` carries no `C¹` atlas modelled on an `n`-dimensional real normed space
with a locally constant tangent orientation. -/
def NotSmoothlyOriented (U : Type) [TopologicalSpace U] (n : ℕ) : Prop :=
  ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] [ChartedSpace M U]
    [IsManifold 𝓘(ℝ, M) 1 U], Module.finrank ℝ M = n →
    ∀ (o : ∀ x : U, Orientation ℝ (TangentSpace 𝓘(ℝ, M) x) (Fin (Module.finrank ℝ M))),
    IsLocallyConstantOrientation o → False

/-- The orbit base of `X` minus the image of the frontier set `Fr` is open and is not a
smoothly oriented `(2m+1)`-manifold. That image is also the image of an equivariant
radius-`r` lift `hl`. -/
def InteriorObstruction (X : Type) [TopologicalSpace X] [MulAction Circle X]
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] (rad : X → ℝ) (r : ℝ) (Fr : Set X)
    (m : ℕ) : Prop :=
  ∃ (U : Set (QuotientBase (X := X))) (hl : C(UnitSphere K, X)),
    IsOpen U ∧ Uᶜ = OrbitPrincipalFiber.projection '' Fr ∧
    (∀ (z : Circle) v, hl (z • v) = z • hl v) ∧ (∀ v, rad (hl v) = r) ∧
    Uᶜ = range (fun v => OrbitPrincipalFiber.projection (hl v)) ∧ NotSmoothlyOriented U (2 * m + 1)

/-- A proper collar on a compact Hausdorff framed space with a nowhere-vanishing spinor
yields the interior obstruction. -/
theorem interiorObstruction_of_collar (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : C(X, V)) (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) (hne : ∀ x, s x ≠ 0)
    (rad : X → ℝ) (r : ℝ) (Fr : Set X) (hcollar : HasProperCollar X K rad r Fr) :
    InteriorObstruction X K rad r Fr m := by
  obtain ⟨U, e, h, hl, hUo, he, hcl, hco, hheq, hlheq, hlift, -, hlr, hUc, hUF⟩ := hcollar
  refine ⟨U, hl, hUo, hUF, hlheq, hlr, hUc, ?_⟩
  intro M _ _ _ _ _ hE o ho
  exact noOrientedHopfConeEnd_of_spinor K m hm s hs hne U M hE o ho e he hcl hco h hheq hlift

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The actual retained interior is not a smoothly oriented `(2m+1)`-manifold.** -/
theorem no_actual_retained_oriented_interior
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
      InteriorObstruction upstairs (D p).ker
        (fun y => ‖kernelProjection (fderiv ℝ f 0) R hR (eS.symm y.1).1‖) r
        {y | eS.symm y.1 ∈ frontier (LocalGraphExcision.exterior f
          (kernelProjection (fderiv ℝ f 0) R hR) δ r)} m := by
  intro f R
  obtain ⟨hR, hs, ε, hε, δ, hδ, hdata⟩ := actual_retained_collar
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact m hm
  refine ⟨hR, hs, ?_⟩
  intro _ eS
  refine ⟨ε, hε, δ, hδ, fun r hr0 hrε => ?_⟩
  intro upstairs
  obtain ⟨hup, hdata'⟩ := hdata r hr0 hrε
  refine ⟨hup, ?_⟩
  intro _
  obtain ⟨⟨hcont, hcU, ht2, s, hs_eq, hs_ne⟩, hcollar⟩ := hdata'
  have := hfinite
  exact interiorObstruction_of_collar (D p).ker m hm s hs_eq hs_ne
    (fun y => ‖kernelProjection (fderiv ℝ f 0) R hR (eS.symm y.1).1‖) r _ hcollar

end IndexTheory.Index.ActualRetainedInteriorConsumer
#lint- only unusedArguments simpNF checkType synTaut
