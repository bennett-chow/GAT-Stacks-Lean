import IndexTheory.Index.FramedHopfExtension
import IndexTheory.Index.ActualLinkConeEndConsumer
import Mathlib.Tactic.Linter

/-!
# No framed circle bundle has an oriented interior with a proper cone end on the link

Let `Y` be a principal circle space with compact Hausdorff orbit base `B`, and let
`U ⊆ B` be an open topological `(2m+1)`-manifold with a locally realized orientation.
Suppose `U` has a proper cone end `e : (0,1) × CircleQuotient K → U` with `dim_ℂ K = m + 1`
and compact complement of the end region. Suppose also that the quarter slice of the end
lifts equivariantly to the unit sphere of `K`.

Then we reach a contradiction. The constructed weight-one Euler class of `Y`, restricted to
`U`, extends the original Hopf class of the link (`FramedHopfExtension`), and this is
excluded by `ActualLinkConeEndConsumer.no_oriented_hopf_cone_end`.

In the moduli argument:
- `Y` is the framed irreducible configuration space over the compact excised moduli space;
- `U` is its interior;
- `e` is the collar coming from the reducible cone.

Constructing these objects from the original Seiberg–Witten equations remains open.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.FramedConeEndConsumer
open Set Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.ConeEndBoundary IndexTheory.Index.ActualLinkConeEndConsumer
open IndexTheory.Index.ActualLinkTopEvaluationConsumer IndexTheory.Index.FramedHopfExtension

/-- **Topological core of nonpositivity, framed form.** -/
theorem no_framed_oriented_cone_end (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [IsCancelSMul Circle Y]
    [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
    [CompactSpace (QuotientBase (X := Y))] [T2Space (QuotientBase (X := Y))]
    (U : Set (QuotientBase (X := Y)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E U]
    (hE : Module.finrank ℝ E = 2 * m + 1)
    (μ : ∀ x : U, integralLocalHomology (2 * m + 1) x)
    (hμ : ∀ x, Function.Bijective (fun z : ℤ => z • μ x))
    (hlocal : ∀ x : U, ∃ L : Set U, IsCompact L ∧ x ∈ interior L ∧
      ∃ b : integralRelativeHomology (2 * m + 1) Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap (2 * m + 1) (ContinuousMap.id U)
          (show Lᶜ ⊆ ({y}ᶜ : Set U) from compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = μ y)
    (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, U)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (hcompact : IsCompact (endSet e (1 / 2))ᶜ)
    (h : C(UnitSphere K, Y)) (heq : ∀ (z : Circle) x, h (z • x) = z • h x)
    (hlift : ∀ x : UnitSphere K,
      ((e (⟨1 / 4, by norm_num, by norm_num⟩, Quotient.mk _ x) : U) : QuotientBase (X := Y)) =
        OrbitPrincipalFiber.projection (h x)) : False := by
  have hσ := eulerClass_pullback_of_lift
    ((singularSubspaceInclusion U).comp ((singularSubspaceInclusion (endSet e (1 / 2))).comp (slice e)))
    h heq (fun x => hlift x) 1
  refine no_oriented_hopf_cone_end K m hm hE μ hμ hlocal e he hclosed hcompact
    (integralSingularCohomologyMap 2 (singularSubspaceInclusion U)
      (OrbitLineConstructedEulerClass.eulerClass (X := Y) 1)) ?_
  rw [← LinearMap.comp_apply, ← integralSingularCohomologyMap_comp]
  exact hσ

end IndexTheory.Index.FramedConeEndConsumer
#lint- only unusedArguments simpNF checkType synTaut
