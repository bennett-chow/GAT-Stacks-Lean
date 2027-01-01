import IndexTheory.Index.SpinorFramedBundle
import IndexTheory.Index.SmoothOrientedConeEndConsumer
import Mathlib.Tactic.Linter

/-!
# The whole-boundary contradiction from a nowhere-vanishing physical spinor

This is the framed whole-boundary contradiction with its principal-bundle hypotheses
replaced by the structure an irreducible Seiberg–Witten configuration space has:
- a compact Hausdorff space `X`;
- a continuous circle action;
- a continuous, nowhere-vanishing, weight-one equivariant map `s : X → V` (the physical
  spinor).

By `SpinorFramedBundle`, `X` is then a principal circle space over a compact Hausdorff orbit
base. Suppose an open subset `U` of that base is a smoothly oriented `(2m+1)`-manifold with:
- a proper cone end on `CircleQuotient K` (`dim_ℂ K = m + 1`);
- compact complement of the end region;
- a quarter slice that lifts equivariantly to the unit sphere of `K`.

Then we reach a contradiction.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.SpinorFramedConeEndConsumer
open Set Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open scoped Manifold
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.ConeEndBoundary IndexTheory.Index.SmoothHomologicalOrientation
open IndexTheory.Index.SmoothOrientedConeEndConsumer IndexTheory.Index.SpinorFramedBundle

/-- **Whole-boundary contradiction for a framed configuration space with a physical
spinor.** -/
theorem no_spinor_framed_cone_end (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : C(X, V)) (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) (hne : ∀ x, s x ≠ 0)
    (U : Set (QuotientBase (X := X)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E U]
    [IsManifold 𝓘(ℝ, E) 1 U] (hE : Module.finrank ℝ E = 2 * m + 1)
    (o : ∀ x : U, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ho : IsLocallyConstantOrientation o)
    (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, U)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (hcompact : IsCompact (endSet e (1 / 2))ᶜ)
    (h : C(UnitSphere K, X)) (heq : ∀ (z : Circle) x, h (z • x) = z • h x)
    (hlift : ∀ x : UnitSphere K,
      ((e (⟨1 / 4, by norm_num, by norm_num⟩, Quotient.mk _ x) : U) : QuotientBase (X := X)) =
        OrbitPrincipalFiber.projection (h x)) : False := by
  let := spinorFree s hs hne
  let := spinorFiberBundle s hs hne
  have := spinorPrincipal s hs hne
  obtain ⟨hc, ht⟩ := compact_t2_base (X := X)
  exact no_smooth_framed_cone_end K m hm U hE o ho e he hclosed hcompact h heq hlift

end IndexTheory.Index.SpinorFramedConeEndConsumer
#lint- only unusedArguments simpNF checkType synTaut
