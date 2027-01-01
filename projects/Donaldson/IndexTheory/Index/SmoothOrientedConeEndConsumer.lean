import IndexTheory.Index.FramedConeEndConsumer
import IndexTheory.Index.SmoothHomologicalOrientation
import Mathlib.Tactic.Linter

/-!
# Smooth orientations suffice for the whole-boundary contradiction

By `SmoothHomologicalOrientation`, a `C¹` manifold with a tangent orientation field that is
locally constant in the tangent-bundle trivializations carries a locally realized
homological orientation by generators. Hence the two whole-boundary contradictions also hold for smoothly oriented manifolds:
- `no_smooth_oriented_hopf_cone_end`: a Hausdorff smoothly oriented `(2m+1)`-manifold with a
  proper cone end on `CircleQuotient K` and compact complement of the end region carries no
  class restricting to the Hopf class.
- `no_smooth_framed_cone_end`: the framed form, with the class supplied by the constructed
  Euler class of a principal circle space.

Constructing the actual moduli objects remains open.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.SmoothOrientedConeEndConsumer
open Set Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open scoped Manifold
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.ConeEndBoundary IndexTheory.Index.ActualLinkConeEndConsumer
open IndexTheory.Index.ActualLinkTopEvaluationConsumer IndexTheory.Index.FramedConeEndConsumer
open IndexTheory.Index.SmoothHomologicalOrientation

/-- **Smooth form of the whole-boundary contradiction.** -/
theorem no_smooth_oriented_hopf_cone_end (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    (hE : Module.finrank ℝ E = 2 * m + 1)
    (o : ∀ x : X, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ho : IsLocallyConstantOrientation o)
    (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (hcompact : IsCompact (endSet e (1 / 2))ᶜ)
    (a : IntegralH2 X)
    (ha : integralSingularCohomologyMap 2 ((singularSubspaceInclusion (endSet e (1 / 2))).comp (slice e)) a =
      hopfClass K) : False := by
  obtain ⟨μ, hμ, hlocal⟩ := exists_homological_orientation o ho
  have key : ∀ n (hn : n = 2 * m + 1) (μ : ∀ x : X, integralLocalHomology n x)
      (hμ : ∀ x, Function.Bijective (fun z : ℤ => z • μ x))
      (hlocal : ∀ x : X, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
        ∃ b : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
          integralRelativeHomologyMap n (ContinuousMap.id X)
            (show Lᶜ ⊆ ({y}ᶜ : Set X) from compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = μ y),
      False := by
    intro n hn μ hμ hlocal
    subst hn
    exact no_oriented_hopf_cone_end K m hm hE μ hμ hlocal e he hclosed hcompact a ha
  exact key _ hE μ hμ hlocal

/-- **Smooth framed form of the whole-boundary contradiction.** -/
theorem no_smooth_framed_cone_end (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [IsCancelSMul Circle Y]
    [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
    [CompactSpace (QuotientBase (X := Y))] [T2Space (QuotientBase (X := Y))]
    (U : Set (QuotientBase (X := Y)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E U]
    [IsManifold 𝓘(ℝ, E) 1 U] (hE : Module.finrank ℝ E = 2 * m + 1)
    (o : ∀ x : U, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ho : IsLocallyConstantOrientation o)
    (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, U)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (hcompact : IsCompact (endSet e (1 / 2))ᶜ)
    (h : C(UnitSphere K, Y)) (heq : ∀ (z : Circle) x, h (z • x) = z • h x)
    (hlift : ∀ x : UnitSphere K,
      ((e (⟨1 / 4, by norm_num, by norm_num⟩, Quotient.mk _ x) : U) : QuotientBase (X := Y)) =
        OrbitPrincipalFiber.projection (h x)) : False := by
  obtain ⟨μ, hμ, hlocal⟩ := exists_homological_orientation o ho
  have key : ∀ n (hn : n = 2 * m + 1) (μ : ∀ x : U, integralLocalHomology n x)
      (hμ : ∀ x, Function.Bijective (fun z : ℤ => z • μ x))
      (hlocal : ∀ x : U, ∃ L : Set U, IsCompact L ∧ x ∈ interior L ∧
        ∃ b : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
          integralRelativeHomologyMap n (ContinuousMap.id U)
            (show Lᶜ ⊆ ({y}ᶜ : Set U) from compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = μ y),
      False := by
    intro n hn μ hμ hlocal
    subst hn
    exact no_framed_oriented_cone_end K m hm U hE μ hμ hlocal e he hclosed hcompact h heq hlift
  exact key _ hE μ hμ hlocal

end IndexTheory.Index.SmoothOrientedConeEndConsumer
#lint- only unusedArguments simpNF checkType synTaut
