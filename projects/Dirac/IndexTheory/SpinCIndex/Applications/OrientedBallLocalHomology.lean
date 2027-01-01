import IndexTheory.SpinCIndex.Applications.IntegralRelativeSimplexMap
import IndexTheory.DeRham.OrientedBallDiffeomorph
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts

/-!
# The actual local-homology map of a positive parametrization

The partial homeomorphism is constructed from the SAME oriented ball
parametrization. Its original integral local-homology map carries the
coefficient-one model simplex to the SAME oriented simplex. This does not
yet compare the tangent-chart model orientation or assert a generator.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.OrientedBallLocalHomology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

def partialHomeomorph (ψ : OrientedBallParam m o) :
    OpenPartialHomeomorph (Fin (m + 1) → ℝ) M :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (ψ.injOn.toPartialEquiv ψ.toFun ψ.domain)
    ψ.contMDiffOn.continuousOn
    (by
      change IsOpenMap (fun x : ψ.domainOpens => (ψ.diffeomorph x : M))
      exact ψ.imageOpens.isOpen.isOpenMap_subtype_val.comp ψ.diffeomorph.toHomeomorph.isOpenMap)
    ψ.isOpen_domain

theorem partialHomeomorph_apply (ψ : OrientedBallParam m o) (x : Fin (m + 1) → ℝ) :
    partialHomeomorph ψ x = ψ.toFun x := rfl

theorem partialHomeomorph_source (ψ : OrientedBallParam m o) :
    (partialHomeomorph ψ).source = ψ.domain := rfl

theorem partialHomeomorph_target (ψ : OrientedBallParam m o) :
    (partialHomeomorph ψ).target = ψ.toFun '' ψ.domain := rfl

open IntegralSmoothRelativeSimplex IntegralRelativeSimplexMap

omit [I.Boundaryless] in
private theorem simplex_faces_avoid_image (ψ : OrientedBallParam m o)
    (y : Fin (m + 1) → ℝ) (hy : y ∈ ψ.domain)
    (hτ : ∀ (i : Fin (m + 2)) x, ((tauSimplex (m + 1)).face i).1 x ∈ ({y}ᶜ : Set _)) :
    ∀ (i : Fin (m + 2)) x, (ψ.simplex.face i).1 x ∈ ({ψ.toFun y}ᶜ : Set M) := by
  intro i x h
  apply hτ i x
  apply ψ.injOn (ψ.tauMap_mem _ (faceMap_mem_stdSimplexAff i x.2)) hy
  exact h

theorem localHomologyMap_tauClass [T1Space M] (ψ : OrientedBallParam m o)
    (y : Fin (m + 1) → ℝ) (hy : y ∈ ψ.domain)
    (hτ : ∀ (i : Fin (m + 2)) x, ((tauSimplex (m + 1)).face i).1 x ∈ ({y}ᶜ : Set _)) :
    (integralLocalHomologyOpenPartialHomeomorphIso (m + 1) (partialHomeomorph ψ) y hy).hom.hom
      (integralSmoothRelativeClass (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) m ({y}ᶜ : Set _)
        (tauSimplex (m + 1)) hτ) =
      integralSmoothRelativeClass (I := I) m ({ψ.toFun y}ᶜ : Set M) ψ.simplex
        (simplex_faces_avoid_image ψ y hy hτ) := by
  exact integralSmoothRelativeClass_localMap m (partialHomeomorph ψ) ψ.contMDiffOn
    (tauSimplex (m + 1)) ψ.simplex (fun t => ψ.tauMap_mem t t.2)
    (fun _ => rfl) y hy hτ

end IndexTheory.SpinCIndex.OrientedBallLocalHomology
