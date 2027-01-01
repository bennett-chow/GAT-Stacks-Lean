import Continuation.SignatureSmoothHomology.Duality
import Continuation.SignatureSmoothNaturality.HomologyMap

/-! Pullback on original smooth cochains and cohomology is dual to homological pushforward. -/
noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Pullback of smooth singular cochains along a smooth map. -/
def homCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    SmoothCochain J N k →ₗ[ℝ] SmoothCochain I M k :=
  LinearMap.funLeft ℝ ℝ fun σ => σ.pushforward f hf

theorem homCochainPullback_apply (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : SmoothCochain J N k) (σ : SmoothSimplex I M k) :
    homCochainPullback f hf k g σ = g (σ.pushforward f hf) :=
  rfl

/-- Naturality of the Kronecker evaluation: `⟨f^* g, c⟩ = ⟨g, f_* c⟩`. -/
theorem kroneckerChain_smoothCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : SmoothCochain J N k) (c : SmoothChain I M k) :
    kroneckerChain I M k (homCochainPullback f hf k g) c =
      kroneckerChain J N k g (smoothChainMap f hf k c) := by
  have h : kroneckerChain I M k (homCochainPullback f hf k g) =
      (kroneckerChain J N k g).comp (smoothChainMap f hf k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothChainMap_single, kroneckerChain_single, kroneckerChain_single,
      homCochainPullback_apply]
  exact LinearMap.congr_fun h c

theorem smoothCoboundary_homCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : SmoothCochain J N k) :
    smoothCoboundary k (homCochainPullback f hf k g) =
      homCochainPullback f hf (k + 1) (smoothCoboundary k g) := by
  funext σ
  rw [smoothCoboundary_apply, homCochainPullback_apply, smoothCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homCochainPullback_apply, SmoothSimplex.pushforward_face]

/-- Pullback of smooth singular cocycles. -/
def smoothCocyclesPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    (smoothCoboundary (I := J) (M := N) k).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) k).ker :=
  (homCochainPullback f hf k).restrict fun g hg => by
    rw [LinearMap.mem_ker, smoothCoboundary_homCochainPullback, LinearMap.mem_ker.mp hg,
      map_zero]

theorem smoothCocycleClass_smoothCocyclesPullback_eq_zero (f : M → N)
    (hf : ContMDiff I J ∞ f) (k : ℕ) (g : (smoothCoboundary (I := J) (M := N) k).ker)
    (hg : smoothCocycleClass k g = 0) :
    smoothCocycleClass k (smoothCocyclesPullback f hf k g) = 0 := by
  rw [smoothCocycleClass_eq_zero_iff_forall_cycles] at hg ⊢
  intro z hz
  exact (kroneckerChain_smoothCochainPullback f hf k g z).trans
    (hg _ (smoothChainMap_mem_smoothCycles f hf hz))

/-- The map induced on smooth singular cohomology by a smooth map. -/
def homCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    smoothSingularCohomology J N k →ₗ[ℝ] smoothSingularCohomology I M k :=
  descSurjective (A := (smoothCoboundary (I := J) (M := N) k).ker)
    (B := smoothSingularCohomology J N k) (C := smoothSingularCohomology I M k)
    (smoothCocycleClass k) (smoothCocycleClass_surjective k)
    ((smoothCocycleClass k).comp (smoothCocyclesPullback f hf k))
    (smoothCocycleClass_smoothCocyclesPullback_eq_zero f hf k)

theorem homCohomologyMap_smoothCocycleClass (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : (smoothCoboundary (I := J) (M := N) k).ker) :
    homCohomologyMap f hf k (smoothCocycleClass k g) =
      smoothCocycleClass k (smoothCocyclesPullback f hf k g) := by
  rw [homCohomologyMap, descSurjective_apply, LinearMap.comp_apply]

/-- **Naturality of the Kronecker pairing**: `⟨f^* x, h⟩ = ⟨x, f_* h⟩`. -/
theorem kroneckerPairing_smoothCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (x : smoothSingularCohomology J N k) (h : smoothSingularHomology I M k) :
    kroneckerPairing I M k (homCohomologyMap f hf k x) h =
      kroneckerPairing J N k x (smoothHomologyMap f hf k h) := by
  obtain ⟨g, rfl⟩ := smoothCocycleClass_surjective k x
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [homCohomologyMap_smoothCocycleClass, smoothHomologyMap_smoothCycleClass,
    kroneckerPairing_apply, kroneckerPairing_apply]
  exact kroneckerChain_smoothCochainPullback f hf k g z

end IndexTheory.DeRham
