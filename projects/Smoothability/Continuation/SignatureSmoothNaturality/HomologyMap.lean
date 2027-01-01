import Continuation.SignatureSmoothNaturality.SimplexMap
import Continuation.SignatureSmoothHomology.Pairing

/-! Pushforward on original smooth chains, cycles and homology along a smooth map. -/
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

/-- Pushforward of smooth singular chains along a smooth map. -/
def smoothChainMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    SmoothChain I M k →ₗ[ℝ] SmoothChain J N k :=
  Finsupp.lmapDomain ℝ ℝ fun σ => σ.pushforward f hf

theorem smoothChainMap_single (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (σ : SmoothSimplex I M k) (a : ℝ) :
    smoothChainMap f hf k (Finsupp.single σ a) = Finsupp.single (σ.pushforward f hf) a :=
  Finsupp.mapDomain_single

theorem smoothBoundary_smoothChainMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : SmoothChain I M (k + 1)) :
    smoothBoundary k (smoothChainMap f hf (k + 1) c) =
      smoothChainMap f hf k (smoothBoundary k c) := by
  have h : (smoothBoundary k).comp (smoothChainMap f hf (k + 1)) =
      (smoothChainMap f hf k).comp (smoothBoundary k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, smoothChainMap_single, smoothBoundary_single,
      smoothBoundary_single, LinearMap.map_smul, simplexBoundary, simplexBoundary,
      map_sum (smoothChainMap f hf k)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, smoothChainMap_single, SmoothSimplex.pushforward_face]
  exact LinearMap.congr_fun h c

theorem smoothChainMap_mem_smoothCycles (f : M → N) (hf : ContMDiff I J ∞ f) {k : ℕ}
    {z : SmoothChain I M k} (hz : z ∈ smoothCycles I M k) :
    smoothChainMap f hf k z ∈ smoothCycles J N k := by
  cases k with
  | zero =>
    rw [smoothCycles_zero]
    exact Submodule.mem_top
  | succ k =>
    rw [mem_smoothCycles_succ] at hz ⊢
    rw [smoothBoundary_smoothChainMap, hz, map_zero]

/-- Pushforward of smooth singular cycles. -/
def smoothCyclesMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    smoothCycles I M k →ₗ[ℝ] smoothCycles J N k :=
  (smoothChainMap f hf k).restrict fun _ hz => smoothChainMap_mem_smoothCycles f hf hz

theorem smoothCyclesMap_coe (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (z : smoothCycles I M k) :
    (smoothCyclesMap f hf k z : SmoothChain J N k) = smoothChainMap f hf k z :=
  rfl

theorem smoothCycleClass_smoothCyclesMap_eq_zero (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (z : smoothCycles I M k) (hz : smoothCycleClass k z = 0) :
    smoothCycleClass k (smoothCyclesMap f hf k z) = 0 := by
  obtain ⟨b, hb⟩ := (smoothCycleClass_eq_zero_iff k z).mp hz
  rw [smoothCycleClass_eq_zero_iff, smoothCyclesMap_coe]
  exact ⟨smoothChainMap f hf (k + 1) b, by rw [smoothBoundary_smoothChainMap, hb]⟩

/-- The map induced on smooth singular homology by a smooth map. -/
def smoothHomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    smoothSingularHomology I M k →ₗ[ℝ] smoothSingularHomology J N k :=
  descSurjective (A := smoothCycles I M k) (B := smoothSingularHomology I M k)
    (C := smoothSingularHomology J N k) (smoothCycleClass k) (smoothCycleClass_surjective k)
    ((smoothCycleClass k).comp (smoothCyclesMap f hf k))
    (smoothCycleClass_smoothCyclesMap_eq_zero f hf k)

theorem smoothHomologyMap_smoothCycleClass (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (z : smoothCycles I M k) :
    smoothHomologyMap f hf k (smoothCycleClass k z) =
      smoothCycleClass k (smoothCyclesMap f hf k z) := by
  rw [smoothHomologyMap, descSurjective_apply, LinearMap.comp_apply]

end IndexTheory.DeRham
