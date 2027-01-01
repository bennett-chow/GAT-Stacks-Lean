import Continuation.SignatureSmoothContractible.PrismOperator

/-! The prism gives homotopy invariance of the original cohomology and homology maps. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F)

theorem smoothCocyclesPullback_apply (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (α : (smoothCoboundary (I := I') (M := N) k).ker) :
    (smoothCocyclesPullback f hf k α : SmoothCochain I M k) = homCochainPullback f hf k α :=
  rfl

/-- The two ends of a smooth homotopy pull back a cocycle to cohomologous cocycles. -/
theorem smoothCocycleClass_smoothCocyclesPullback_slice (k : ℕ)
    (α : (smoothCoboundary (I := I') (M := N) k).ker) :
    smoothCocycleClass k (smoothCocyclesPullback (fun x => F (1, x)) (contMDiff_slice hF 1) k α) =
      smoothCocycleClass k
        (smoothCocyclesPullback (fun x => F (0, x)) (contMDiff_slice hF 0) k α) := by
  have hα : smoothCoboundary k (α : SmoothCochain I' N k) = 0 := α.property
  cases k with
  | zero =>
    congr 1
    apply Subtype.ext
    rw [smoothCocyclesPullback_apply, smoothCocyclesPullback_apply, ← sub_eq_zero,
      ← prismOperator_smoothCoboundary_zero hF, hα, map_zero]
  | succ m =>
    refine (smoothCocycleClass_eq_iff m _ _).2 ⟨prismOperator hF m α, ?_⟩
    rw [smoothCocyclesPullback_apply, smoothCocyclesPullback_apply,
      ← smoothCoboundary_prismOperator_add hF, hα, map_zero, add_zero]

/-- **Homotopy invariance**: the two ends of a smooth homotopy induce the same map on smooth
singular cohomology. -/
theorem homCohomologyMap_slice_one_eq_slice_zero (k : ℕ) :
    homCohomologyMap (fun x => F (1, x)) (contMDiff_slice hF 1) k =
      homCohomologyMap (fun x => F (0, x)) (contMDiff_slice hF 0) k := by
  apply LinearMap.ext
  intro x
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective k x
  rw [homCohomologyMap_smoothCocycleClass, homCohomologyMap_smoothCocycleClass,
    smoothCocycleClass_smoothCocyclesPullback_slice hF]

omit hF in
/-- **Homotopy invariance**: smoothly homotopic maps induce the same map on smooth singular
cohomology. -/
theorem homCohomologyMap_eq_of_homotopy {f g : M → N} (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I I' ∞ g) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F)
    (h0 : ∀ x, F (0, x) = f x) (h1 : ∀ x, F (1, x) = g x) (k : ℕ) :
    homCohomologyMap f hf k = homCohomologyMap g hg k := by
  obtain rfl : f = fun x => F (0, x) := funext fun x => (h0 x).symm
  obtain rfl : g = fun x => F (1, x) := funext fun x => (h1 x).symm
  exact (homCohomologyMap_slice_one_eq_slice_zero hF k).symm

/-- Smoothly homotopic maps induce the same pushforward on smooth singular homology. -/
theorem smoothHomologyMap_eq_of_homotopy
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {f g : M → N} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    {T : ℝ × M → N} (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ T)
    (h0 : ∀ x, T (0, x) = f x) (h1 : ∀ x, T (1, x) = g x) (k : ℕ) :
    smoothHomologyMap f hf k = smoothHomologyMap g hg k := by
  apply LinearMap.ext
  intro z
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro φ
  obtain ⟨c, rfl⟩ := kroneckerPairing_surjective (I := J) (M := N) k φ
  change kroneckerPairing J N k c (smoothHomologyMap f hf k z) =
    kroneckerPairing J N k c (smoothHomologyMap g hg k z)
  rw [← kroneckerPairing_smoothCohomologyMap, ← kroneckerPairing_smoothCohomologyMap,
    homCohomologyMap_eq_of_homotopy hf hg hT h0 h1]

end IndexTheory.DeRham
