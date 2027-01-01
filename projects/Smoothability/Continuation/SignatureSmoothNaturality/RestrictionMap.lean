import Continuation.SignatureSmoothNaturality.CohomologyMap
import Continuation.SignatureSmoothHomology.Restriction

/-! Pullback of real simplicial cohomology and naturality of smooth restriction. -/
noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham
universe u
variable {X Y Z : SSet.{u}}

/-- Real simplicial cochain pullback is precomposition on actual simplices. -/
def ssetCochainPullback (f : X ⟶ Y) (k : ℕ) : SSetCochain Y k →ₗ[ℝ] SSetCochain X k :=
  LinearMap.funLeft ℝ ℝ (f.app (Opposite.op ⦋k⦌))

theorem ssetCoboundary_ssetCochainPullback (f : X ⟶ Y) (k : ℕ) (a : SSetCochain Y k) :
    ssetCoboundary X k (ssetCochainPullback f k a) =
      ssetCochainPullback f (k + 1) (ssetCoboundary Y k a) := by
  funext σ
  change (∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * a (f.app _ (X.δ i σ))) =
    ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * a (Y.δ i (f.app _ σ))
  exact Finset.sum_congr rfl fun i _ => by rw [SSet.δ_naturality_apply]

/-- Simplicial pullback preserves the actual cocycle submodule. -/
def ssetCocyclePullback (f : X ⟶ Y) (k : ℕ) :
    (ssetCoboundary Y k).ker →ₗ[ℝ] (ssetCoboundary X k).ker :=
  (ssetCochainPullback f k).restrict fun a ha => LinearMap.mem_ker.mpr <| by
    rw [ssetCoboundary_ssetCochainPullback, LinearMap.mem_ker.mp ha, map_zero]

private theorem pullback_class_zero (f : X ⟶ Y) (k : ℕ) (a : (ssetCoboundary Y k).ker)
    (ha : ssetCocycleClass k a = 0) : ssetCocycleClass k (ssetCocyclePullback f k a) = 0 := by
  cases k with
  | zero =>
    have hz : a = 0 := ssetCocycleClass_zero_injective (ha.trans (map_zero _).symm)
    rw [hz, map_zero, map_zero]
  | succ k =>
    obtain ⟨b, hb⟩ := (ssetCocycleClass_eq_iff k a 0).mp (ha.trans (map_zero _).symm)
    have he : ssetCocyclePullback f (k + 1) a =
        ⟨ssetCoboundary X k (ssetCochainPullback f k b),
          LinearMap.mem_ker.mpr (ssetCoboundary_ssetCoboundary _ _)⟩ := by
      apply Subtype.ext
      change ssetCochainPullback f (k + 1) (a : SSetCochain Y (k + 1)) =
        ssetCoboundary X k (ssetCochainPullback f k b)
      simp only [ZeroMemClass.coe_zero, sub_zero] at hb
      rw [ssetCoboundary_ssetCochainPullback, hb]
    rw [he]
    exact ssetCocycleClass_coboundary k _

/-- Contravariant action of a simplicial map on the original real simplicial cohomology. -/
def ssetCohomologyPullback (f : X ⟶ Y) (k : ℕ) :
    ssetCohomology Y k →ₗ[ℝ] ssetCohomology X k :=
  descSurjective (ssetCocycleClass k) (ssetCocycleClass_surjective k)
    ((ssetCocycleClass k).comp (ssetCocyclePullback f k)) (pullback_class_zero f k)

theorem ssetCohomologyPullback_cocycleClass (f : X ⟶ Y) (k : ℕ) (a : (ssetCoboundary Y k).ker) :
    ssetCohomologyPullback f k (ssetCocycleClass k a) =
      ssetCocycleClass k (ssetCocyclePullback f k a) := by
  rw [ssetCohomologyPullback, descSurjective_apply, LinearMap.comp_apply]

@[simp] theorem ssetCohomologyPullback_id (k : ℕ) (a : ssetCohomology X k) :
    ssetCohomologyPullback (𝟙 X) k a = a := by
  obtain ⟨b, rfl⟩ := ssetCocycleClass_surjective k a
  rw [ssetCohomologyPullback_cocycleClass]
  rfl

theorem ssetCohomologyPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) (a : ssetCohomology Z k) :
    ssetCohomologyPullback (f ≫ g) k a =
      ssetCohomologyPullback f k (ssetCohomologyPullback g k a) := by
  obtain ⟨b, rfl⟩ := ssetCocycleClass_surjective k a
  rw [ssetCohomologyPullback_cocycleClass, ssetCohomologyPullback_cocycleClass,
    ssetCohomologyPullback_cocycleClass]
  rfl

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N]

/-- Pullback and restriction commute on every original singular cochain. -/
theorem singularToSmoothCochain_natural (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (a : SSetCochain (TopCat.toSSet.obj (TopCat.of N)) k) :
    singularToSmoothCochain I M k
        (ssetCochainPullback
          (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))) k a) =
      homCochainPullback f hf k (singularToSmoothCochain J N k a) := rfl

/-- Restricting continuous cohomology classes to smooth simplices commutes with smooth pullback. -/
theorem singularToSmoothCohomology_natural (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (a : ssetCohomology (TopCat.toSSet.obj (TopCat.of N)) k) :
    singularToSmoothCohomology I M k (ssetCohomologyPullback
        (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))) k a) =
      homCohomologyMap f hf k (singularToSmoothCohomology J N k a) := by
  obtain ⟨b, rfl⟩ := ssetCocycleClass_surjective k a
  rw [ssetCohomologyPullback_cocycleClass, singularToSmoothCohomology_ssetCocycleClass,
    singularToSmoothCohomology_ssetCocycleClass, homCohomologyMap_smoothCocycleClass]
  apply congrArg (smoothCocycleClass k)
  apply Subtype.ext
  exact singularToSmoothCochain_natural f hf k b

end Smooth
end IndexTheory.DeRham
