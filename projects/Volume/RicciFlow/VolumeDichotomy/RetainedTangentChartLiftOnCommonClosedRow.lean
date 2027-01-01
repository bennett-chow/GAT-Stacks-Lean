/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition

/-! # Lifting the target chart through the source chart on the very same closed row -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {U V : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] [T2Space U]
  [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V]
  [IsManifold (𝓡 4) ∞ V] [T2Space V]

/-- If the closed-row image of a target set is captured in the chosen inner
chart core, lift its entire open overlap through the inner chart. The lifts
of the test set lie in that very core. Both descriptions pull the closed metric
back to exactly the same tensor on the overlap. -/
theorem exists_lift_on_captured_closed_chart
    (outer : U → N) (ho : IsLocalDiffeomorph (𝓡 4) 𝓘(ℝ, E) ∞ outer) (io : Injective outer)
    (inner : V → N) (hi : IsLocalDiffeomorph (𝓡 4) 𝓘(ℝ, E) ∞ inner) (ii : Injective inner)
    {K : Set U} {C : Set V} (captured : outer '' K ⊆ inner '' C) :
    ∃ W : Opens U, (W : Set U) = outer ⁻¹' range inner ∧ K ⊆ W ∧
      ∃ (lift : W → V) (smooth : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ lift),
        Injective lift ∧ inner ∘ lift = outer ∘ Subtype.val ∧
          MapsTo lift (Subtype.val ⁻¹' K) C ∧
          ∀ G : SmoothRiemannianMetric 𝓘(ℝ, E) N,
            localPullMetric (localPullMetric G inner hi) lift smooth =
              localPullMetric G (outer ∘ Subtype.val)
                (isLocalDiffeomorph_comp ho (isLocalDiffeomorph_subtype_val W)) := by
  let W : Opens U := ⟨outer ⁻¹' range inner, hi.image.isOpen.preimage ho.contMDiff.continuous⟩
  let changeChart := DifferentialGeometry.Topology.diffeomorphRangeOfInjective hi ii
  let into : W → hi.image := fun x => ⟨outer x.val, x.property⟩
  let lift := changeChart.symm ∘ into
  have hl : IsLocalDiffeomorph (𝓡 4) 𝓘(ℝ, E) ∞ into := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict (V := hi.image) (fun y : W => y.property)
      ((isLocalDiffeomorph_comp ho (isLocalDiffeomorph_subtype_val W)) x)
  have smooth := isLocalDiffeomorph_comp changeChart.symm.isLocalDiffeomorph hl
  have eq (x : W) : inner (lift x) = outer x.val :=
    congrArg Subtype.val (changeChart.apply_symm_apply (into x))
  have inj : Injective lift := fun x y e => Subtype.ext (io
    ((eq x).symm.trans ((congrArg inner e).trans (eq y))))
  have core : MapsTo lift (Subtype.val ⁻¹' K) C := by
    intro x hx
    obtain ⟨y, hy, same⟩ := captured (mem_image_of_mem outer hx)
    exact ii (same.trans (eq x).symm) ▸ hy
  have same : inner ∘ lift = outer ∘ Subtype.val := funext eq
  refine ⟨W, rfl, fun x hx => ?_, lift, smooth, inj, same, core, ?_⟩
  · exact image_subset_range inner C (captured (mem_image_of_mem outer hx))
  · intro G
    rw [localPullMetric_comp G inner lift hi smooth (isLocalDiffeomorph_comp hi smooth)]
    congr 1

end RicciFlow.VolumeDichotomy
