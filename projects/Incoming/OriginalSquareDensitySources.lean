/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareDensity
import OriginalSquareRadiusSources

/-! # A reference probability for the physical squared test -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the given physical measure and its pushforward. The
test vanishes off a compact set of the original open carrier. -/
def nativeSquareReferenceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    (μ : Measure M) [IsProbabilityMeasure μ] (ν : Measure U) (j : U → M)
    (f : M → ℝ) (z : U → ℝ),
    Continuous j → Function.Injective j → IsOpenMap j →
    (∀ x, 0 ≤ f x) → AEMeasurable f μ → ContinuousOn f (range j) →
    Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)) →
    Continuous z → HasCompactSupport z → 0 < (∫ x, z x ^ 2 ∂ν) →
    ∃ F : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, 0 < F x) ∧ (∫ x, F x ∂μ) = 1 ∧
      ∀ x, f (j x) * z x ^ 2 ≤ 2 * (∫ y, z y ^ 2 ∂ν) * F (j x)

open _root_.Topology Function

/-- Extend the square and the weighted square from the open image.
Only the restriction of f to that image enters continuity. -/
theorem native_square_reference : nativeSquareReferenceContract := by
  intro E _ _ _ M _ _ _ _ _ _ _ U _ _ _ μ _ ν j f z hj hinj hop hf hmeas hcont hmap
    hz hc hX
  have he : IsOpenEmbedding j :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hj, hinj, hop⟩
  let v := fun x => z x ^ 2
  have hv : Continuous v := hz.pow 2
  have hs : HasCompactSupport v := by
    simp only [v, sq]
    exact hc.mul_right
  let V := j.extend v 0
  have hV : V ∘ j = v := extend_comp hinj _ _
  have hVc : Continuous V := by
    apply continuous_of_tsupport
    intro x hx
    obtain ⟨y, _, rfl⟩ := hs.tsupport_extend_zero_subset hj hx
    rw [← he.continuousAt_iff, hV]
    exact hv.continuousAt
  let w := fun x => f x * V x
  have hw : Continuous w := by
    apply continuous_of_tsupport
    intro x hx
    have hs' : tsupport w ⊆ tsupport V := tsupport_mul_subset_right
    obtain ⟨y, _, rfl⟩ := hs.tsupport_extend_zero_subset hj (hs' hx)
    exact (hcont.continuousAt (he.isOpen_range.mem_nhds (mem_range_self y))).mul
      hVc.continuousAt
  have hw₀ (x) : 0 ≤ w x := by
    apply mul_nonneg (hf x)
    by_cases hx : x ∈ tsupport V
    · obtain ⟨y, _, rfl⟩ := hs.tsupport_extend_zero_subset hj hx
      rw [show V (j y) = v y from congrFun hV y]
      exact sq_nonneg _
    · exact (image_eq_zero_of_notMem_tsupport hx).ge
  have hm : (∫ x, z x ^ 2 ∂ν) = ∫ y, w y ∂μ := by
    change (∫ x, v x ∂ν) = _
    rw [← hV]
    change (∫ x, V (j x) ∂ν) = _
    rw [← integral_map hj.aemeasurable hVc.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul₀ hmeas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y => by
      change (ENNReal.ofReal (f y)).toReal • V y = f y * V y
      rw [ENNReal.toReal_ofReal (hf y), smul_eq_mul])
  obtain ⟨F, hF, h1, hle⟩ := native_square_density (E := E) μ w hw hw₀ (hm ▸ hX)
  refine ⟨F, hF, h1, fun x => ?_⟩
  rw [hm, show z x ^ 2 = V (j x) from (congrFun hV x).symm]
  exact hle (j x)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_square_reference))

end DifferentialGeometry.PDE.RicciFlow
end
