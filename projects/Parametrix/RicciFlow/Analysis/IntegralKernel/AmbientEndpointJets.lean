/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.CausalCoordinateJets
import RicciFlow.Analysis.IntegralKernel.TimeSlabCarrier

/-! # Actual endpoint coordinate jets of an ambient finite-smooth kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual inverse spatial chart with the original time coordinate. -/
def spacetimeChartPoint (c : M) (u : ℝ × E) : ℝ × M :=
  (u.1, (extChartAt I c).symm u.2)

omit [I.Boundaryless] in
/-- The actual spacetime chart is finite smooth on its original open domain. -/
theorem contMDiffOn_spacetimeChartPoint (c : M) (O : Set ℝ) (m : ℕ) :
    ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) m (spacetimeChartPoint (I := I) c)
      (O ×ˢ (extChartAt I c).target) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm c).comp contMDiffOn_snd
    (fun _ h => h.2))

/-- Ambient finite joint regularity supplies the actual later-endpoint
coordinate slices and jointly continuous jets over the compact time carrier.
The derivative order is not enlarged. -/
theorem ambient_kernel_later_coordinate_jets
    {O : Set ℝ} (hO : IsOpen O) {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (c : M) {A B : ℝ} (hAB : Icc A B ⊆ O) :
    (∀ z : Icc A B × M, ContDiffOn ℝ m
      (fun u => R (spacetimeChartPoint (I := I) c u) (timeSlabEmbedding A B z))
        (O ×ˢ (extChartAt I c).target)) ∧
    ∀ k ≤ m, ContinuousOn
      (fun w : (ℝ × E) × (Icc A B × M) => iteratedFDeriv ℝ k
        (fun u => R (spacetimeChartPoint (I := I) c u) (timeSlabEmbedding A B w.2)) w.1)
      ((O ×ˢ (extChartAt I c).target) ×ˢ univ) := by
  let U := O ×ˢ (extChartAt I c).target
  have hU : IsOpen U := hO.prod (isOpen_extChartAt_target c)
  let f (w : (ℝ × E) × (ℝ × M)) := R (spacetimeChartPoint (I := I) c w.1) w.2
  have hf : ContMDiffOn (𝓘(ℝ, ℝ × E).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      f (U ×ˢ (O ×ˢ univ)) := by
    apply hR.comp
      (((contMDiffOn_spacetimeChartPoint c O m).comp contMDiffOn_fst
        (fun _ h => h.1)).prodMk contMDiffOn_snd)
    exact fun _ h => ⟨⟨h.1.1, mem_univ _⟩, h.2⟩
  have hι : Continuous (timeSlabEmbedding (M := M) A B) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨?_, ?_⟩
  · intro z
    exact (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ h => ⟨h, hAB z.1.property, mem_univ _⟩)).contDiffOn
  · intro k hk
    have hj := (hf.iteratedFDeriv_fst_fin hU (hO.prod isOpen_univ) k 0 (by omega)).continuousOn
    exact hj.comp (continuous_fst.prodMk (hι.comp continuous_snd)).continuousOn
      (fun w hw => ⟨hw.1, hAB w.2.1.property, mem_univ _⟩)

/-- The earlier-endpoint version uses the same original ambient finite
regularity and the same compact time carrier. -/
theorem ambient_kernel_earlier_coordinate_jets
    {O : Set ℝ} (hO : IsOpen O) {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (c : M) {A B : ℝ} (hAB : Icc A B ⊆ O) :
    (∀ z : Icc A B × M, ContDiffOn ℝ m
      (fun u => R (timeSlabEmbedding A B z) (spacetimeChartPoint (I := I) c u))
        (O ×ˢ (extChartAt I c).target)) ∧
    ∀ k ≤ m, ContinuousOn
      (fun w : (ℝ × E) × (Icc A B × M) => iteratedFDeriv ℝ k
        (fun u => R (timeSlabEmbedding A B w.2) (spacetimeChartPoint (I := I) c u)) w.1)
      ((O ×ˢ (extChartAt I c).target) ×ˢ univ) := by
  have hs : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (fun w : (ℝ × M) × (ℝ × M) => R w.2 w.1) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)) :=
    hR.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn (fun _ h => ⟨h.2, h.1⟩)
  exact ambient_kernel_later_coordinate_jets (I := I) (R := fun x y => R y x) hO hs c hAB

end MeasureTheory
