/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.CompactLipschitzProduct
import CheegerColdingNaber.Geometry.Manifold.LocalCutoffCorrection

/-! Actual compact Lipschitz correction of a locally smooth function. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- The actual cutoff difference is compact and intrinsically Lipschitz, even
when the target is merely Lipschitz and the old function is only locally smooth. -/
theorem cutoff_correction_lipschitz
    (g : SmoothRiemannianMetric I M) {f h χ : M → ℝ} {U K : Set M} {L : ℝ≥0}
    (hU : IsOpen U)
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hχK : EqOn χ (fun _ => 1) K) :
    (∃ C : ℝ≥0, ∀ x y,
      edist (χ x * (f x - h x)) (χ y * (f y - h y)) ≤
        (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
    HasCompactSupport (fun x => χ x * (f x - h x)) ∧
    tsupport (fun x => χ x * (f x - h x)) ⊆ U ∧
    EqOn (fun x => h x + χ x * (f x - h x)) f K ∧
    EqOn (fun x => h x + χ x * (f x - h x)) h (tsupport χ)ᶜ := by
  have hs : tsupport (fun x => χ x * (f x - h x)) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  refine ⟨?_, hχc.mul_right, hs.trans hχU, ?_, ?_⟩
  · have hχh : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => χ x * h x) := by
      apply contMDiff_of_tsupport
      intro x hx
      exact hχ.contMDiffAt.mul
        (hh.contMDiffAt (hU.mem_nhds (hχU (tsupport_mul_subset_left hx))))
    obtain ⟨C, hC, _⟩ := exists_intrinsic_lipschitz_compact_mul g hχ hχc hf
    obtain ⟨D, _, hD⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
      g (hχh.of_le (by simp)) hχc.mul_right
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    let : RegularSpace M := inferInstance
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    have hCF : LipschitzWith C (fun x => χ x * f x) := hC
    have hDF : LipschitzWith D (fun x => χ x * h x) := hD
    refine ⟨C + D, ?_⟩
    have hsub : LipschitzWith (C + D) (fun x => χ x * (f x - h x)) := by
      simpa only [mul_sub] using hCF.sub hDF
    exact hsub
  · intro x hx
    change h x + χ x * (f x - h x) = f x
    rw [hχK hx, one_mul, add_sub_cancel]
  · intro x hx
    change h x + χ x * (f x - h x) = h x
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, add_zero]
end DifferentialGeometry
