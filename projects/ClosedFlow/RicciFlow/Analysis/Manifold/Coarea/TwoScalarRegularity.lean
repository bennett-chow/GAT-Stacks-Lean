/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarGradient

/-! # Successive scalar regularity gives regularity of the original pair

Regularity of the second restriction to the actual regular first level is
enough for surjectivity of the original two-coordinate differential.
-/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual two-coordinate map is a submersion at a point if the first
coordinate is regular and the second is regular on that first level. -/
theorem mfderiv_pair_surjective_of_successive_regular
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x : {x : M // f x = s}) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ)
      (h ∘ Subtype.val) x ≠ 0 →
    Function.Surjective (mfderiv I ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun z => (f z, h z)) x.1) := by
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  dsimp only
  intro hsecond
  let L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
    (Subtype.val : {x : M // f x = s} → M) x
  let df : TangentSpace I x.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x.1
  let dh : TangentSpace I x.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h x.1
  have hι := (contMDiff_regularLevelInclusion hf s hreg).mdifferentiable (by simp) x
  have hcomp := mfderiv_comp x (hh.mdifferentiable (by simp) x.1) hι
  have hex : ∃ w, dh (L w) ≠ 0 := by
    by_contra! hn
    apply hsecond
    rw [hcomp]
    ext w
    exact hn w
  obtain ⟨w, hw⟩ := hex
  have hdfw : df (L w) = 0 := by
    have hr := mfderiv_regularLevelInclusion_range hf s hreg x
    have hm : L w ∈ LinearMap.range L.toLinearMap := ⟨w, rfl⟩
    rw [hr] at hm
    exact hm
  have hdf : df.toLinearMap ≠ 0 := by
    intro hz
    exact hreg x.1 x.2 (ContinuousLinearMap.coe_injective hz)
  have hsurj := LinearMap.range_eq_top.mp (Module.Dual.range_eq_top_of_ne_zero hdf)
  intro ab
  obtain ⟨v, hv⟩ := hsurj ab.1
  refine ⟨v + ((ab.2 - dh v) / dh (L w)) • L w, ?_⟩
  rw [mfderiv_prodMk (hf.mdifferentiable (by simp) x.1)
    (hh.mdifferentiable (by simp) x.1)]
  apply Prod.ext
  · change df (v + ((ab.2 - dh v) / dh (L w)) • L w) = ab.1
    simp only [map_add, map_smul, smul_eq_mul, hdfw, mul_zero, add_zero]
    exact hv
  · change dh (v + ((ab.2 - dh v) / dh (L w)) • L w) = ab.2
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp [hw]
    ring

end RicciFlow.Analysis.Manifold.Coarea
