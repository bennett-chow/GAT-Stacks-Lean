/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SmoothScalarExtension
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Localizing any compact spacetime test inside the common smooth chart -/
noncomputable section
open Set Filter Function DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Use the projection of the full spacetime support. The same spatial
cutoff equals one on every slice of this test throughout the time slab. -/
theorem exists_spatial_cutoff_for_spacetime_test
    {O : Set M} (hO : IsOpen O) {J : Set ℝ} {φ : ℝ → M → ℝ}
    (hc : HasCompactSupport (uncurry φ)) (hs : tsupport (uncurry φ) ⊆ J ×ˢ O) :
    ∃ (K : Set M) (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), IsCompact K ∧ K ⊆ O ∧
      (∀ x ∉ K, χ x = 0) ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      ∀ t x, (t,x) ∈ tsupport (uncurry φ) → χ x = 1 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let P := Prod.snd '' tsupport (uncurry φ)
  have hP : IsCompact P := hc.image continuous_snd
  have hPO : P ⊆ O := by
    rintro x ⟨z,hz,rfl⟩
    exact (hs hz).2
  obtain ⟨K,hK,hPK,hKO⟩ := exists_compact_between hP hO hPO
  obtain ⟨χ,hχ,hzero,hrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, E) hP.isClosed hPK
  exact ⟨K,χ,hK,hKO,hzero,hrange,fun t x hx => hχ.self_of_nhdsSet x ⟨(t,x),hx,rfl⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- On a good time gap the raw coordinate is smooth only in the chart.
The spatially localized saturation is jointly smooth on the whole manifold,
including at points of the chart boundary. -/
theorem regularity_localized_truncation_contMDiffOn
    {O : Set M} (hO : IsOpen O) {K : Set M} (hK : IsClosed K) (hKO : K ⊆ O)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hz : ∀ x ∉ K, χ x = 0) {J : Set ℝ}
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (J ×ˢ O)) (m : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => regularityValueTruncation m (u z.1 z.2)*χ z.2) (J ×ˢ univ) := by
  let v := fun t x => regularityValueTruncation m (u t x)*χ x
  let U : TopologicalSpace.Opens M := ⟨O,hO⟩
  have hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (J ×ˢ O) :=
    ((regularityValueTruncation_contDiff m).contMDiff.comp_contMDiffOn hu).mul
      ((χ.contMDiff.comp contMDiff_snd).contMDiffOn)
  have hzero (t : ℝ) (x : M) (hx : x ∉ K) : v t x = 0 := by simp only [v,hz x hx,mul_zero]
  have he := spatialZeroExtension_contMDiffOn U v hK hKO hv (fun t _ x _ => hzero t x)
  apply he.congr
  rintro ⟨t,x⟩ _
  by_cases hx : x ∈ U
  · exact (spatialZeroExtension_apply U v hx t).symm
  · have hh : x ∉ K := fun h => hx (hKO h)
    simp only [uncurry_apply_pair,spatialZeroExtension,ite_eq_right (show x ∉ U from hx)]
    exact hzero t x hh

end RicciFlow.VolumeDichotomy
