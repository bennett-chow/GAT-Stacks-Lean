/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Spatial cutoff localization on the original time slab -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A spatial cutoff supported inside the original domain gives a smooth
extension on the same time slab, including its original endpoints. -/
theorem contMDiffOn_spatial_cutoff_mul {T : Set ℝ} {U : Set M} (hU : IsOpen U)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχU : tsupport χ ⊆ U)
    {u : ℝ × M → ℝ} (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u (T ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z => χ z.2 * u z) (T ×ˢ univ) := by
  intro z hz
  by_cases hx : z.2 ∈ tsupport χ
  · have hnear : T ×ˢ U ∈ 𝓝[T ×ˢ univ] z := by
      have hUn : ∀ᶠ w : ℝ × M in 𝓝 z, w.2 ∈ U :=
        (continuous_snd.tendsto z).eventually (hU.mem_nhds (hχU hx))
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds hUn] with w hw hwu
      exact ⟨hw.1, hwu⟩
    exact (hχ.comp contMDiff_snd).contMDiffAt.contMDiffWithinAt.mul
      ((hu z ⟨hz.1, hχU hx⟩).mono_of_mem_nhdsWithin hnear)
  · have heq : (fun w : ℝ × M => χ w.2 * u w) =ᶠ[𝓝 z] 0 := by
      have hn := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto (continuous_snd.tendsto z)
      filter_upwards [hn] with w hw
      simp only [Function.comp_apply, Pi.zero_apply] at hw ⊢
      rw [hw, zero_mul]
    exact contMDiffWithinAt_const.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds heq) heq.eq_of_nhds

/-- The same spatial localization preserves continuity on any time domain. -/
theorem continuousOn_spatial_cutoff_mul {T : Set ℝ} {U : Set M} (hU : IsOpen U)
    {χ : M → ℝ} (hχ : Continuous χ) (hχU : tsupport χ ⊆ U)
    {u : ℝ × M → ℝ} (hu : ContinuousOn u (T ×ˢ U)) :
    ContinuousOn (fun z => χ z.2 * u z) (T ×ˢ univ) := by
  intro z hz
  by_cases hx : z.2 ∈ tsupport χ
  · have hnear : T ×ˢ U ∈ 𝓝[T ×ˢ univ] z := by
      have hUn : ∀ᶠ w : ℝ × M in 𝓝 z, w.2 ∈ U :=
        (continuous_snd.tendsto z).eventually (hU.mem_nhds (hχU hx))
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds hUn] with w hw hwu
      exact ⟨hw.1, hwu⟩
    exact (hχ.comp continuous_snd).continuousWithinAt.mul
      ((hu z ⟨hz.1, hχU hx⟩).mono_of_mem_nhdsWithin hnear)
  · have heq : (fun w : ℝ × M => χ w.2 * u w) =ᶠ[𝓝 z] 0 := by
      have hn := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto (continuous_snd.tendsto z)
      filter_upwards [hn] with w hw
      simp only [Function.comp_apply, Pi.zero_apply] at hw ⊢
      rw [hw, zero_mul]
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds heq) heq.eq_of_nhds

/-- A spatial cutoff also extends the actual time derivative. -/
theorem hasDerivAt_spatial_cutoff_mul {U : Set M} {χ : M → ℝ}
    (hχU : tsupport χ ⊆ U) (u du : ℝ → M → ℝ) (t : ℝ)
    (hd : ∀ x ∈ U, HasDerivAt (fun s => u s x) (du t x) t) (x : M) :
    HasDerivAt (fun s => χ x * u s x) (χ x * du t x) t := by
  by_cases hx : x ∈ tsupport χ
  · exact (hd x (hχU hx)).const_mul (χ x)
  · have hz := image_eq_zero_of_notMem_tsupport hx
    simpa only [hz, zero_mul] using (hasDerivAt_const t (0 : ℝ))

/-- Local nonnegative data and its actual time derivative admit a spatially
localized extension with exactly the same germs on the compact cylinder.
No extension past the original time endpoints is used. -/
theorem exists_nonnegative_local_cylinder_extension [T2Space M] [SigmaCompactSpace M]
    {a b : ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ U))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ U))
    (hd : ∀ t ∈ Ioo a b, ∀ x ∈ U, HasDerivAt (fun s => u s x) (du t x) t)
    (hu0 : ∀ t ∈ Icc a b, ∀ x ∈ U, 0 ≤ u t x) :
    ∃ v dv : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry v) (Icc a b ×ˢ univ) ∧
      ContinuousOn (Function.uncurry dv) (Ioo a b ×ˢ univ) ∧
      (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (dv t x) t) ∧
      (∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x) ∧
      (∀ t, ∀ x ∈ K, v t =ᶠ[𝓝 x] u t) ∧
      (∀ t, ∀ x ∈ K, dv t x = du t x) := by
  obtain ⟨χ, hχ, _hc, hone, hs, hrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK hU hKU
  refine ⟨fun t x => χ x * u t x, fun t x => χ x * du t x,
    contMDiffOn_spatial_cutoff_mul hU hχ hs hu,
    continuousOn_spatial_cutoff_mul hU hχ.continuous hs hdu,
    fun t ht x => hasDerivAt_spatial_cutoff_mul hs u du t (hd t ht) x, ?_, ?_, ?_⟩
  · intro t ht x
    by_cases hx : x ∈ U
    · exact mul_nonneg (hrange (mem_range_self x)).1 (hu0 t ht x hx)
    · have hn : x ∉ tsupport χ := fun h => hx (hs h)
      change 0 ≤ χ x * u t x
      rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]
  · intro t x hx
    have he := hone.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [he] with y hy
    simp only [Pi.one_apply] at hy
    rw [hy, one_mul]
  · intro t x hx
    have he := (hone.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
    simp only [Pi.one_apply] at he
    change χ x * du t x = du t x
    rw [he, one_mul]

end RicciFlow.Analysis.Parabolic
