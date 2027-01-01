/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalCutoff

/-! # A common smooth representative of an intrinsic scalar near compact support -/
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smoothness only near a compact set constructs a globally smooth scalar
representative agreeing as a germ on the whole compact set. No supplied
partition, local representatives, or overlap law occurs in the input. -/
theorem exists_smooth_scalar_representative_near_compact {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (a : M → ℝ)
    (ha : ∀ x ∈ Ω, ContMDiffAt I 𝓘(ℝ) ∞ a x) :
    ∃ b : C^∞⟮I, M; ℝ⟯, (b : M → ℝ) =ᶠ[𝓝ˢ K] a := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V,hV,hKV,hVΩ⟩ := hK.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hKΩ)
  obtain ⟨χ,hχone,hχzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    hK.isClosed (hKV.trans hV.subset_interior_closure) (n := (⊤ : ℕ∞))
  let raw := fun y => χ y * a y
  have hr : ContMDiff I 𝓘(ℝ) ∞ raw := by
    intro x
    by_cases hx : x ∈ Ω
    · exact (χ.contMDiff x).mul (ha x hx)
    · have hxc : x ∉ closure V := fun h => hx (hVΩ h)
      have hz : raw =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
        simp only [raw,hχzero y hy,zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq hz
  refine ⟨⟨raw,hr⟩,?_⟩
  filter_upwards [hχone] with y hy
  change χ y * a y = a y
  rw [hy,one_mul]

end RicciFlow.VolumeDichotomy
