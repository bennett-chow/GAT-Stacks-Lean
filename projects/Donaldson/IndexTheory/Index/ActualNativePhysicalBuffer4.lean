import IndexTheory.Index.ActualPhysicalNativeL24
import IndexTheory.Index.HermitianSectionNestedCutoff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativePhysicalBuffer4
open Bundle Set Filter DifferentialGeometry
open Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- A genuine physical bundle-chart cutoff is constructed from compact native
support in the common chart. No original defining cutoff is presumed to be
subordinate to this independent physical bundle cover. -/
theorem exists_actual_native_physical_buffer
    (a b : M) {χ : EuStd → ℝ} (hχc : HasCompactSupport χ)
    (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hχb : ∀ y ∈ tsupport χ,
      (extChartAt I a).symm (toEuclidean.symm y) ∈ (trivializationAt F V b).baseSet) :
    ∃ ρ : C^∞⟮I,M;ℝ⟯,
      tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source ∧
      tsupport (ρ : M → ℝ) ⊆ (trivializationAt F V b).baseSet ∧
      (∀ y ∈ tsupport χ, ρ ((extChartAt I a).symm (toEuclidean.symm y))=1) ∧
      ∀ x, ρ x ∈ Icc 0 1 := by
  let K₀ : Set R4 := toEuclidean.symm '' tsupport χ
  have hK₀ : IsCompact K₀ := hχc.isCompact.image toEuclidean.symm.continuous
  have hK₀a : K₀ ⊆ (extChartAt I a).target := by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨w,hw,hwy⟩ := hχa hy
    simpa only [←hwy,ContinuousLinearEquiv.symm_apply_apply] using hw
  let K : Set M := (extChartAt I a).symm '' K₀
  have hK : IsCompact K := hK₀.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).continuousOn.mono hK₀a)
  have hKa : K ⊆ (chartAt H a).source := by
    rintro x ⟨z,hz,rfl⟩
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hK₀a hz)
  have hKb : K ⊆ (trivializationAt F V b).baseSet := by
    rintro x ⟨z,⟨y,hy,rfl⟩,rfl⟩
    exact hχb y hy
  obtain ⟨ρ,hρ,_,hs,he,hr⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I hK
    ((chartAt H a).open_source.inter (trivializationAt F V b).open_baseSet)
    (subset_inter hKa hKb)
  refine ⟨⟨ρ,hρ⟩,fun x hx => (hs hx).1,fun x hx => (hs hx).2,?_,hr⟩
  intro y hy
  exact he.self_of_nhdsSet _ ⟨toEuclidean.symm y,⟨y,hy,rfl⟩,rfl⟩
end IndexTheory.Index.ActualNativePhysicalBuffer4
#print axioms IndexTheory.Index.ActualNativePhysicalBuffer4.exists_actual_native_physical_buffer
#lint- only unusedArguments simpNF synTaut
