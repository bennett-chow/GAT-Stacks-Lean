import IndexTheory.Index.ActualNativePhysicalBuffer4
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeCommonPatch4
open Bundle Set Filter DifferentialGeometry
open Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- The genuine inverse native chart is continuous on its actual Euclidean
chart target; no continuity of its total extension outside that target is used. -/
theorem inverseNative_continuousOn (a : M) :
    ContinuousOn (fun y : EuStd => (extChartAt I a).symm (toEuclidean.symm y))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a) := by
  intro y hy
  obtain ⟨z,hz,hzy⟩ := hy
  have hy' : toEuclidean.symm y ∈ (extChartAt I a).target := by
    simpa only [←hzy,ContinuousLinearEquiv.symm_apply_apply] using hz
  exact (((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hy')).continuousAt.comp
      toEuclidean.symm.continuous.continuousAt).continuousWithinAt

/-- A native cutoff with an actual plateau around any compact native test
support, contained in the actual chart and an arbitrary genuine open frame patch. -/
theorem exists_native_common_patch_cutoff
    (a : M) (S : Set M) (hS : IsOpen S) {K : Set EuStd} (hK : IsCompact K)
    (hKa : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hKS : ∀ y ∈ K, (extChartAt I a).symm (toEuclidean.symm y) ∈ S) :
    ∃ χ : EuStd → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a ∧
      (∀ y ∈ tsupport χ, (extChartAt I a).symm (toEuclidean.symm y) ∈ S) ∧
      (∀ᶠ y in 𝓝ˢ K, χ y=1) ∧ (∀ y, χ y ∈ Icc 0 1) := by
  let Ω := DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a ∩
    (fun y : EuStd => (extChartAt I a).symm (toEuclidean.symm y)) ⁻¹' S
  have hΩ : IsOpen Ω := (inverseNative_continuousOn a).isOpen_inter_preimage
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) a) hS
  have hKΩ : K ⊆ Ω := fun y hy => ⟨hKa hy,hKS y hy⟩
  obtain ⟨δ,χ,hδ,_,hχ,hχc,hr,hχone,hχΩ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood hK hΩ hKΩ
  refine ⟨χ,hχ,hχc,fun y hy => (hχΩ hy).1,fun y hy => (hχΩ hy).2,?_,fun y => hr ⟨y,rfl⟩⟩
  have hc : ∀ᶠ y in 𝓝ˢ K, y ∈ Metric.cthickening δ K := Metric.cthickening_mem_nhdsSet K hδ
  filter_upwards [hc] with y hy
  exact hχone y hy

/-- A proved plateau forces the actual cutoff derivative to vanish at every
point of the compact test support, ready to remove the genuine dchi commutators. -/
theorem fderiv_zero_on_plateau {K : Set EuStd} {χ : EuStd → ℝ}
    (hχone : ∀ᶠ y in 𝓝ˢ K, χ y=1) (y : EuStd) (hy : y ∈ K) :
    fderiv ℝ χ y = 0 := by
  have he : χ =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) := hχone.filter_mono (nhds_le_nhdsSet hy)
  rw [he.fderiv_eq]
  exact fderiv_const_apply 1
end IndexTheory.Index.ActualNativeCommonPatch4
#print axioms IndexTheory.Index.ActualNativeCommonPatch4.exists_native_common_patch_cutoff
#lint- only unusedArguments simpNF synTaut
