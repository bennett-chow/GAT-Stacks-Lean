/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart

/-! # Compact fields for the actual coordinate frame -/
noncomputable section
open Bundle Manifold Set Filter
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Compact sections realize the original coordinate frame with its local germs. -/
def compactChartFrameContract (α : M) (η : Eucl → ℝ) : Prop :=
  let χ := Analysis.Sobolev.Chart.chartPullback I α η
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  ∃ V : Fin (Module.finrank ℝ E) →
      compactlySupportedSmoothTangentSections (I := I) (M := M),
    (∀ i x, (V i).val x = χ x • chartBasisVecFiber (I := I) α i x) ∧
    (∀ i, tsupport ((V i).val : ∀ x, TangentSpace I x) ⊆ tsupport χ) ∧
    (∀ y ∈ Analysis.Sobolev.Chart.chartTargetEuclid (I := I) α, ∀ i,
      (V i).val (κ y) = η y • chartBasisVecFiber (I := I) α i (κ y)) ∧
    ∀ y ∈ Analysis.Sobolev.Chart.chartTargetEuclid (I := I) α,
      (∀ᶠ z in 𝓝 y, η z = 1) → ∀ i,
        ∀ᶠ x in 𝓝 (κ y), (V i).val x = chartBasisVecFiber (I := I) α i x

omit [IsManifold I ∞ M] [I.Boundaryless] in
private lemma pullback_support (α : M) {η : Eucl → ℝ} (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Analysis.Sobolev.Chart.chartTargetEuclid (I := I) α) :
    HasCompactSupport (Analysis.Sobolev.Chart.chartPullback I α η) ∧
      tsupport (Analysis.Sobolev.Chart.chartPullback I α η) ⊆ (chartAt H α).source := by
  let e := toEuclidean (E := E)
  have ht : e.symm '' tsupport η ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    have hh := hs hz
    rwa [Analysis.Sobolev.Chart.chartTargetEuclid_eq_preimage_symm] at hh
  have hk := (hc.image e.symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hsup := Analysis.Sobolev.Chart.tsupport_chartPullback_subset (I := I) α hc hs
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hsup, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hsup hx
  simpa only [extChartAt_source] using (extChartAt I α).map_target (ht hy)

omit [I.Boundaryless] in
/-- A smooth compact chart cutoff produces the actual coordinate frame and its local germs. -/
theorem compact_chart_frame (α : M) (η : Eucl → ℝ)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Analysis.Sobolev.Chart.chartTargetEuclid (I := I) α) :
    compactChartFrameContract (I := I) α η := by
  classical
  let χ := Analysis.Sobolev.Chart.chartPullback I α η
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    Analysis.Sobolev.Chart.chartPullback_contMDiff α hη hc hs
  obtain ⟨hχc, hχs⟩ := pullback_support α hc hs
  let Y : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun i => ⟨fun x => χ x • chartBasisVecFiber (I := I) α i x,
      hχ.contMDiffOn.smul_section_of_tsupport (chartAt H α).open_source hχs
        (chartBasisVec_contMDiffOn (I := I) α i)⟩
  have hY (i) : tsupport ((Y i) : ∀ x, TangentSpace I x) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hn
    apply hx
    change χ x • chartBasisVecFiber (I := I) α i x = 0
    rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]
  let V : Fin (Module.finrank ℝ E) →
      compactlySupportedSmoothTangentSections (I := I) (M := M) := fun i =>
    ⟨Y i, by
      have hv : HasCompactSupport ((Y i) : ∀ x, TangentSpace I x) :=
        hχc.of_isClosed_subset (isClosed_tsupport _) (hY i)
      apply hv.mono
      intro x hx hz
      apply hx
      change tangentSpaceModelContinuousLinearEquiv (I := I) x (Y i x) = 0
      exact (congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        (show Y i x = (0 : TangentSpace I x) from hz)).trans (map_zero _)⟩
  dsimp only [compactChartFrameContract]
  refine ⟨V, fun _ _ => rfl, hY, ?_, ?_⟩
  · intro y hy i
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rwa [Analysis.Sobolev.Chart.chartTargetEuclid_eq_preimage_symm] at hy
    have hxs := Analysis.Sobolev.Chart.symm_toEuclidean_symm_mem_chartAtSource α hy
    change χ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) •
      chartBasisVecFiber (I := I) α i
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = _
    dsimp only [χ]
    rw [Analysis.Sobolev.Chart.chartPullback_apply_of_mem α η hxs,
      (extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
  · intro y hy hone i
    let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    have hxs := Analysis.Sobolev.Chart.symm_toEuclidean_symm_mem_chartAtSource α hy
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rwa [Analysis.Sobolev.Chart.chartTargetEuclid_eq_preimage_symm] at hy
    have he : toEuclidean (extChartAt I α x) = y := by
      dsimp only [x]
      rw [(extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
    have ht : Tendsto (fun z : M => toEuclidean (extChartAt I α z)) (𝓝 x) (𝓝 y) := by
      rw [← he]
      exact (toEuclidean (E := E)).continuousAt.comp
        (continuousAt_extChartAt' (I := I) (by simpa only [extChartAt_source] using hxs))
    filter_upwards [(chartAt H α).open_source.mem_nhds hxs, ht.eventually hone] with z hzs hz
    change χ z • chartBasisVecFiber (I := I) α i z = _
    dsimp only [χ]
    rw [Analysis.Sobolev.Chart.chartPullback_apply_of_mem α η hzs, hz, one_smul]

end DifferentialGeometry.Geometry
end
