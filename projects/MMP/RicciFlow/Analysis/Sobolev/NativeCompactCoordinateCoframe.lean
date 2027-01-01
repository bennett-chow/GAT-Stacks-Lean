/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartGradient
import RicciFlow.Analysis.Sobolev.NativeScalarChartGreen

/-! # Compact coordinate gradients for actual vector reconstruction -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual compact coordinate functions whose gradients recover every tangent vector. -/
def nativeCompactCoordinateCoframeContract (q : SmoothRiemannianMetric I M)
    (α : M) (O O₀ : Set Eucl) : Prop :=
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  ∃ η : Eucl → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ O ∧
    (∀ y ∈ closure O₀, ∀ᶠ z in 𝓝 y, η z = 1) ∧
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    (∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) ∧ HasCompactSupport (ξ i) ∧
      tsupport (ξ i) ⊆ (chartAt H α).source) ∧
    (∀ y ∈ O₀, ∀ i, ξ i (κ y) = y i) ∧
    (∀ y ∈ O₀, ∀ i j,
      q.inner (κ y) (gradFun q (ξ i) (κ y)) (chartBasisVecFiber (I := I) α j (κ y)) =
        if i = j then 1 else 0) ∧
    ∀ y ∈ O₀, ∀ v : TangentSpace I (κ y),
      v = ∑ i, q.inner (κ y) (gradFun q (ξ i) (κ y)) v •
        chartBasisVecFiber (I := I) α i (κ y)

open private raw_partial_pairing from RicciFlow.Analysis.Sobolev.ScalarChartGradient
open private chartPullback_support from RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

omit [SigmaCompactSpace M] in
/-- Compact coordinate cutoffs produce the actual dual gradient family on the chosen inner chart. -/
theorem native_compact_coordinate_coframe (q : SmoothRiemannianMetric I M) (α : M)
    {O O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) (hO₀O : closure O₀ ⊆ O) :
    nativeCompactCoordinateCoframeContract q α O O₀ := by
  classical
  unfold nativeCompactCoordinateCoframeContract
  intro κ
  have hK : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  obtain ⟨δ, η, hδ, _hδO, hη, hηc, _hηrange, hηone, hηs⟩ :=
    Euclidean.exists_smooth_cutoff_with_neighborhood hK hO hO₀O
  have hnear (y : Eucl) (hy : y ∈ closure O₀) : ∀ᶠ z in 𝓝 y, η z = 1 := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening hδ (closure O₀) hy)] with z hz
    exact hηone z (Metric.thickening_subset_cthickening δ (closure O₀) hz)
  refine ⟨η, hη, hηc, hηs, hnear, ?_⟩
  intro ξ
  let e : Fin (Module.finrank ℝ E) → Eucl →L[ℝ] ℝ :=
    fun i => PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ) i
  let ψ := fun i (y : Eucl) => η y * y i
  have hψ (i) : ContDiff ℝ ∞ (ψ i) := hη.mul (e i).contDiff
  have hψc (i) : HasCompactSupport (ψ i) := hηc.mul_right
  have hψs (i) : tsupport (ψ i) ⊆ Chart.chartTargetEuclid (I := I) α :=
    (tsupport_mul_subset_left (f := η) (g := fun y : Eucl => y i)).trans
      (hηs.trans (subset_closure.trans hOs))
  have hξ (i) : ContMDiff I 𝓘(ℝ) ∞ (ξ i) :=
    Chart.chartPullback_contMDiff α (hψ i) (hψc i) (hψs i)
  have hyt {y : Eucl} (hy : y ∈ O₀) : y ∈ Chart.chartTargetEuclid (I := I) α :=
    hOs (subset_closure (hO₀O (subset_closure hy)))
  have hpushed (i) : Chart.chartPushedRaw I α (ξ i) = ψ i :=
    Chart.chartPushedRaw_chartPullback α (hψs i)
  have hlocal (i) {y : Eucl} (hy : y ∈ O₀) : ψ i =ᶠ[𝓝 y] (e i) := by
    filter_upwards [hnear y (subset_closure hy)] with z hz
    change η z * z i = z i
    rw [hz, one_mul]
  have hpair {y : Eucl} (hy : y ∈ O₀) (i j) :
      q.inner (κ y) (gradFun q (ξ i) (κ y)) (chartBasisVecFiber (I := I) α j (κ y)) =
        if i = j then 1 else 0 := by
    rw [← raw_partial_pairing q α (hξ i) j (hyt hy), hpushed i,
      (hlocal i hy).fderiv_eq, (e i).fderiv]
    simp [e, PiLp.proj_apply]
  refine ⟨?_, ?_, fun y hy i j => hpair hy i j, ?_⟩
  · intro i
    exact ⟨hξ i, chartPullback_support α (hψc i) (hψs i)⟩
  · intro y hy i
    have he := congrFun (hpushed i) y
    rw [Chart.chartPushedRaw_apply_of_mem α (ξ i) (hyt hy)] at he
    exact he.trans (by
      change η y * y i = y i
      rw [hηone y (Metric.self_subset_cthickening (closure O₀) (subset_closure hy)), one_mul])
  · intro y hy v
    have hx : κ y ∈ (chartAt H α).source :=
      Chart.symm_toEuclidean_symm_mem_chartAtSource α (hyt hy)
    let B := chartBasisFamily (I := I) α hx
    have hb (i) : B i = chartBasisVecFiber (I := I) α i (κ y) :=
      chartBasisFamily_apply α hx i
    have hc (i) : q.inner (κ y) (gradFun q (ξ i) (κ y)) v = B.repr v i := by
      have he := congrArg (fun w => q.inner (κ y) (gradFun q (ξ i) (κ y)) w) (B.sum_repr v)
      simp only [map_sum, map_smul, smul_eq_mul, hb, hpair hy] at he
      simpa using he.symm
    simp_rw [hc, ← hb]
    exact (B.sum_repr v).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
