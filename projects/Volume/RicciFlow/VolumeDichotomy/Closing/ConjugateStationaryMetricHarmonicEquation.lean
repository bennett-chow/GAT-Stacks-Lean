/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricHarmonicRemoval
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # The actual harmonic equation at every point of the smooth extension -/

noncomputable section
open Set Filter Manifold MeasureTheory Metric DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "IM" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold IM ∞ M] [T2Space M]

/-- Local smoothness on the genuine chart target suffices for continuity of
the literal intrinsic Laplacian evaluated in those coordinates. -/
theorem metric_coordinate_laplacian_continuousOn
    (g : SmoothRiemannianMetric IM M) (α : M) {O : Set V} (op : IsOpen O)
    (inside : O ⊆ (extChartAt IM α).target) {v : V → ℝ}
    (smooth : ContDiffOn ℝ ∞ v O) :
    ContinuousOn (fun y => laplacian (LeviCivita g) g
      (v ∘ extChartAt IM α) ((extChartAt IM α).symm y)) O := by
  let D := (extChartAt IM α).source ∩ (extChartAt IM α) ⁻¹' O
  have od : IsOpen D := (continuousOn_extChartAt (I := IM) α).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := IM) α) op
  have sd : ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ (v ∘ extChartAt IM α) D :=
    smooth.contMDiffOn.comp ((contMDiffOn_extChartAt (I := IM) (x := α)).mono
      (fun x hx => by simpa only [extChartAt_source] using hx.1)) inter_subset_right
  have maps : MapsTo (extChartAt IM α).symm O D := by
    intro y hy
    exact ⟨(extChartAt IM α).map_target (inside hy),
      by
        change extChartAt IM α ((extChartAt IM α).symm y) ∈ O
        rw [(extChartAt IM α).right_inv (inside hy)]
        exact hy⟩
  exact (contMDiffOn_laplacian_leviCivita g od sd).continuousOn.comp
    ((continuousOn_extChartAt_symm (I := IM) α).mono inside) maps

/-- Harmonicity holds even at the deleted points of a smooth representative.
The original equation is transported only on genuine regular germs, then
extended by density and continuity of the actual metric Laplacian. -/
theorem metric_harmonic_on_smooth_extension
    (g : SmoothRiemannianMetric IM M) (α : M)
    {O S : Set V} (op : IsOpen O) (closedS : IsClosed S) (dense : Dense Sᶜ)
    (inside : O ⊆ (extChartAt IM α).target) {u v : V → ℝ}
    (su : ContDiffOn ℝ ∞ u (O \ S)) (sv : ContDiffOn ℝ ∞ v O)
    (equal : EqOn u v (O \ S))
    (harmonic : ∀ y ∈ O \ S, laplacian (LeviCivita g) g
      (u ∘ extChartAt IM α) ((extChartAt IM α).symm y) = 0) :
    ∀ y ∈ O, laplacian (LeviCivita g) g
      (v ∘ extChartAt IM α) ((extChartAt IM α).symm y) = 0 := by
  have off : EqOn (fun y => laplacian (LeviCivita g) g
      (v ∘ extChartAt IM α) ((extChartAt IM α).symm y)) (fun _ => 0) (O \ S) := by
    intro y hy
    let x := (extChartAt IM α).symm y
    have target := inside hy.1
    have source : x ∈ (chartAt V α).source := by
      simpa only [extChartAt_source] using (extChartAt IM α).map_target target
    have value : extChartAt IM α x = y := (extChartAt IM α).right_inv target
    have coord : ContMDiffAt IM IM ∞ (extChartAt IM α) x := contMDiffAt_extChartAt' source
    have us : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ (u ∘ extChartAt IM α) x := by
      apply ContMDiffAt.comp x _ coord
      rw [value]
      exact (su.contDiffAt ((op.sdiff closedS).mem_nhds hy)).contMDiffAt
    have vs : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ (v ∘ extChartAt IM α) x := by
      apply ContMDiffAt.comp x _ coord
      rw [value]
      exact (sv.contDiffAt (op.mem_nhds hy.1)).contMDiffAt
    have tend : Tendsto (extChartAt IM α) (𝓝 x) (𝓝 y) := by
      have hc : Tendsto (extChartAt IM α) (𝓝 x) (𝓝 (extChartAt IM α x)) :=
        coord.continuousAt
      rwa [value] at hc
    have germ : (u ∘ extChartAt IM α) =ᶠ[𝓝 x] (v ∘ extChartAt IM α) := by
      filter_upwards [tend.eventually ((op.sdiff closedS).mem_nhds hy)] with z hz
      exact equal hz
    change laplacian (LeviCivita g) g (v ∘ extChartAt IM α) x = 0
    rw [← laplacian_congr_of_eventuallyEq (LeviCivita g) g us vs germ]
    exact harmonic y hy
  exact off.of_subset_closure (metric_coordinate_laplacian_continuousOn g α op inside sv)
    continuousOn_const sdiff_subset
    (by simpa only [Set.sdiff_eq] using dense.open_subset_closure_inter op)

/-- The smooth representative furnished by cubic removal is genuinely
metric harmonic at every point, including the former deleted set. -/
theorem exists_smooth_harmonic_extension_of_bounded_metric_harmonic_and_cubic_tubes
    (g : SmoothRiemannianMetric IM M) (α : M)
    {O S : Set V} (op : IsOpen O) (closedS : IsClosed S)
    (inside : O ⊆ (extChartAt IM α).target) {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {u : V → ℝ} (meas : Measurable u)
    (bounded : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ x ∈ K, ‖u x‖ ≤ B)
    (smooth : ContDiffOn ℝ ∞ u (O \ S))
    (harmonic : ∀ y ∈ O \ S, laplacian (LeviCivita g) g
      (u ∘ extChartAt IM α) ((extChartAt IM α).symm y) = 0)
    {p : V} (hp : p ∈ O) :
    ∃ (U : Set V) (v : V → ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ContDiffOn ℝ ∞ v U ∧ EqOn u v (U \ S) ∧
      ∀ y ∈ U, laplacian (LeviCivita g) g
        (v ∘ extChartAt IM α) ((extChartAt IM α).symm y) = 0 := by
  obtain ⟨U, v, ou, pu, sub, sv, eq⟩ :=
    exists_smooth_extension_of_bounded_metric_harmonic_and_cubic_tubes
      g α op closedS inside hR tube meas bounded smooth harmonic hp
  have dense : Dense Sᶜ := by
    simpa only [closedS.closure_eq] using dense_compl_closure_of_cubic_tubes hR tube
  refine ⟨U, v, ou, pu, sub, sv, eq, ?_⟩
  exact metric_harmonic_on_smooth_extension g α ou closedS dense (sub.trans inside)
    (smooth.mono (sdiff_subset_sdiff_left sub)) sv eq
    (fun y hy => harmonic y ⟨sub hy.1, hy.2⟩)

end RicciFlow.VolumeDichotomy.Closing
