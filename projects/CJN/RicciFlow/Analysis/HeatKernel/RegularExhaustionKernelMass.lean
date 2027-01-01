/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionSubMarkov
import RicciFlow.Analysis.HeatKernel.RegularExhaustionSmoothKernel

/-!
# The canonical heat kernel has mass at most one

The upper bound for heat evolution of finite-volume indicators and the exact L2
kernel representation control mass on finite-volume sets. Compact exhaustion
gives the global bound. No completeness, Ricci bound, or mass conservation is
assumed or concluded.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)

theorem regularExhaustionHeatKernel_set_mass_le_one
    (t : ℝ) (ht : 0 < t) (x : M) {s : Set M} (hs : MeasurableSet s)
    (hfinite : riemannianVolumeMeasure I M g s ≠ ⊤) :
    (∫⁻ y in s, ENNReal.ofReal (regularExhaustionHeatKernel I g t ht (x, y))
      ∂riemannianVolumeMeasure I M g) ≤ 1 := by
  let μ := riemannianVolumeMeasure I M g
  let K : M → ℝ := fun y => regularExhaustionHeatKernel I g t ht (x, y)
  have hK : MemLp K 2 μ :=
    (memLp_congr_ae (regularExhaustionHeatKernel_ae_row I g t ht x)).mpr (Lp.memLp _)
  have hK0 (y : M) : 0 ≤ K y := regularExhaustionHeatKernel_nonneg I g t ht x y
  have hχ : MemLp (s.indicator (fun _ : M => (1 : ℝ))) 2 μ :=
    memLp_indicator_const 2 hs 1 (Or.inr hfinite)
  let F := hχ.toLp (s.indicator (fun _ : M => (1 : ℝ)))
  have hF : ∀ᵐ y ∂μ, F y ≤ 1 := by
    filter_upwards [hχ.coeFn_toLp] with y hy
    rw [hy]
    by_cases hy : y ∈ s <;> simp [hy]
  have hbound := regularExhaustionSmoothHeat_le_const I g t ht F zero_le_one hF x
  have hint : (∫ y, K y * s.indicator (fun _ : M => (1 : ℝ)) y ∂μ) ≤ 1 := by
    have heq : (∫ y, K y * s.indicator (fun _ : M => (1 : ℝ)) y ∂μ) =
        ∫ y, K y * F y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hχ.coeFn_toLp] with y hy
      rw [hy]
    rw [heq]
    exact (regularExhaustionHeatKernel_integral I g t ht F x).le.trans hbound
  have hnonneg : ∀ y, 0 ≤ K y * s.indicator (fun _ : M => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ s <;> simp [hy, hK0 y]
  have heq : (fun y => ENNReal.ofReal (K y * s.indicator (fun _ : M => (1 : ℝ)) y)) =
      s.indicator (fun y => ENNReal.ofReal (K y)) := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy]
  have hlin := ENNReal.ofReal_le_ofReal hint
  have hprod : Integrable (fun y => K y * s.indicator (fun _ : M => (1 : ℝ)) y) μ :=
    hK.integrable_mul hχ
  rw [ofReal_integral_eq_lintegral_ofReal hprod
    (Eventually.of_forall hnonneg), heq, lintegral_indicator hs] at hlin
  simpa only [ENNReal.ofReal_one] using hlin

theorem regularExhaustionHeatKernel_mass_le_one
    (t : ℝ) (ht : 0 < t) (x : M) :
    (∫⁻ y, ENNReal.ofReal (regularExhaustionHeatKernel I g t ht (x, y))
      ∂riemannianVolumeMeasure I M g) ≤ 1 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace M := _root_.Manifold.locallyCompact_of_finiteDimensional I
  let D := CompactExhaustion.choice M
  have hd : Directed (· ⊆ ·) (fun n => D n) := by
    intro i j
    exact ⟨max i j, D.subset (le_max_left _ _), D.subset (le_max_right _ _)⟩
  have heq := setLIntegral_iUnion_of_directed
    (μ := μ) (fun y => ENNReal.ofReal (regularExhaustionHeatKernel I g t ht (x, y))) hd
  rw [D.iUnion_eq, Measure.restrict_univ] at heq
  rw [heq]
  apply iSup_le
  intro n
  exact regularExhaustionHeatKernel_set_mass_le_one I g t ht x
    (D.isCompact n).isClosed.measurableSet (D.isCompact n).measure_lt_top.ne

theorem regularExhaustionHeatDensity_mass_le_one
    (t : ℝ) (ht : 0 < t) (x : M) :
    (∫⁻ y, ENNReal.ofReal (regularExhaustionHeatDensity I g t x y)
      ∂riemannianVolumeMeasure I M g) ≤ 1 := by
  simpa only [regularExhaustionHeatDensity_pos I g t ht] using
    regularExhaustionHeatKernel_mass_le_one I g t ht x
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
