/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.OneSubInverseFinitePowers
import RicciFlow.Analysis.Elliptic.WeakPoissonInteriorSobolev
import RicciFlow.Analysis.Elliptic.RegularExhaustionLocalRegularity

/-!
# Finite resolvent powers gain interior Sobolev orders

The range of the k-th power of the actual canonical unit resolvent has local
Sobolev regularity of order 2k. The proof iterates the distributional generator
equation with one fewer resolvent power at each step.
-/
noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.EuclideanIteratedEmbedding
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (MorseModel (m + 1))))

theorem regularExhaustionGenerator_memWkp_power (k : ℕ) (a : M) {Ω W : Set V}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hW : IsOpen W) (hWΩ : closure W ⊆ Ω) (u : L2)
    (hu : u ∈ (regularExhaustionResolvent I g 1 zero_lt_one ^ k).range) :
    MemWkp (2 * k) 2 (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a u) W := by
  let : NeZero (Module.finrank ℝ (MorseModel (m + 1))) := ⟨by simp [MorseModel]⟩
  induction k generalizing Ω W u with
  | zero =>
    exact memLp_chartPushedRaw_of_local_compact g a hW.measurableSet
      (hΩc.of_isClosed_subset isClosed_closure (hWΩ.trans subset_closure))
      (hWΩ.trans subset_closure |>.trans hΩT) (Lp.memLp u)
  | succ k ih =>
    have hWc := hΩc.of_isClosed_subset isClosed_closure (hWΩ.trans subset_closure)
    obtain ⟨Z, hZ, hWZ, hZΩ⟩ := hWc.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hWΩ)
    have hZc := hΩc.of_isClosed_subset isClosed_closure (hZΩ.trans subset_closure)
    let R := regularExhaustionResolvent I g 1 zero_lt_one
    have hud : u ∈ (regularExhaustionGenerator I g).domain := by
      change u ∈ R.range
      exact R.pow_range_succ_le_range k hu
    let uD : (regularExhaustionGenerator I g).domain := ⟨u, hud⟩
    let v := regularExhaustionGenerator I g uD
    have hv : v ∈ (R ^ k).range :=
      ContinuousLinearMap.oneSubInverse_mem_power_range R
        (regularExhaustionResolvent_injective I g 1 zero_lt_one) uD k hu
    have hvreg := ih hΩ hΩc hΩT hZ hZΩ v hv
    obtain ⟨G, hG, hGn, hweak⟩ := regularExhaustionGenerator_weakGradient I g uD
    have hforce (φ : compactlySupportedSmoothFunctions I M) :
        (∫ x, g.inner x (G x) (gradFun g φ.val x) ∂riemannianVolumeMeasure I M g) =
          ∫ x, (-v x) * φ.val x ∂riemannianVolumeMeasure I M g := by
      rw [hweak]
      simp only [neg_mul, integral_neg]
      rfl
    have hneg : DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a
        (fun x => -v x) = fun z =>
          -DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a v z := by
      funext z
      unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
      split_ifs <;> simp
    have hfreg : MemWkp (2 * k) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a (fun x => -v x)) Z := by
      rw [hneg]
      exact MemWkp.neg (by norm_num : (1 : ℝ≥0∞) ≤ 2) hZ hvreg
    have hreg := hG.memWkp_chart_poisson (Lp.memLp u) hGn (Lp.memLp v).neg
      hforce a hZ hZc (hZΩ.trans subset_closure |>.trans hΩT) hW hWZ (2 * k) hfreg
    convert hreg using 1

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
