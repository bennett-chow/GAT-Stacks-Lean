/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Local
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Cover
import RicciFlow.CheegerNaber2015.FourManifold.NeckAssembly.Cartesian

/-! The corrected maps in each physical core have uniform scale-weighted metric estimates. -/
noncomputable section
open Set Manifold Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone VolumeScales
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- The Cartesian C¹ metric of each corrected original chart, in physical coordinates,
with one universal constant and the actual dyadic radius as derivative weight. -/
theorem exists_metric_bound_on_corrected_dyadic_cores : ∃ C ≥ (1:ℝ),
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (α N : ℕ)
    (Q : Fin (N + 1) → RoundSphereQuotient.{0, 0} V 3)
    (e : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × (Q i).Q) M ∞) (δ : ℝ),
    0 ≤ δ → δ ≤ 1 / 512 →
    (∀ i, IsMarkedC1RoundShellApproximation (Q i) (scaleMetric ((dyadicRadius (α + i))⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g) p (1/4) 3 δ (e i)) →
    ∀ H : ∀ j : Fin N, DyadicShellGauge (Q j.castSucc) (Q j.succ) (e j.castSucc) (e j.succ) δ,
    let D := roundShellDilation (Q 0) (dyadicRadius α)⁻¹ (inv_pos.mpr (dyadicRadius_pos _))
    let P := correctedDyadicShellMap (X := fun i => positiveRadius × (Q i).Q)
      (fun j => (H j).step) D (fun j => (H j).correction) e
    ∀ i x, x ≠ 0 →
      roundShellCover (Q 0) x ∈ dyadicNeckCore (fun z : positiveRadius × (Q 0).Q => z.1.val)
        α N (3*δ) i →
      let B := pullbackMetricCoefficients g (P i ∘ roundShellCover (Q 0))
      ‖B x - cartesianFlatMetric‖ ≤ C * δ ∧ dyadicRadius (α + i) * ‖fderiv ℝ B x‖ ≤ C * δ := by
  obtain ⟨C,hC,h⟩ := exists_physical_metric_jet_bound
  refine ⟨C,hC,?_⟩
  intro M top ch sm g p α N Q e δ hδ hδ' he H D P i x h₀ hx B
  let r := dyadicRadius (α+i)
  have hr : 0 < r := dyadicRadius_pos _
  let ξ := r⁻¹ • x
  let O := fun j => (H j).orthogonal
  let G := fun j => (H j).lift.toFun
  let F := normalizedDyadicLift O G i
  let z := F ξ
  let U := {y : V | y ≠ 0 ∧ roundShellCover (Q i) y ∈ (e i).source}
  let f := (e i) ∘ roundShellCover (Q i)
  have hf : ‖ξ‖ = ‖x‖ / r := by
    simp only [ξ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  have hc := normalized_radius_in_dyadicNeckCore (show 0 ≤ 3*δ by linarith) i hx
  change 1/2-3*δ < (roundShellCover (Q 0) x).1.val/r ∧
    (roundShellCover (Q 0) x).1.val/r < 2+3*δ at hc
  rw [roundShellCover_radius (Q 0) x h₀,← hf] at hc
  have hm := abs_le.mp (normalizedDyadicLift_radius O G hδ (fun j y => (H j).displacement y) i ξ)
  change -(2*δ) ≤ ‖z‖ - ‖ξ‖ ∧ ‖z‖ - ‖ξ‖ ≤ 2*δ at hm
  have hzL : 1/4 ≤ ‖z‖ := by linarith
  have hzU : ‖z‖ ≤ 3 := by linarith
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hzL).ne'
  have hz : z ∈ U := by
    refine ⟨hz₀,(he i).source ?_⟩
    change 1/4 ≤ (roundShellCover (Q i) z).1.val ∧ (roundShellCover (Q i) z).1.val ≤ 3
    rw [roundShellCover_radius _ z hz₀]
    exact ⟨hzL,hzU⟩
  obtain ⟨hu,hs⟩ := cartesian_shell_map_domain (Q i) (e i)
  obtain ⟨hF,hjets⟩ := normalizedDyadicLift_jets O G (fun j => (H j).lift.contMDiff.contDiff)
    hδ (fun j y => (H j).derivative y) (fun j y => (H j).hessian y) i
  have hmap : (fun y => f (F (r⁻¹ • y))) =ᶠ[𝓝 x] P i ∘ roundShellCover (Q 0) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set V) from h₀)] with y hy
    exact congrArg (e i) (correctedDyadicShellParameter_cover H α i hy).symm
  have hp := (he i).cartesian z hzL hzU
  exact h M g r hr _ f F _ x U δ hδ (by linarith) hu hs hF hz hmap hp.1.le hp.2.le
    (hjets ξ).1 ((hjets ξ).2.trans (by linarith))

end DifferentialGeometry.FourManifold
