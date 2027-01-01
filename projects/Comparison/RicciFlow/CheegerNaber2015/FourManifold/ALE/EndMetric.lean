/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.EndAssembly
import RicciFlow.CheegerNaber2015.FourManifold.ALE.EndData
import RicciFlow.CheegerNaber2015.FourManifold.ALE.OutwardLift
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Local

/-! Weighted Cartesian metric estimates on the one original exterior chart. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {Q : RoundSphereQuotient.{0, 0} V 3}

theorem OutwardEndCharts.exists_metric_bounds (A : OutwardEndCharts g p Q)
    (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (hP : ∀ i z, z.1.val ∈ Ioo (11 / 16 * A.s i) (23 / 16 * A.s i) →
      P z = correctedOutwardShell A.gauge
        (roundShellDilation Q (A.s 0)⁻¹ (inv_pos.mpr (A.pos 0))) i z) :
    ∃ C ≥ (1 : ℝ), ∀ i x, ‖x‖ ∈ Ioo (11 / 16 * A.s i) (23 / 16 * A.s i) →
      let G := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
      ‖G x - cartesianFlatMetric‖ ≤ C * A.δ i ∧ A.s i * ‖fderiv ℝ G x‖ ≤ C * A.δ i := by
  obtain ⟨C,hC,hphys⟩ := exists_physical_metric_jet_bound
  refine ⟨C,hC,?_⟩
  intro i x hx
  let D := roundShellDilation Q (A.s 0)⁻¹ (inv_pos.mpr (A.pos 0))
  let r := A.s i
  let d := A.δ i
  let F := outwardLocalLift A.gauge i
  let z := F (r⁻¹ • x)
  let f := A.e i ∘ roundShellCover Q
  let U := {y : V | y ≠ 0 ∧ roundShellCover Q y ∈ (A.e i).source}
  have hd := A.small i
  have hr : 0 < r := A.pos i
  have hn : x ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 11/16*r).trans hx.1)
  have hf (w : V) (hw : w ≠ 0) := correctedOutwardParameter_cover A.gauge A.pos A.double i hw
  have hD (u : positiveRadius × Q.Q) : (D u).1.val = u.1.val / A.s 0 := by
    change (A.s 0)⁻¹*_ = _; rw [div_eq_inv_mul]
  have hz₀ : z ≠ 0 := by
    let u := (1/2:ℝ) • outwardRotation A.gauge (i+1) (r⁻¹ • x)
    have hu : u ≠ 0 := smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) (by
      simpa using smul_ne_zero (inv_pos.mpr hr).ne' hn)
    have hG : (A.gauge i).lift u ≠ 0 := fun h => hu
      ((A.gauge i).lift.injective (h.trans (A.gauge i).origin.symm))
    apply smul_ne_zero (by norm_num : (2:ℝ) ≠ 0)
    change (A.gauge i).orthogonal ((A.gauge i).lift u) ≠ 0
    exact fun hz => hG ((A.gauge i).orthogonal.injective (hz.trans (map_zero _).symm))
  have hm := correctedOutwardParameter_radius A.gauge D A.double hD i (roundShellCover Q x)
  rw [show correctedOutwardParameter A.gauge D i (roundShellCover Q x) = roundShellCover Q z
    from hf x hn,roundShellCover_radius Q _ hz₀,roundShellCover_radius Q _ hn] at hm
  have h₁ := (lt_div_iff₀ hr).mpr hx.1
  have h₂ := (div_lt_iff₀ hr).mpr hx.2
  change |‖z‖ - ‖x‖/r| ≤ 2*d at hm
  have hzL : 1/4 ≤ ‖z‖ := by linarith [(abs_le.mp hm).1,(show d ≤ 1/512 from hd.2)]
  have hzU : ‖z‖ ≤ 3 := by linarith [(abs_le.mp hm).2,(show d ≤ 1/512 from hd.2)]
  have hz : z ∈ U := by
    refine ⟨hz₀,(A.marked i).source ?_⟩
    change 1/4 ≤ (roundShellCover Q z).1.val ∧ (roundShellCover Q z).1.val ≤ 3
    rw [roundShellCover_radius Q _ hz₀]; exact ⟨hzL,hzU⟩
  obtain ⟨hu,hs⟩ := cartesian_shell_map_domain Q (A.e i)
  obtain ⟨O,hF,hjet⟩ := outwardLocalLift_jets A.gauge i hd.1.le
  have he : (fun w => f (F (r⁻¹ • w))) =ᶠ[𝓝 x] P ∘ roundShellCover Q := by
    filter_upwards [(isOpen_Ioo.preimage continuous_norm).mem_nhds hx,
      isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set V) from hn)] with y hy hyn
    have hp := hP i (roundShellCover Q y) (by rwa [roundShellCover_radius Q y hyn])
    exact (congrArg (A.e i) (hf y hyn)).symm.trans hp.symm
  have hcart := (A.marked i).cartesian z hzL hzU
  exact hphys M g r hr _ f F O x U d hd.1.le (by linarith [hd.2]) hu hs hF hz he
    hcart.1.le hcart.2.le (hjet _).1 ((hjet _).2.trans (by linarith [hd.1]))

end DifferentialGeometry.FourManifold
