/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativePotential
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicField

/-! # Smooth native negative-gradient fields independent of the selected atlas -/
noncomputable section
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The same actual distinguished potential defines a jointly smooth physical
negative-gradient field in every native regular chart. -/
theorem closedNativeChart_calibrated_characteristic_field_smooth {I : Set ℝ}
    (A : MetricFlowPair.{u} I) (hI : A.times.OrdConnected)
    (past : A.times ⊆ Iio (0 : ℝ)) (n : ℕ) (W : ℝ)
    (φ : A.flow.RegularChart) (V : Opens φ.Carrier) :
    let g (q : ℝ) := (φ.metric q).restrictOpen V
    let F (q : ℝ) (y : V) := -Real.log
      (pullFun φ id (nonterminalDensity hI A.conjugate) (q,y.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) (𝓡 φ.dim).tangent ∞
      (fun p : ℝ × V => (⟨p.2,-gradientFun (g p.1) (F p.1) p.2⟩ :
        TangentBundle (𝓡 φ.dim) V)) (interior φ.times ×ˢ univ) := by
  intro g F
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply ContMDiffAt.contMDiffWithinAt
  obtain ⟨l,r,hin,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  let c := (l+t)/2
  let d := (t+r)/2
  have hlc : l < c := by dsimp only [c]; linarith [hin.1]
  have hdr : d < r := by dsimp only [d]; linarith [hin.2]
  have hinside : Icc c d ⊆ interior φ.times := fun q hq =>
    hsub ⟨hlc.trans_le hq.1,hq.2.trans_lt hdr⟩
  have htime : t ∈ Ioo c d := by dsimp only [c,d]; constructor <;> linarith [hin.1,hin.2]
  have hcd : c < d := htime.1.trans htime.2
  let S : SolutionOn (RealTimeInterval.closed c d hcd.le) := { base.metric := g }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hcd
    ((φ.isRicciFlowOn.mono (hinside.trans interior_subset)).restrictOpen V)
  have hf := closedNativeChart_calibrated_potential_smooth A hI past n W φ V
  have negative := hS.smoothMetric.gradient_joint_contMDiffOn (f := fun p => -F p.1 p.2)
    (hf.neg.mono (fun p hp => ⟨hinside (Ioo_subset_Icc_self hp.1),mem_univ _⟩))
  have near : Ioo c d ×ˢ (univ : Set V) ∈ 𝓝 (t,x) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htime,mem_univ x⟩
  apply (negative.congr (fun p hp => ?_)).contMDiffAt near
  have sf : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (F p.1) :=
    hf.comp_contMDiff (f := fun y : V => (p.1,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨hinside (Ioo_subset_Icc_self hp.1),mem_univ _⟩)
  exact congrArg (fun w => (⟨p.2,w⟩ : TangentBundle (𝓡 φ.dim) V))
    (gradientFun_neg (g p.1) (sf.mdifferentiableAt (by simp))).symm


end RicciFlow.VolumeDichotomy
