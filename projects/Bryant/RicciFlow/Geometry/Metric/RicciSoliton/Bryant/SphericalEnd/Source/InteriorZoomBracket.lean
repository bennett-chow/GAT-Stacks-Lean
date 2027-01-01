/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomDefects
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomFlatChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularSolitonScalar
import RicciFlow.Bamler.MetricFlow.CompactSupportKernelDensity

/-! # The weighted scalar error on a compact stage of an infinitesimal tangent -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)
local notation "P" i => ofConjugateHeatFlowSupport (E.slabMeasure i)

/-- Absolute physical Perelman bracket error in the canonical supported coordinates. -/
def bracketError (i : ℕ) (r : ℝ) (z : (P i).flow.SpaceTime) : ℝ :=
  let g := (E.slabSolution i).base.metric
  let K := E.zoomKernel i
  let p := (E.point i).val
  |perelmanDifferentialBracket (g z.time) (0 - (z.time : ℝ)) (kernelPotential g K z.time 0 p)
    z.point.val - pointedNashEntropy g K (0 - r^2) 0 p|

theorem integral_bracketError (i : ℕ) (r : ℝ) (s : E.window i) :
    (∫⁻ y, ENNReal.ofReal (E.bracketError i r ⟨s,y⟩)
      ∂((P i).conjugate.probability s).toMeasure) =
      selfsimilarScalarError (E.slabSolution i).family.metric (E.zoomKernel i) 0 r
        (E.point i).val s := by
  let g := (E.slabSolution i).base.metric
  let K := E.zoomKernel i
  let p := (E.point i).val
  let f : S.Space → ℝ≥0∞ := fun z => ENNReal.ofReal
    |perelmanDifferentialBracket (g s) (0 - (s : ℝ)) (kernelPotential g K s 0 p) z -
      pointedNashEntropy g K (0-r^2) 0 p|
  have he := MeasurableEmbedding.subtype_coe
    (Measure.isClosed_support
      (μ := ((E.slabMeasure i).probability s : Measure ((E.slabFlow i).Slice s)))).measurableSet
  have hm := (he.lintegral_map (μ := ((P i).conjugate.probability s).toMeasure)
    (show (E.slabFlow i).Slice s → ℝ≥0∞ from f)).symm
  refine hm.trans ?_
  have h := ofConjugateHeatFlowSupport_map_probability (E.slabMeasure i) s
  refine (congrArg (fun m : Measure ((E.slabFlow i).Slice s) => ∫⁻ z, f z ∂m) h).trans ?_
  exact congrArg (fun m : Measure S.Space => ∫⁻ z, f z ∂m)
    (((E.slabFlow i).conjugateHeatKernelOfGreatest_probability (E.greatest i) p s).trans
      (E.slab_kernelMeasure i (v := s) (w := ⟨0,(E.greatest i).1⟩) s.2.2 p))

theorem measurable_bracketError (i : ℕ) (r : ℝ) (s : E.window i) (hs : (s : ℝ) < 0) :
    Measurable (fun y : (P i).flow.Slice s => E.bracketError i r ⟨s,y⟩) := by
  let g := (E.slabSolution i).base.metric
  let p := (E.point i).val
  let K := E.zoomKernel i
  have hf := kernelPotential_contMDiff
    (E.slab_kernel i s 0 hs (ordConnected_Ioc.out s.2 (E.greatest i).1)) le_rfl hs le_rfl p
  have hv : Continuous (fun z : S.Space => |perelmanDifferentialBracket (g s) (0 - (s : ℝ))
      (kernelPotential g K s 0 p) z - pointedNashEntropy g K (0-r^2) 0 p|) :=
    ((perelmanDifferentialBracket_contMDiff (g s) (0 - (s : ℝ)) hf).continuous.sub
      continuous_const).abs
  exact hv.measurable.comp measurable_subtype_coe

/-- The same error is the distinguished scalar bracket in every regular stage chart. -/
theorem bracketError_eq_chart (i : ℕ) (r : ℝ) (φ : (P i).flow.RegularChart)
    (s : φ.times) (hs : (s : ℝ) < 0) (hs' : (s : ℝ) ∈ interior φ.times) (y : φ.Carrier) :
    E.bracketError i r (φ.toSpaceTime (y,s)) =
      |φ.distinguishedBracket (P i) ordConnected_Ioc s (0 - (s : ℝ)) y -
        pointedNashEntropy (E.slabSolution i).base.metric (E.zoomKernel i) (0-r^2) 0
          (E.point i).val| := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let g := (E.slabSolution i).base.metric
  let K := E.zoomKernel i
  let p := (E.point i).val
  let π : φ.Carrier → S.Space := fun z => (φ.slice s z).val
  have hl (v : ℝ) (hv : v ∈ E.window i) : ∃ u ∈ E.window i, u < v := by
    obtain ⟨u,hu,huv⟩ := exists_between hv.1
    exact ⟨u,⟨hu,huv.le.trans hv.2⟩,huv⟩
  let ψ := ricciFlowHeatKernelSupportRegularChart ordConnected_Ioc hl (E.slab_ricci i)
    (E.slab_kernel i) (E.greatest i) p
  have hd : φ.dim = 4 := φ.dim_eq_of_toSpaceTime_eq ψ s.2
    (show (s : ℝ) ∈ ψ.times from ⟨φ.times_subset s.2,hs⟩) (y := y) (z := π y) rfl
  obtain ⟨_,hD,hg⟩ := chart_pullMetric φ (g s) s π hd
    (Subtype.val_injective.comp (φ.injective_slice s)) (fun _ _ => rfl)
  let v := pullFun φ id (nonterminalDensity ordConnected_Ioc (P i).conjugate)
  have hpos (z : φ.Carrier) : 0 < v (s,z) :=
    φ.pullFun_nonterminalDensity_pos (P i) ordConnected_Ioc hs'
  have hpot : perelmanPotential φ.dim (0 - (s : ℝ)) (fun z => v (s,z)) =
      kernelPotential g K s 0 p ∘ π := by
    rw [perelmanPotential_eq_neg_log (sub_pos.mpr hs) hpos, hd]
    funext z
    have hv := nonterminalDensity_compact_heatSupport ordConnected_Ioc hl (E.slab_ricci i)
      (E.slab_kernel i) (E.greatest i) p (φ.times_subset s.2) hs (φ.slice s z)
    change nonterminalDensity _ (P i).conjugate (φ.toSpaceTime (z,s)) = K p 0 (π z) s at hv
    simp only [v, SmoothConvergence.pullFun, dite_eq_left s.2, Function.comp_apply,
      kernelPotential, finrank_euclideanSpace_fin]
    exact congrArg (fun k : ℝ => -Real.log k - (4/2)*Real.log (4*Real.pi*(0-(s : ℝ)))) hv
  have hf := kernelPotential_contMDiff (E.slab_kernel i s 0 hs
    (ordConnected_Ioc.out (φ.times_subset s.2) (E.greatest i).1)) le_rfl hs le_rfl p
  have hbr := differentialBracket_localPull hd (g s) π hD (kernelPotential g K s 0 p) hf
    (0 - (s : ℝ)) y
  rw [hg,← hpot] at hbr
  exact congrArg (fun q => |q - pointedNashEntropy g K (0-r^2) 0 p|) hbr.symm

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
