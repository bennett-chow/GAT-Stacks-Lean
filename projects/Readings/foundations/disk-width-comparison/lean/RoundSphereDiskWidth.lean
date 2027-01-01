/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ActualWidth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelWitnesses
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import Mathlib.Tactic

/-! # A sharp lower bound for the disk width of the unit round three-sphere -/
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.Poincare.RoundDiskWidth

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev S := Metric.sphere (0 : V) 1
local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩

abbrev unitMetric : SmoothRiemannianMetric (𝓡 3) S := roundMetric (E := V) (n := 3)

private def factor (t : ℝ) : ℝ := if t < 1 / 4 then 1 - 4 * t else 1

private theorem factor_pos (t : ℝ) : 0 < factor t := by
  unfold factor
  split_ifs with ht
  · linarith
  · exact zero_lt_one

def roundFamily (t : ℝ) : SmoothRiemannianMetric (𝓡 3) S :=
  scaleMetric (factor t) (factor_pos t) unitMetric

abbrev timeDomain := RealTimeInterval.closedOpen (-1 : ℝ) (1 / 4) (by norm_num)

def flow : SolutionOn (I := 𝓡 3) (M := S) timeDomain where
  base := { metric := roundFamily }

private theorem scale_inner {t : ℝ} (ht : t < 1 / 4) (x : S) (v w : TangentSpace (𝓡 3) x) :
    (roundFamily t).inner x v w = (1 - 4 * t) * unitMetric.inner x v w := by
  rw [roundFamily, scaleMetric_inner, factor, ite_eq_left ht]

-- BEGIN READER flow_solves
theorem flow_solves : IsSolutionOn flow := by
  apply solutionOn_of_joint (by norm_num : (-1 : ℝ) < 1 / 4) roundFamily
  · intro x i j
    let U := (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x).baseSet
    have hb : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        (fun p : ℝ × S => chartGramMatrix unitMetric x p.2 i j) (Ico (-1 : ℝ) (1 / 4) ×ˢ U) :=
      (chartGramMatrix_entry_contMDiffOn unitMetric x i j).comp
        contMDiffOn_snd (fun _ h => h.2)
    have ha : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        (fun p : ℝ × S => 1 - 4*p.1) (Ico (-1 : ℝ) (1 / 4) ×ˢ U) :=
      contMDiffOn_const.sub (contMDiffOn_const.mul contMDiffOn_fst)
    apply (ha.mul hb).congr
    intro p hp
    simp only [Pi.mul_apply, chartGramMatrix_apply]
    exact scale_inner hp.1.2 _ _ _
  · intro t ht x v w
    have hd : HasDerivAt (fun s : ℝ => 1 - 4*s) (-4) t := by
      simpa only [Pi.sub_def, zero_sub, mul_one, id_eq] using
        (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul 4)
    have h : HasDerivAt (fun s : ℝ => (roundFamily s).inner x v w)
        (-4 * unitMetric.inner x v w) t := by
      apply (hd.mul_const (unitMetric.inner x v w)).congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds ht.2] with u hu
      exact scale_inner hu x v w
    have hr : ricciTensor (roundFamily t) x v w = 2 * unitMetric.inner x v w := by
      rw [roundFamily, ricciTensor_scaleMetric, roundMetric_ricciTensor]
      norm_num
    rw [hr]
    convert h.hasDerivWithinAt using 1
    ring
-- END READER flow_solves

private instance : ConnectedSpace S := by
  apply Subtype.connectedSpace
  apply isConnected_sphere (E := V) _ 0 zero_le_one
  rw [← Module.finrank_eq_rank]
  simp [V]

-- BEGIN READER width_on_slice
theorem width_on_slice (ξ : FreeContractibleSphereClass S) {t : ℝ} (ht : t < 1 / 4) :
    Width.classWidth (flow.base.metric t) ξ = (1 - 4 * t) * Width.classWidth unitMetric ξ := by
  change Width.classWidth (scaleMetric (factor t) (factor_pos t) unitMetric) ξ = _
  rw [Width.classWidth_scale, factor, ite_eq_left ht]
-- END READER width_on_slice

-- BEGIN READER scalar_on_slice
theorem scalar_on_slice {t : ℝ} (ht : t < 1 / 4) (x : S) :
    flow.scalar t x = 6 / (1 - 4 * t) := by
  change metricScalarAt (scaleMetric (factor t) (factor_pos t) unitMetric) x = _
  rw [metricScalarAt_scaledRoundSphere_eq _ _ (by norm_num : 0 < 3), factor, ite_eq_left ht]
  push_cast
  ring
-- END READER scalar_on_slice

-- BEGIN READER essential_width_lower
theorem essential_width_lower (ξ : FreeContractibleSphereClass S)
    (hξ : Families.IsEssentialFamilyClass ξ) :
    2 * Real.pi ≤ Width.classWidth unitMetric ξ := by
  have reg : Icc (0 : ℝ) (1 / 8) ⊆ timeDomain.regular := by
    intro t ht
    change t ∈ Ioo (-1 : ℝ) (1 / 4)
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨B, hB, _⟩ := CurveShortening.rfs_csf_background flow flow_solves
    (by norm_num : (0 : ℝ) < 1 / 8) reg
  have est := (Families.rfs_smooth_class_width B (by simp) ξ hξ).2.1 0
    (by norm_num : (0 : ℝ) ∈ Ico 0 (1 / 8))
  rw [hB] at est
  have half : Families.halfScalarMinimum flow.base 0 = 3 := by
    have hscalar : flow.base.scalar 0 = fun _ : S => (6:ℝ) := by
      funext x
      simpa using scalar_on_slice (by norm_num : (0 : ℝ) < 1 / 4) x
    rw [Families.halfScalarMinimum, CurveShortening.scalarMinimum, hscalar,
      Set.range_const, csInf_singleton]
    norm_num
  rw [half, width_on_slice ξ (by norm_num : (0 : ℝ) < 1 / 4)] at est
  by_contra! bad
  let ε := (2 * Real.pi - Width.classWidth unitMetric ξ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ,hδ,h⟩ := est ε hε
  let u := min (δ / 2) (1 / 16)
  have hu : 0 < u := lt_min (half_pos hδ) (by norm_num)
  have huδ : u < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hu₁ : u ≤ 1 / 16 := min_le_right _ _
  have bound := h u ⟨hu,huδ⟩ (by linarith)
  rw [zero_add, width_on_slice ξ (by linarith)] at bound
  have slope : ((1 - 4 * u) * Width.classWidth unitMetric ξ -
      (1 - 4 * 0) * Width.classWidth unitMetric ξ) / u =
      -4*Width.classWidth unitMetric ξ := by
    field_simp
    ring
  rw [slope] at bound
  dsimp [ε] at bound
  linarith
-- END READER essential_width_lower

/-- The orientation class supplies an actual essential class on this sphere. -/
-- BEGIN READER generator_width_lower
theorem generator_width_lower :
    ∃ ξ : FreeContractibleSphereClass S, Families.IsEssentialFamilyClass ξ ∧
      2 * Real.pi ≤ Width.classWidth unitMetric ξ := by
  let o : TangentOrientationSection S :=
    TangentOrientationSection.ofManifoldOrientation (sphereOrientation 3 (by decide))
  have he := Families.positiveFreeContractibleClass_isEssential o
  exact ⟨positiveFreeContractibleClass o, he, essential_width_lower _ he⟩
-- END READER generator_width_lower

#print axioms generator_width_lower
#print axioms flow_solves
#print axioms width_on_slice
#print axioms scalar_on_slice
#print axioms essential_width_lower
end RicciFlow.Poincare.RoundDiskWidth
