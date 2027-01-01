/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentGeometric
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentEntropy
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentPhysical
import RicciFlow.Geometry.RicciFlowSolution

/-! # The past curvature integral on a four-dimensional closed Ricci flow

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.28
(`Thm_int_curv_bounds_RF_intro`). Proposition 16.1 gives a radius bound
from three strong splitting directions. Proposition 17.1 gives it from one
strong splitting direction and almost-staticity. At a common tolerance η
the quantitative cover then bounds the spacetime volume of r_Rm ≤ s by
A R^(2+η) s^(4−η). Choosing η < 2ε makes the inverse-radius moment integrable.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N] [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The two unit regularity estimates imply the past curvature moment on the
transport ball. The coefficient is uniform over all flows, kernels, radii and poles. -/
theorem bamlerPastCurvatureMoment_of_splitStatic_and_threeSplit
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    BamlerPastCurvatureMomentStatement E N := by
  intro _ hdim Y ε _ hε hε1
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let A := max 0 (parabolicBallNashLowerBudget 4 Y)
  have hA : 0 ≤ A := le_max_left _ _
  obtain ⟨η₀, hη₀, regular⟩ := closedPast_exists_unit_twoBranch_radius h17 hthree hdim hA
  let η := min η₀ (min ε (1 / 4))
  have hηpos : 0 < η := lt_min hη₀ (lt_min hε (by norm_num))
  have hηε : η < 2 * ε :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith : ε < 2 * ε)
  have hηhalf : η < 1 / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have H : ClosedPastUnitTwoBranchRadius E N A η := regular η ⟨hηpos, min_le_left _ _⟩
  let c := η / 2
  have hc : 0 < c := half_pos hηpos
  let C := closedPastCoarseVolumeConstant +
    (4 - 2 * ε) * closedPastRadiusTailConstant Y η c / (2 * ε - η)
  have hC : 0 ≤ C := by
    have ht := closedPastRadiusTailConstant_nonneg Y hηpos hc
    have hv := closedPastCoarseVolumeConstant_pos
    have hden : 0 < 2 * ε - η := sub_pos.mpr hηε
    have hnum : 0 ≤ 4 - 2 * ε := by linarith
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro G K R hR hflow hK p hN
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hab : -2 * (R : ℝ) ^ 2 < 0 := by nlinarith [sq_pos_of_pos hRr]
  let D := RealTimeInterval.closed (-2 * (R : ℝ) ^ 2) 0 hab.le
  let S := toSolutionOn G D
  have hS : IsSolutionOn S := hflow.isSolutionOn_closed hab Subset.rfl
  have hg := hflow.locallySmooth _ (left_mem_Icc.mpr hab.le)
    _ (right_mem_Icc.mpr hab.le) hab.le
  have hD : D.carrier.OrdConnected := ordConnected_Icc
  have hreg : interior D.carrier ⊆ D.regular := by
    change interior (Icc _ _) ⊆ Ioo _ _
    rw [interior_Icc]
  apply closedPast_curvature_moment_of_normalized_splitting_regularity hdim hε1 hηε
    hD hreg ⟨hηpos, hηhalf⟩ hc S hS R hRr p hK hg Subset.rfl Subset.rfl hN
  intro z hz u hu halt
  obtain ⟨hwindow, hentropy⟩ := closedPast_target_entropy_and_window hdim ⟨hηpos, hηhalf⟩
    S hS R hRr p hK hg Subset.rfl Subset.rfl hN z hz hu
  have horder := splitting_time_order (T := z.2) hηpos (hηhalf.trans (by norm_num)) hu.1
  have hstart := (horder.1.trans horder.2).le
  have hT := hwindow (right_mem_Icc.mpr hstart)
  have ha := (hwindow (left_mem_Icc.mpr hstart)).1
  have hKT := hK.mono (hg.metricFamilySmoothOn hab.le) le_rfl hT.2
  have hgT := hg.mono le_rfl hT.2
  apply closedPast_physical_twoBranch_radius H ⟨hηpos, lt_trans hηhalf (by norm_num)⟩
    S hS hD hreg hKT hgT hwindow ha hT hu.1 z.1
  · exact (neg_le_neg (le_max_right 0 _)).trans hentropy
  · rcases halt with ⟨_, h3⟩ | ⟨_, hstatic, h1⟩
    · exact Or.inl h3
    · exact Or.inr ⟨h1, hstatic⟩

end RicciFlow.VolumeDichotomy
