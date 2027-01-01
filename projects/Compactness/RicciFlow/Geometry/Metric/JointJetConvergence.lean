/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.SpatialJetConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators

/-! # Joint compact smooth convergence of actual metric coordinate operators

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `gramJet_det_ne` from private
`chartGram_jet2_det_ne` in `Geometry/Metric/Convergence/Coordinates/JetOperators.lean`;
`mapCInfConvergence_joint_chartJetOperator` from `mapCInfConvergence_chartJetOperator` in
`Geometry/Metric/Convergence/Coordinates/JetOperators.lean`;
`mapCInfConvergence_joint_chartChristoffel` from `mapCInfConvergence_chartChristoffel_of_gram` in
`Geometry/Metric/Convergence/Coordinates/JetOperators.lean`; private `ricci_eq_jet` from private
`chartRicciTensor_eq_jet_of_mem` in `Geometry/Metric/Convergence/Coordinates/JetOperators.lean`;
`mapCInfConvergence_joint_chartRicci` from `mapCInfConvergence_chartRicci_of_gram` in
`Geometry/Metric/Convergence/Coordinates/JetOperators.lean`; `mapCInfConvergence_joint_metricScalar`
from `uniform_spatial_jets_metricScalar_of_gram` in
`Geometry/Metric/Convergence/Coordinates/JetOperators.lean`. Changes: the convergence is made joint
in a parameter (on `P × E`).
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection (chartLeviCivitaGoodSet
  chartLeviCivitaGoodSet_eq_extChartAt_source ricciTensor_chartBasisVec_alpha_eq)
open RicciFlow.Analysis.Compactness

variable {P E H M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gramJet_det_ne (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    (Matrix.of (jet2 (chartGramPi g p) y).1).det ≠ 0 := by
  have hb : (extChartAt I p).symm y ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    have hs := (extChartAt I p).map_target hy
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hs
  have heq : Matrix.of (jet2 (chartGramPi g p) y).1 =
      chartGramMatrix g p ((extChartAt I p).symm y) := by
    ext i j
    simp only [jet2, chartGramPi, chartGramOnE_def, Matrix.of_apply]
  rw [heq]
  exact (chartGramMatrix_det_pos g p hb).ne'

private theorem gramPi_smooth (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffOn ℝ ∞ (chartGramPi g p) (extChartAt I p).target :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => chartGramOnE_contDiffOn g p i j

/-- Smooth spatial jet operators remain jointly smooth for a smooth metric family. -/
theorem contDiffOn_joint_chartJetOperator
    (g : P → SmoothRiemannianMetric I M) (p : M)
    {U : Set (P × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hg : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun z : P × E => chartGramOnE (g z.1) p i j z.2) U)
    (A : MatJet E (Module.finrank ℝ E) → ℝ)
    (hA : ∀ J, (Matrix.of J.1).det ≠ 0 → ContDiffAt ℝ ∞ A J) :
    ContDiffOn ℝ ∞ (fun z : P × E => A (jet2 (chartGramPi (g z.1) p) z.2)) U := by
  have hm : ContDiffOn ℝ ∞ (fun z : P × E => chartGramPi (g z.1) p z.2) U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hg i)
  have hj := contDiffOn_spatial_jet2 hU hm
  intro z hz
  exact (hA _ (gramJet_det_ne (g z.1) p (hUt z hz))).comp_contDiffWithinAt z (hj z hz)

/-- Joint Gram convergence passes through every smooth spatial metric two-jet operator. -/
theorem mapCInfConvergence_joint_chartJetOperator
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (p : M) {U : Set (P × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hg : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) U)
    (hg₀ : ∀ i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) U)
    (hgram : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartGramOnE (g n z.1) p i j z.2)
      (fun z => chartGramOnE (g₀ z.1) p i j z.2))
    (A : MatJet E (Module.finrank ℝ E) → ℝ)
    (hA : ∀ J, (Matrix.of J.1).det ≠ 0 → ContDiffAt ℝ ∞ A J) :
    MapCInfConvergenceOnCompacts U
      (fun n z => A (jet2 (chartGramPi (g n z.1) p) z.2))
      (fun z => A (jet2 (chartGramPi (g₀ z.1) p) z.2)) := by
  have hm (n : ℕ) : ContDiffOn ℝ ∞
      (fun z : P × E => chartGramPi (g n z.1) p z.2) U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hg n i)
  have hm₀ : ContDiffOn ℝ ∞
      (fun z : P × E => chartGramPi (g₀ z.1) p z.2) U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hg₀ i)
  have hc : MapCInfConvergenceOnCompacts U
      (fun n z => chartGramPi (g n z.1) p z.2)
      (fun z => chartGramPi (g₀ z.1) p z.2) := by
    apply mapCInfConvergence_pi hU
    · intro i
      exact mapCInfConvergence_pi hU (hgram i) (fun j n => hg n i j) (hg₀ i)
    · intro i n
      exact contDiffOn_pi.mpr (hg n i)
    · intro i
      exact contDiffOn_pi.mpr (hg₀ i)
  have hj := mapCInfConvergence_spatial_jet2 hU hc hm hm₀
  let V := {J : MatJet E (Module.finrank ℝ E) | (Matrix.of J.1).det ≠ 0}
  have hdet : Continuous (fun J : MatJet E (Module.finrank ℝ E) => (Matrix.of J.1).det) :=
    (contDiff_det_of_entries (fun J : MatJet E (Module.finrank ℝ E) => Matrix.of J.1)
      (fun i j => contDiff_jetVal i j)).continuous
  have hV : IsOpen V := isOpen_ne.preimage hdet
  have hAc : ContDiffOn ℝ ∞ A V := fun J hJ => (hA J hJ).contDiffWithinAt
  let Mat := Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ
  let : NormedAddCommGroup (MatJet E (Module.finrank ℝ E)) :=
    inferInstanceAs (NormedAddCommGroup (Mat × (E →L[ℝ] Mat) × (E →L[ℝ] E →L[ℝ] Mat)))
  let : NormedSpace ℝ (MatJet E (Module.finrank ℝ E)) :=
    inferInstanceAs (NormedSpace ℝ (Mat × (E →L[ℝ] Mat) × (E →L[ℝ] E →L[ℝ] Mat)))
  have : FiniteDimensional ℝ Mat := inferInstance
  have : FiniteDimensional ℝ (E →L[ℝ] Mat) := ContinuousLinearMap.finiteDimensional
  have : FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] Mat) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace Mat := FiniteDimensional.proper ℝ Mat
  have : ProperSpace (E →L[ℝ] Mat) := FiniteDimensional.proper ℝ (E →L[ℝ] Mat)
  have : ProperSpace (E →L[ℝ] E →L[ℝ] Mat) :=
    FiniteDimensional.proper ℝ (E →L[ℝ] E →L[ℝ] Mat)
  have : ProperSpace (MatJet E (Module.finrank ℝ E)) :=
    (inferInstance : ProperSpace (Mat × (E →L[ℝ] Mat) × (E →L[ℝ] E →L[ℝ] Mat)))
  exact hj.comp hU hV (mapCInfConvergence_const A)
    (fun n => contDiffOn_spatial_jet2 hU (hm n)) (contDiffOn_spatial_jet2 hU hm₀)
    (fun _ => hAc) hAc (fun z hz => gramJet_det_ne (g₀ z.1) p (hUt z hz))
    (fun n z hz => gramJet_det_ne (g n z.1) p (hUt z hz))

/-- The actual inverse Gram components converge jointly and smoothly. -/
theorem mapCInfConvergence_joint_chartInvGram
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (p : M) {U : Set (P × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hg : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) U)
    (hg₀ : ∀ i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) U)
    (hgram : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartGramOnE (g n z.1) p i j z.2)
      (fun z => chartGramOnE (g₀ z.1) p i j z.2)) (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts U
      (fun n z => chartInvGramOnE (g n z.1) p i j z.2)
      (fun z => chartInvGramOnE (g₀ z.1) p i j z.2) := by
  have h := mapCInfConvergence_joint_chartJetOperator g g₀ p hU hUt hg hg₀ hgram
    (fun J => (Matrix.of J.1)⁻¹ i j) (fun _ hJ => contDiffAt_jetInvGram hJ i j)
  exact h.congr hU (fun n z _ => (jet2_chartGram_invGram (g n z.1) p z.2 i j).symm)
    (fun z _ => (jet2_chartGram_invGram (g₀ z.1) p z.2 i j).symm)

variable [I.Boundaryless]

/-- The actual chart Christoffel symbols converge jointly and smoothly. -/
theorem mapCInfConvergence_joint_chartChristoffel
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (p : M) {U : Set (P × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hg : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) U)
    (hg₀ : ∀ i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) U)
    (hgram : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartGramOnE (g n z.1) p i j z.2)
      (fun z => chartGramOnE (g₀ z.1) p i j z.2)) (i j k : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts U
      (fun n z => chartChristoffel (g n z.1) p i j k z.2)
      (fun z => chartChristoffel (g₀ z.1) p i j k z.2) := by
  have h := mapCInfConvergence_joint_chartJetOperator g g₀ p hU hUt hg hg₀ hgram
    (fun J => jetChristoffel (chartModelBasis E) J i j k)
    (fun _ hJ => contDiffAt_jetChristoffel (chartModelBasis E) hJ i j k)
  have heq (a : SmoothRiemannianMetric I M) (z : P × E) (hz : z ∈ U) :=
    chartChristoffel_eq_jet a p
      (((gramPi_smooth a p).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (hUt z hz))).differentiableAt (by simp)) i j k
  exact h.congr hU (fun n z hz => heq (g n z.1) z hz) (fun z hz => heq (g₀ z.1) z hz)

private theorem ricci_eq_jet (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ (extChartAt I p).target) (i j : Fin (Module.finrank ℝ E)) :
    chartRicciTensor g p i j y = jetRicci (chartModelBasis E)
      (jet2 (chartGramPi g p) y) i j := by
  have hc := gramPi_smooth g p
  have ho := isOpen_extChartAt_target (I := I) p
  have hd := hc.fderiv_of_isOpen ho (m := ∞) (by simp)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ (extChartAt I p).target := ho.mem_nhds hy
  exact chartRicci_eq_jet g p (by simpa only [ho.interior_eq] using hy)
    ((hc.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
    (hnear.mono fun z hz =>
      (hc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
    ((hd.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)) i j

/-- The actual chart Ricci tensor components converge jointly and smoothly. -/
theorem mapCInfConvergence_joint_chartRicci
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (p : M) {U : Set (P × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hg : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) U)
    (hg₀ : ∀ i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) U)
    (hgram : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartGramOnE (g n z.1) p i j z.2)
      (fun z => chartGramOnE (g₀ z.1) p i j z.2)) (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts U
      (fun n z => chartRicciTensor (g n z.1) p i j z.2)
      (fun z => chartRicciTensor (g₀ z.1) p i j z.2) := by
  have h := mapCInfConvergence_joint_chartJetOperator g g₀ p hU hUt hg hg₀ hgram
    (fun J => jetRicci (chartModelBasis E) J i j)
    (fun _ hJ => contDiffAt_jetRicci (chartModelBasis E) hJ i j)
  exact h.congr hU (fun n z hz => ricci_eq_jet (g n z.1) p (hUt z hz) i j)
    (fun z hz => ricci_eq_jet (g₀ z.1) p (hUt z hz) i j)

/-- Scalar curvature in the fixed chart converges jointly and smoothly. -/
theorem mapCInfConvergence_joint_metricScalar [T2Space M]
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (p : M) {U : Set (P × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hg : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) U)
    (hg₀ : ∀ i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) U)
    (hgram : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartGramOnE (g n z.1) p i j z.2)
      (fun z => chartGramOnE (g₀ z.1) p i j z.2)) :
    MapCInfConvergenceOnCompacts U
      (fun n z => metricScalarAt (g n z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (g₀ z.1) ((extChartAt I p).symm z.2)) := by
  let A : MatJet E (Module.finrank ℝ E) → ℝ := fun J =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      (Matrix.of J.1)⁻¹ i j * jetRicci (chartModelBasis E) J i j
  have hA (J : MatJet E (Module.finrank ℝ E)) (hJ : (Matrix.of J.1).det ≠ 0) :
      ContDiffAt ℝ ∞ A J :=
    ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
      (contDiffAt_jetInvGram hJ i j).mul (contDiffAt_jetRicci (chartModelBasis E) hJ i j)))
  have heq (a : SmoothRiemannianMetric I M) (z : P × E) (hz : z ∈ U) :
      metricScalarAt a ((extChartAt I p).symm z.2) = A (jet2 (chartGramPi a p) z.2) := by
    have hx : (extChartAt I p).symm z.2 ∈ chartLeviCivitaGoodSet (I := I) p := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) p]
      exact (extChartAt I p).map_target (hUt z hz)
    have hxy := (extChartAt I p).right_inv (hUt z hz)
    rw [DifferentialGeometry.PDE.RicciFlow.metricScalar_chartTrace_eq a p hx]
    dsimp only [A]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ricciTensor_chartBasisVec_alpha_eq a p i j hx, hxy,
      jet2_chartGram_invGram, ricci_eq_jet a p (hUt z hz) i j]
  have h := mapCInfConvergence_joint_chartJetOperator g g₀ p hU hUt hg hg₀ hgram A hA
  exact h.congr hU (fun n z hz => heq (g n z.1) z hz) (fun z hz => heq (g₀ z.1) z hz)

end RicciFlow.Geometry.Metric
