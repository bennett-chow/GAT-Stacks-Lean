/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CurvatureJetConvergence
import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness

/-! # Moving Ricci components and scalar differential in a blow-down chart -/

noncomputable section
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "e₄" => EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev b₄ : Module.Basis (Fin 4) ℝ Cart := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
variable {ι : Type*} {L : Filter ι} {p : ι → Cart} {x : Cart} {g : ι → Metric₄} {G : Metric₄}

private def metricMatrix (H : CartesianBilinear) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => H (e₄ i) (e₄ j)

private theorem gramMatrix_eq (m : Metric₄) (y : Cart) :
    metricMatrix (euclideanGram m y) = basisGram (x := y) m b₄ := rfl

/-- Every entry of the inverse metric Gram matrix converges with all its derivatives. -/
theorem invGram_component_jets (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) (a b : Fin 4) :
    JetsConverge L p x (fun i y => inverseBasisGram (x := y) (g i) b₄ a b)
      (fun y => inverseBasisGram (x := y) G b₄ a b) := by
  have hs (m : Metric₄) (y : Cart) :
      ContDiffAt ℝ ∞ (fun H => (metricMatrix H)⁻¹ a b) (euclideanGram m y) := by
    apply Analysis.contDiffAt_inv_of_entries
    · exact fun j k => ((ContinuousLinearMap.apply ℝ ℝ (e₄ k)).comp
        (ContinuousLinearMap.apply ℝ _ (e₄ j))).contDiff
    · rw [gramMatrix_eq]
      exact basisGram_det_ne_zero m b₄
  exact hg.postcomp _ (hs G x) (.of_forall fun i => hs (g i) (p i))

set_option backward.isDefEq.respectTransparency false in
private theorem ricci_in_coordinates (m : Metric₄) (x u v : Cart) :
    ricciTensor m x u v = ∑ i, ∑ j, inverseBasisGram (x := x) m b₄ i j *
      metricRm04StandardAt m x (e₄ i) u v (e₄ j) := by
  rw [ricciTensor_apply, linearMap_trace_eq_sum_inv_inner_apply m x b₄ _ (basisGram_inverse m b₄)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [metricRm04StandardAt_eq_inner_riemannOp m x, ricciEndo_apply]
  exact congrArg (fun a : ℝ => inverseBasisGram (x := x) m b₄ i j * a)
    (m.symm x _ (b₄ j))

/-- Ricci components and every spatial derivative converge, even at moving
spatial points. The positions vary with the scale and with time. -/
theorem ricciTensor_jetsConverge (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) (v w : Cart) :
    JetsConverge L p x (fun i y => ricciTensor (g i) y v w) (fun y => ricciTensor G y v w) := by
  simp_rw [ricci_in_coordinates]
  exact JetsConverge.sum Finset.univ fun i _ => JetsConverge.sum Finset.univ fun j _ =>
    (invGram_component_jets hg i j).smul (metricRm04_jetsConverge hg (e₄ i) v w (e₄ j))

private theorem scalar_in_coordinates (m : Metric₄) (x : Cart) :
    metricScalarAt m x = ∑ i, ∑ j, inverseBasisGram (x := x) m b₄ i j *
      ricciTensor m x (e₄ i) (e₄ j) := by
  rw [metricScalarAt, metricTracePair0SAt_eq_sum_basis m b₄ _ (basisGram_inverse m b₄)]
  simp only [metricRicciAt_apply_eq_ricciTensor]
  rfl

/-- In particular the spatial gradient needed in the normal-clock defect
converges in all fixed Euclidean test directions. -/
theorem scalar_jetsConverge (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) :
    JetsConverge L p x (fun i => metricScalarAt (g i)) (metricScalarAt G) := by
  change JetsConverge L p x (fun i y => metricScalarAt (g i) y) (fun y => metricScalarAt G y)
  simp_rw [scalar_in_coordinates]
  exact JetsConverge.sum Finset.univ fun i _ => JetsConverge.sum Finset.univ fun j _ =>
    (invGram_component_jets hg i j).smul (ricciTensor_jetsConverge hg (e₄ i) (e₄ j))

end BryantLaw
