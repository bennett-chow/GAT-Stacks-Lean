/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.NormLimit
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciNaturalityCross

/-! # Exact identification of the corrected Hilbert norm on the genuine product -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)

local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Φ" => logPolarCylinderDiffeomorph

/-- Ricci bilinear form for the shrinking product in punctured polar coordinates. -/
def polarCylinderRicciForm (t : ℝ) (ht : t < 1) (x : puncturedBlowdown) : CartesianBilinear :=
  tangentBilinearFormToModel x (ricciTensor (puncturedShrinkingMetric t ht) x)

theorem polarCylinderRicciForm_apply (t : ℝ) (ht : t < 1) (x : puncturedBlowdown) (u v : Cart) :
    polarCylinderRicciForm t ht x u v = ricciTensor (puncturedShrinkingMetric t ht) x u v := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact Ricci correction in the product and punctured gauges for any coefficient. -/
theorem fromPuncturedTensor_normSq_corrected
    (U : Tensor0SField (I := I₄) (M := puncturedBlowdown) ∞ 2)
    {t : ℝ} (ht : t < 1) (q : RoundLink × ℝ) (c : ℝ) :
    let G := puncturedShrinkingMetric t ht
    let g := roundShrinkingMetric t ht
    normSq0S g q 2 (fromPuncturedTensor U q - c • metricRicciAt g q) =
      normSq0S G (Φ q) 2 (U (Φ q) - c • metricRicciAt G (Φ q)) := by
  let G := puncturedShrinkingMetric t ht
  let g := Diffeomorph.pullbackMetricCross G Φ
  let Q := Φ q
  dsimp only
  rw [← puncturedShrinkingMetric_pullback ht]
  obtain ⟨b,hb⟩ := exists_orthonormal_basis (Diffeomorph.pullbackMetricCross G Φ) q
  have he (V : Fin 2 → TangentSpace P q) :
      (fromPuncturedTensor U q - c • metricRicciAt g q) V =
        (U Q - c • metricRicciAt G Q) (fun j => mfderiv P I₄ Φ q (V j)) := by
    have hv : V = vec2 (I := P) (V 0) (V 1) := by funext j; fin_cases j <;> rfl
    have hw : (fun j => mfderiv P I₄ Φ q (V j)) = vec2 (I := I₄)
        (mfderiv P I₄ Φ q (V 0)) (mfderiv P I₄ Φ q (V 1)) := by funext j; fin_cases j <;> rfl
    change fromPuncturedTensor U q V - c * metricRicciAt g q V =
      U Q _ - c * metricRicciAt G Q _
    rw [hw,hv,fromPuncturedTensor_eval,metricRicciAt_apply_eq_ricciTensor,
      metricRicciAt_apply_eq_ricciTensor]
    exact congrArg (fun a => _ - c * a) (ricciTensor_pullbackCross G Φ q (V 0) (V 1))
  exact normSq0S_pullbackCross_eval_of_orthonormal G Φ q 2 b hb
    (fromPuncturedTensor U q - c • metricRicciAt g q) (U Q - c • metricRicciAt G Q) he

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic corrected norm in the product is exactly the finite matrix
formula for the limiting Euclidean bilinear form, including at moving angles. -/
theorem product_normSq_matrix (U : ℝ → Cart → CartesianBilinear) {t : ℝ} (ht : t < 1)
    (hs : ContDiffOn ℝ ∞ (U t) (puncturedBlowdown : Set Cart)) (q : RoundLink × ℝ) (c : ℝ) :
    let y := Φ q
    let G := polarCylinderMetricForm t (y : Cart)
    let V := polarCylinderRicciForm t ht y
    let A := fromPuncturedTensor (puncturedTensorAt U t)
    let g := roundShrinkingMetric t ht
    normSq0S g q 2 (A q - c • metricRicciAt g q) =
      matrixTensorNormSq (formMatrix G) (formMatrix (U t y - c • V)) := by
  dsimp only
  rw [fromPuncturedTensor_normSq_corrected, puncturedTensorAt_eq U hs]
  let y := Φ q
  let g := puncturedShrinkingMetric t ht
  let b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ y) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [normSq_eq_matrixTensorNormSq (puncturedShrinkingMetric t ht) (Φ q) b]
  congr 1
  · ext i j
    exact (puncturedShrinkingMetric_inner ht y (b i) (b j)).trans
      (polarCylinderMetricForm_apply ht y.property _ _).symm
  · ext i j
    change puncturedTensor (U t) hs y (vec2 (I := I₄) (b i) (b j)) -
      c * metricRicciAt g y (vec2 (I := I₄) (b i) (b j)) = _
    exact congrArg₂ (fun a b => a - c*b) (puncturedTensor_apply (U t) hs y
      (vec2 (I := I₄) (x := y) (b i) (b j))) (metricRicciAt_apply_eq_ricciTensor g y (b i) (b j))

end BryantLaw
