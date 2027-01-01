/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MetricJetLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingTensorForm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.PuncturedTensor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.Normalization

/-! # Limits of intrinsic level norms in the moving charts -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- The Hilbert--Schmidt square of a two-tensor in arbitrary, possibly
nonorthogonal, coordinates. -/
def matrixTensorNormSq {κ : Type*} [Fintype κ] [DecidableEq κ] (G A : Matrix κ κ ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, G⁻¹ i k * G⁻¹ j l * A i j * A k l

theorem matrixTensorNormSq_tendsto {κ ι : Type*} [Fintype κ] [DecidableEq κ] {L : Filter ι}
    {G A : ι → Matrix κ κ ℝ} {G₀ A₀ : Matrix κ κ ℝ} (hG : Tendsto G L (𝓝 G₀))
    (hA : Tendsto A L (𝓝 A₀)) (hd : G₀.det ≠ 0) :
    Tendsto (fun i => matrixTensorNormSq (G i) (A i)) L (𝓝 (matrixTensorNormSq G₀ A₀)) := by
  have hInv : ContinuousAt Ring.inverse G₀.det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by funext a; exact Ring.inverse_eq_inv a]
    exact continuousAt_inv₀ hd
  have hI := (continuousAt_matrix_inv _ hInv).tendsto.comp hG
  have hi k l := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hI k) l
  have ha k l := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA k) l
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun l _ => (((hi i k).mul (hi j l)).mul (ha i j)).mul (ha k l)

omit [T3Space M] in
theorem normSq_eq_matrixTensorNormSq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : SmoothRiemannianMetric I₄ M) (x : M) (b : Module.Basis κ ℝ (TangentSpace I₄ x))
    (A : Tensor0SSpace 2 I₄ x) :
    normSq0S g x 2 A =
      matrixTensorNormSq (basisGram g b) (Matrix.of fun i j => A (vec2 (I := I₄) (b i) (b j))) := by
  exact normSq0S_two_eq_coord g x b (inverseBasisGram g b) (basisGram_inverse g b) A

/-- Fixed Euclidean coordinates on either the punctured cylinder or a valid rescaled chart. -/
def formMatrix (B : CartesianBilinear) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => B (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

theorem formMatrix_tendsto {ι : Type*} {L : Filter ι} {B : ι → CartesianBilinear}
    {B₀ : CartesianBilinear} (h : Tendsto B L (𝓝 B₀)) :
    Tendsto (fun i => formMatrix (B i)) L (𝓝 (formMatrix B₀)) := by
  apply tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => ?_
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let T := (ContinuousLinearMap.apply ℝ ℝ (e l)).comp
    (ContinuousLinearMap.apply ℝ CartesianCovector (e k))
  exact T.continuous.continuousAt.tendsto.comp h

theorem polarCylinderMetricForm_det_ne {t : ℝ} {y : Cart} (ht : t < 1) (hy : y ≠ 0) :
    (formMatrix (polarCylinderMetricForm t y)).det ≠ 0 := by
  let x : puncturedBlowdown := ⟨y,hy⟩
  let G := puncturedShrinkingMetric t ht
  let b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h : formMatrix (polarCylinderMetricForm t y) = basisGram G b := by
    ext i j
    exact (polarCylinderMetricForm_apply ht hy _ _).trans
      (puncturedShrinkingMetric_inner ht x _ _).symm
  rw [h]
  exact basisGram_det_ne_zero G b

/-- Equality with the soliton norm at the point represented by the moving chart.
This includes the exact parabolic scaling and the tensor amplitude. -/
theorem moving_normSq_matrix (C : NormalEndChart g f) {r t m : ℝ} {y : Cart}
    (hr : 0 < r) (hy : y ≠ 0) (h : C.start < movingHeight r t (Real.log ‖y‖)) (A : Two) :
    matrixTensorNormSq (formMatrix (polarGramModel C r t y))
      (formMatrix (normalMovingForm C r m t A y))
      = (r*m)^2 * normSq0S g (normalMovingMap C r t y) 2 (A (normalMovingMap C r t y)) := by
  let Φ := normalMovingChart C r t hr
  let P := (nonempty_pullbackGerm Φ (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • A)
    (isCompact_singleton (x := y))
    (singleton_subset_iff.mpr (mem_normalMovingChart C hr hy h))).some
  have hyP : y ∈ P.region := P.covers (mem_singleton _)
  let b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ y) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hg : formMatrix (polarGramModel C r t y) = basisGram P.metric b := by
    ext i j
    exact congrArg (fun B : CartesianBilinear => B (b i) (b j))
      ((P.euclideanGram_agrees C hr hyP).self_of_nhds.symm)
  have he : formMatrix (normalMovingForm C r m t A y) =
      Matrix.of (fun i j => P.tensor y (vec2 (I := I₄) (b i) (b j))) := by
    ext i j
    exact (normalMovingForm_apply ..).trans (P.normal_tensor C hr hyP (b i) (b j))
  rw [hg,he, ← normSq_eq_matrixTensorNormSq]
  have hN := P.normSq_scaled_iterCov hr m 0 hyP
  change normSq0S P.metric y 2 (P.tensor y) = r^(2+0) * m^2 * _ at hN
  rw [mul_pow]
  exact hN

end BryantLaw
