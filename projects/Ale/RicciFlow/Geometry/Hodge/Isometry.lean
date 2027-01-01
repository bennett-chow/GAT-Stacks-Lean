/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.L2Pairing
import RicciFlow.Geometry.Integration.Isometry
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # Natural normalized form pairings under smooth metric isometries

Pointwise orthonormal bases are transported by the actual derivative. No
global frame, orientation or change to the original form norms is required.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
open Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
  (hmetric : ∀ x v w,
    g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)

include hmetric in
/-- Genuine isometric pullback preserves the actual normalized form metric
pointwise in every degree. -/
theorem normalizedMetric_inner_pullback_of_isometry {k : ℕ}
    (α β : DifferentialForm I M k) (x : M) :
    (normalizedMetric g k).inner x ((pullback Φ Φ.contMDiff α) x)
      ((pullback Φ Φ.contMDiff β) x) =
        (normalizedMetric g k).inner (Φ x) (α (Φ x)) (β (Φ x)) := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  let e := Φ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  let c := b.map e.toLinearEquiv
  have hc (i) : c i = mfderiv I I Φ x (b i) := by
    change e (b i) = _
    exact congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I (Φ x) => A (b i))
      (Φ.mfderivToContinuousLinearEquiv_coe (x := x) (by simp))
  have hco : ∀ i j, g.inner (Φ x) (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    rw [hc, hc, hmetric, hb]
  rw [normalizedMetric_inner_eq_sum g k x b hb,
    normalizedMetric_inner_eq_sum g k (Φ x) c hco]
  simp only [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, hc,
    Function.comp_def]

variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hmetric in
/-- The actual integrated normalized form pairing is preserved by genuine
smooth metric isometries, without an orientation hypothesis. -/
theorem l2Pairing_pullback_of_isometry {k : ℕ} (α β : DifferentialForm I M k) :
    l2Pairing g k (pullback Φ Φ.contMDiff α) (pullback Φ Φ.contMDiff β) =
      l2Pairing g k α β := by
  simp only [l2Pairing_apply]
  have hm := measurePreserving_riemannianVolume_of_metric_isometry g Φ hmetric
  calc
    _ = ∫ x, (normalizedMetric g k).inner (Φ x) (α (Φ x)) (β (Φ x))
        ∂riemannianVolumeMeasure I M g :=
      integral_congr_ae (Filter.Eventually.of_forall fun x =>
        normalizedMetric_inner_pullback_of_isometry g Φ hmetric α β x)
    _ = _ := hm.integral_comp Φ.toHomeomorph.measurableEmbedding
      (fun x => (normalizedMetric g k).inner x (α x) (β x))

end DifferentialGeometry.DifferentialForm
