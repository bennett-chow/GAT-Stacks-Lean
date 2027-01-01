/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Isoperimetry.ChartConstants
import RicciFlow.Geometry.Manifold.RegularBoundaryChart
import DifferentialGeometry.Geometry.Metric.Euclidean

/-!
# C1 Euclidean isoperimetry implies isoperimetry inside controlled charts

The sharp Euclidean theorem is an explicit premise here, proved in EuclideanC1. All
coordinate, regular-boundary, area, volume and dimensional-loss steps are proved.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison.Isoperimetry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The classical sharp Euclidean C1 isoperimetric theorem needed by this route.
This is a named proof obligation, not an axiom or a proved declaration. -/
def EuclideanC1Isoperimetric (n : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsOpen S → IsPreconnected S →
    HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 S → IsCompact (closure S) →
    IsoperimetricInequality (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) 0 S

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual source-domain class and ENNReal area-volume measures transfer
through a controlled normal chart. The Euclidean input remains explicit. -/
theorem isoperimetricInequality_of_controlled_chart
    (hEuclidean : EuclideanC1Isoperimetric n)
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (EuclideanSpace ℝ (Fin n)) M ∞)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
        g.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v) ∧
      g.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v) ≤
        (1 + η) ^ 2 * ‖v‖ ^ 2)
    (hloss : ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 + η) ^ (n * (n - 1)) *
      ENNReal.ofReal (1 / (1 - η)) ^ (n * (n - 1)) ≤ 1)
    {Ω : Set M} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hregular : HasRegularBoundary I 1 Ω) (hK : IsCompact (closure Ω))
    (hΩtarget : closure Ω ⊆ Φ.target) : IsoperimetricInequality g δ Ω := by
  let S := Φ.symm '' Ω
  have hsub : Ω ⊆ Φ.target := subset_closure.trans hΩtarget
  have hcl : closure S = Φ.symm '' closure Ω :=
    (image_closure_of_isCompact hK (Φ.symm.contMDiffOn_toFun.continuousOn.mono hΩtarget)).symm
  have hKS : IsCompact (closure S) := by
    rw [hcl]
    exact hK.image_of_continuousOn (Φ.symm.contMDiffOn_toFun.continuousOn.mono hΩtarget)
  have hS : closure S ⊆ Φ.source := by
    rw [hcl]
    rintro y ⟨x, hx, rfl⟩
    exact Φ.map_target (hΩtarget hx)
  have hopen : IsOpen S := image_opens_isOpen Φ.symm (U := ⟨Ω, hΩ⟩) hsub
  have hconnS : IsPreconnected S := hconn.image _ (Φ.symm.contMDiffOn_toFun.continuousOn.mono hsub)
  have hregS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 S :=
    hregular.image_partialDiffeomorph Φ.symm hK hΩtarget
  have hiso := hEuclidean S hopen hconnS hregS hKS
  have himage : Φ '' S = Ω := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have hb : Φ.toPartialEquiv (Φ.symm.toPartialEquiv z) = z := Φ.right_inv (hsub hz)
      simpa only [hb] using hz
    · intro hx
      exact ⟨Φ.symm x, ⟨x, hx, rfl⟩, Φ.right_inv (hsub hx)⟩
  have heuc (x v : EuclideanSpace ℝ (Fin n)) :
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))).inner x v v = ‖v‖ ^ 2 := by
    exact real_inner_self_eq_norm_sq v
  rw [← himage]
  apply isoperimetricInequality_image_of_metric_comparison
    (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) g Φ
    ⟨Φ.source, Φ.open_source⟩ (fun _ h => h) (by linarith : 0 < 1 + η)
    (by positivity : 0 < 1 / (1 - η)) _ _ hloss hKS hS hiso
  · intro x hx v
    rw [heuc x v]
    exact (hmetric x hx v).2
  · intro x hx v
    rw [heuc x v]
    let w : EuclideanSpace ℝ (Fin n) := v
    have hl := (hmetric x hx w).1
    have hp : 0 < (1 - η) ^ 2 := sq_pos_of_pos (by linarith)
    have hh : ‖w‖ ^ 2 ≤
        g.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v) / (1 - η) ^ 2 :=
      (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hl)
    have heq (a : ℝ) : a / (1 - η) ^ 2 = (1 / (1 - η)) ^ 2 * a := by
      field_simp
    rw [heq] at hh
    exact hh

/-- All original C1 test domains in a relatively compact chart subregion are
covered, including those whose closure meets that subregion's boundary. -/
theorem almostEuclideanOn_of_controlled_chart
    (hEuclidean : EuclideanC1Isoperimetric n)
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (EuclideanSpace ℝ (Fin n)) M ∞)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
        g.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v) ∧
      g.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ x v) ≤
        (1 + η) ^ 2 * ‖v‖ ^ 2)
    (hloss : ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 + η) ^ (n * (n - 1)) *
      ENNReal.ofReal (1 / (1 - η)) ^ (n * (n - 1)) ≤ 1)
    {U : Set M} (hK : IsCompact (closure U)) (hU : closure U ⊆ Φ.target) :
    AlmostEuclideanOn g δ U := by
  intro Ω hΩ hconn hregular hsub
  exact isoperimetricInequality_of_controlled_chart hEuclidean g Φ hη hη1 hmetric hloss
    hΩ hconn hregular (hK.of_isClosed_subset isClosed_closure (closure_mono hsub))
      ((closure_mono hsub).trans hU)

end RicciFlow.Geometry.Comparison.Isoperimetry
