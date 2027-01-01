/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjector

/-! # Control of the projective matrix along a possibly singular lift -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open Metric

/-- Local derivative control for the normalized matrix.
Strictness is needed only in directions tangent to the chart.
The derivative of the lift may have an arbitrary kernel. -/
def nativeDiscProjectorMarginContract : Prop :=
  ∀ {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype β]
    (Z : E → β → ℂ) (k : β) (P : (β → ℂ) → ℝ) (U : Set E) (x : E),
    IsOpen U → x ∈ U → AnalyticOnNhd ℂ Z U → (∀ z ∈ U, Z z k = 1) →
    (∀ z ∈ U, ContDiffAt ℝ 2 P (Z z)) →
    (∀ w, w k = 0 → w ≠ 0 → 0 < nativeDiscLevi P (Z x) w) →
    ∃ (V : Set E) (r : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < r ∧
      ∀ c ∈ Ioc (0 : ℝ) r, ∀ z ∈ V, ∀ v,
        c * ‖fderiv ℝ (nativeDiscProjector ∘ Z) z v‖ ^ 2 ≤
          nativeDiscLevi (P ∘ Z) z v

open private ambient_levi_continuous from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAmbientMargin

private lemma projector_line_bound {β : Type*} [Fintype β] (k : β) (P : (β → ℂ) → ℝ)
    (y : β → ℂ) (c : ℝ)
    (h : ∀ w ∈ sphere (0 : β → ℂ) 1, w k = 0 →
      c * ‖fderiv ℝ nativeDiscProjector y w‖ ^ 2 < nativeDiscLevi P y w)
    (w : β → ℂ) (hw : w k = 0) :
    c * ‖fderiv ℝ nativeDiscProjector y w‖ ^ 2 ≤ nativeDiscLevi P y w := by
  by_cases he : w = 0
  · simp [he, nativeDiscLevi]
  let a := ‖w‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr he)
  have hs : a • w ∈ sphere (0 : β → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)
  have hm := h _ hs (by simp [hw])
  have hscale : nativeDiscLevi P y (a • w) = a ^ 2 * nativeDiscLevi P y w := by
    unfold nativeDiscLevi
    rw [smul_comm Complex.I a w]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  rw [hscale, map_smul, norm_smul, Real.norm_of_nonneg ha.le, mul_pow, mul_left_comm] at hm
  exact le_of_mul_le_mul_left hm.le (pow_pos ha 2)

/-- Compare before pullback, where the potential has strictly
positive Levi form on the normalized tangent hyperplane. -/
theorem native_disc_projector_margin : nativeDiscProjectorMarginContract := by
  intro E β _ _ _ Z k P U x ho hx hz h₁ hp hpos
  have hd (z) (h : z ∈ U) := (native_disc_projector (Z z) k
    ((h₁ z h).trans_ne one_ne_zero)).1
  let K := sphere (0 : β → ℂ) 1 ∩ {w | w k = 0}
  have hk : IsCompact K :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply k) continuous_const)
  let A := {p : (E × ℝ) × (β → ℂ) |
    p.1.2 * ‖fderiv ℝ nativeDiscProjector (Z p.1.1) p.2‖ ^ 2 < nativeDiscLevi P (Z p.1.1) p.2}
  have hsub : {(x, (0 : ℝ))} ×ˢ K ⊆ interior A := by
    rintro ⟨p, w⟩ ⟨(rfl : p = (x, (0 : ℝ))), hw⟩
    have hc := (hz x hx).continuousAt
    have ht : ContinuousAt (fun p : (E × ℝ) × (β → ℂ) => p.1.1) ((x, (0 : ℝ)), w) :=
      (continuous_fst.comp continuous_fst).continuousAt
    have hv : ContinuousAt (fun p : (E × ℝ) × (β → ℂ) => p.2) ((x, (0 : ℝ)), w) :=
      continuous_snd.continuousAt
    have hh := ((hd x hx).fderiv_right (m := 0) (by simp)).continuousAt
    have hL := (continuous_snd.comp continuous_fst).continuousAt.mul
      (((hh.comp_of_eq (hc.comp_of_eq ht rfl) rfl).clm_apply hv).norm.pow 2)
    apply mem_interior_iff_mem_nhds.mpr
    apply hL.eventually_lt (ambient_levi_continuous Z P x w hc (hp x hx))
    simpa using hpos w hw.2 (Metric.ne_of_mem_sphere hw.1 one_ne_zero)
  obtain ⟨V, W, hV, _, hi, hj, ht⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hsub
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hV _ (hi (mem_singleton _))
  refine ⟨ball x r ∩ U, r / 2, isOpen_ball.inter ho, ⟨mem_ball_self hr, hx⟩,
    inter_subset_right, half_pos hr, ?_⟩
  intro c hcr z hz' v
  have hm : (z, c) ∈ ball (x, (0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hz'.1, ?_⟩
    simpa [Real.dist_eq, abs_of_pos hcr.1] using hcr.2.trans_lt (half_lt_self hr)
  have ha := hz z hz'.2
  rw [(native_disc_pullback Z P z ha.contDiffAt (hp z hz'.2)).2,
    fderiv_comp z ((hd z hz'.2).differentiableAt (by simp))
      (ha.differentiableAt.restrictScalars ℝ),
    ha.differentiableAt.fderiv_restrictScalars ℝ]
  apply projector_line_bound k
  · intro w hw hw'
    change ((z, c), w) ∈ A
    exact interior_subset (ht (show ((z, c), w) ∈ V ×ˢ W from ⟨hs hm, hj ⟨hw, hw'⟩⟩))
  · let π₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) k
    have he : π₀ ∘ Z =ᶠ[𝓝 z] Function.const E (1 : ℂ) :=
      (ho.eventually_mem hz'.2).mono (fun y hy => h₁ y hy)
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp z π₀.differentiableAt ha.differentiableAt, π₀.fderiv, fderiv_const] at hd
    exact DFunLike.congr_fun hd v

end DifferentialGeometry.PDE.RicciFlow
end
