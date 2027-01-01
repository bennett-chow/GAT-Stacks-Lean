/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowInitialGeometrySplit
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricTimeVariationProof
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Child IG1b: pointwise metric drift under small curvature

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294. This file proves the generic child `RicciFlowPointwiseMetricDriftStatement`
(`WeakBckwdsDevFinalWindowInitialGeometrySplit.lean`).

*Proof.* Fix `q` and a tangent vector `w ≠ 0`. On the regular slab `[a, b]` the Ricci flow
equation gives `∂ₛ g(s)(w, w) = -2 Ric(s)(w, w)`
(`ClosedUnitRicciSource.hasDerivAt_inner_ricci`), and
`|Ric(w, w)| ≤ (n - 1) |Rm| g(w, w)` (`abs_ricciTensor_le_pred_mul_rmNorm`). Hence
`|∂ₛ log g(s)(w, w)| ≤ 2 n κ`, and over a slab of length `≤ 2` the logarithm moves by at most
`4 n κ`. The model change to `ℝ^{dim E}` is the pullback along a fixed diffeomorphism, so the
model-changed quadratic forms are `g(s)(w, w)` for one fixed `w`. The scalar clause is
pointwise: `|R| ≤ n² |Rm|` (`scalar_abs_le_rm`), and `|Rm|` is unchanged by the model change.

* `ricciFlow_pointwise_log_drift`: the logarithmic drift bound at a fixed vector;
* `ricciFlowPointwiseMetricDrift`: the child, with `κ = min(λ, 1) / (8 (n + 1)²)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `|Rm|` of a row is the curvature norm of the metric at that time. -/
theorem weakBckwdsDevRmNorm_eq_curvatureNorm (X : ClosedUnitRicciSource.{u} E) (s : ℝ)
    (q : X.data.M) :
    weakBckwdsDevRmNorm X s q =
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) q := by
  simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
    SolutionFamily.rm04, metricRm04_apply]

/-- **Logarithmic drift at a fixed vector.** If `|Rm|(s, x) ≤ κ` on a regular slab `[a, b]`,
then `|log g(b)(w, w) - log g(a)(w, w)| ≤ 2 n κ (b - a)` for every `w ≠ 0`. -/
theorem ricciFlow_pointwise_log_drift (X : ClosedUnitRicciSource.{u} E) {a b κ : ℝ}
    (hab : a ≤ b) (hreg : Icc a b ⊆ X.domain.regular) (x : X.data.M)
    (hRm : ∀ s ∈ Icc a b, weakBckwdsDevRmNorm X s x ≤ κ)
    (w : TangentSpace 𝓘(ℝ, E) x) (hw : w ≠ 0) :
    |Real.log ((X.data.S.base.metric b).inner x w w) -
        Real.log ((X.data.S.base.metric a).inner x w w)| ≤
      2 * ((Module.finrank ℝ E : ℝ) * κ) * (b - a) := by
  set g := X.data.S.base.metric with hg
  have hpos : ∀ t, 0 < (g t).inner x w w := fun t => (g t).pos x w hw
  have hderiv : ∀ y ∈ Icc a b, HasDerivWithinAt (fun t => Real.log ((g t).inner x w w))
      (-2 * ricciTensor (g y) x w w / (g y).inner x w w) (Icc a b) y := fun y hy =>
    ((X.hasDerivAt_inner_ricci (hreg hy) x w w).log (hpos y).ne').hasDerivWithinAt
  have hbound : ∀ y ∈ Icc a b, ‖-2 * ricciTensor (g y) x w w / (g y).inner x w w‖ ≤
      2 * ((Module.finrank ℝ E : ℝ) * κ) := by
    intro y hy
    have hfy := hpos y
    have hric := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm (g y) x w
    have hrm : Real.sqrt (normSq0S (g y) x 4 (metricRm04At (g y) x)) ≤ κ := by
      have h := hRm y hy
      rwa [weakBckwdsDevRmNorm_eq_curvatureNorm] at h
    have hsq0 := Real.sqrt_nonneg (normSq0S (g y) x 4 (metricRm04At (g y) x))
    have hn0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    have hκ0 : 0 ≤ κ := hsq0.trans hrm
    have hc : ((Module.finrank ℝ E : ℝ) - 1) *
        Real.sqrt (normSq0S (g y) x 4 (metricRm04At (g y) x)) ≤
        (Module.finrank ℝ E : ℝ) * κ := by
      calc _ ≤ (Module.finrank ℝ E : ℝ) *
            Real.sqrt (normSq0S (g y) x 4 (metricRm04At (g y) x)) :=
            mul_le_mul_of_nonneg_right (by linarith) hsq0
        _ ≤ _ := mul_le_mul_of_nonneg_left hrm hn0
    have hric' : |ricciTensor (g y) x w w| ≤ (Module.finrank ℝ E : ℝ) * κ * (g y).inner x w w :=
      hric.trans (mul_le_mul_of_nonneg_right hc hfy.le)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hfy, div_le_iff₀ hfy, abs_mul]
    norm_num
    linarith
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt

/-- Exponential bounds from a logarithmic bound on two positive numbers. -/
theorem exp_bounds_of_abs_log_sub_le {A B R : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : |Real.log B - Real.log A| ≤ R) :
    Real.exp (-R) * A ≤ B ∧ B ≤ Real.exp R * A := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · calc Real.exp (-R) * A = Real.exp (-R + Real.log A) := by
          rw [Real.exp_add, Real.exp_log hA]
      _ ≤ Real.exp (Real.log B) := Real.exp_le_exp.mpr (by linarith)
      _ = B := Real.exp_log hB
  · calc B = Real.exp (Real.log B) := (Real.exp_log hB).symm
      _ ≤ Real.exp (R + Real.log A) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp R * A := by rw [Real.exp_add, Real.exp_log hA]

/-- **Child IG1b, proved.** See the module docstring. -/
theorem ricciFlowPointwiseMetricDrift : RicciFlowPointwiseMetricDriftStatement.{u} E := by
  intro lam hlam
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set m : ℝ := min lam 1 with hm
  have hm0 : 0 < m := lt_min hlam one_pos
  have hml : m ≤ lam := min_le_left _ _
  have hm1 : m ≤ 1 := min_le_right _ _
  have hD : 0 < 8 * (n + 1) ^ 2 := by positivity
  refine ⟨m / (8 * (n + 1) ^ 2), div_pos hm0 hD, ?_⟩
  intro X a b hab hlen hreg q hRm
  set κ := m / (8 * (n + 1) ^ 2) with hκ
  have hκ0 : 0 ≤ κ := (div_pos hm0 hD).le
  have hκD : κ * (8 * (n + 1) ^ 2) = m := div_mul_cancel₀ m hD.ne'
  have hnκ : n * κ ≤ m / 8 := by nlinarith
  have hn2κ : n ^ 2 * κ ≤ m / 8 := by nlinarith
  have hnκ0 : 0 ≤ n * κ := mul_nonneg hn0 hκ0
  refine ⟨fun v => ?_, ?_⟩
  · set Φ := modelChangeDiffeomorph E X.data.M
    have hin : ∀ s, (modelChangedMetric (X.data.S.base.metric s)).inner
        (q : ModelChanged E X.data.M) v v =
        (X.data.S.base.metric s).inner (Φ q) (mfderiv (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) Φ q v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) Φ q v) := fun s =>
      Diffeomorph.pullbackMetricCross_inner _ _ _ _ _
    rw [hin a, hin b]
    set w := mfderiv (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) Φ q v
    by_cases hw : w = 0
    · have h0 : ∀ s, (X.data.S.base.metric s).inner (Φ q) w w = 0 := by
        intro s
        rw [hw, ((X.data.S.base.metric s).inner (Φ q)).map_zero]
        rfl
      rw [h0 a, h0 b, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    have hlog := ricciFlow_pointwise_log_drift X hab hreg (Φ q) hRm w hw
    have hlog' : |Real.log ((X.data.S.base.metric b).inner (Φ q) w w) -
        Real.log ((X.data.S.base.metric a).inner (Φ q) w w)| ≤ 4 * (n * κ) :=
      hlog.trans (by nlinarith)
    obtain ⟨hlo, hhi⟩ := exp_bounds_of_abs_log_sub_le ((X.data.S.base.metric a).pos _ w hw)
      ((X.data.S.base.metric b).pos _ w hw) hlog'
    have hA0 : 0 ≤ (X.data.S.base.metric a).inner (Φ q) w w :=
      ((X.data.S.base.metric a).pos _ w hw).le
    have hx1 : |4 * (n * κ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hup : Real.exp (4 * (n * κ)) ≤ 1 + lam := by
      have h := (abs_le.mp (Real.abs_exp_sub_one_le hx1)).2
      rw [abs_of_nonneg (by positivity)] at h
      linarith
    have hdn : 1 - lam ≤ Real.exp (-(4 * (n * κ))) := by
      have h := Real.add_one_le_exp (-(4 * (n * κ)))
      linarith
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hdn hA0) hlo,
      le_trans hhi (mul_le_mul_of_nonneg_right hup hA0)⟩
  · have hs := scalar_abs_le_rm (modelChangedMetric (X.data.S.base.metric b))
      (q : ModelChanged E X.data.M)
    have hcn : Real.sqrt (normSq0S (modelChangedMetric (X.data.S.base.metric b))
        (q : ModelChanged E X.data.M) 4
        (metricRm04At (modelChangedMetric (X.data.S.base.metric b))
          (q : ModelChanged E X.data.M))) = weakBckwdsDevRmNorm X b q := by
      rw [weakBckwdsDevRmNorm_eq_curvatureNorm]
      exact curvatureNorm_modelChanged (X.data.S.base.metric b) q
    have hs' : |metricScalarAt (modelChangedMetric (X.data.S.base.metric b))
        (q : ModelChanged E X.data.M)| ≤ n ^ 2 * weakBckwdsDevRmNorm X b q := by
      refine hs.trans_eq ?_
      rw [hcn]
      congr 2
      rw [hn]
      exact congrArg _ (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))
    have hb : weakBckwdsDevRmNorm X b q ≤ κ := hRm b (right_mem_Icc.mpr hab)
    have h2 : n ^ 2 * weakBckwdsDevRmNorm X b q ≤ n ^ 2 * κ :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg n)
    have h3 := (abs_le.mp hs').1
    linarith

end RicciFlow.Bamler.Structure
