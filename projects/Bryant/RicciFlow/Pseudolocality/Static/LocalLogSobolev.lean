/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.NonnegativeLogSobolev
import RicciFlow.Analysis.Manifold.AbsoluteValueEnergy

/-! # Exact local logarithmic Sobolev for arbitrary real compact tests -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Pseudolocality.Static
open RicciFlow.Analysis.Manifold RicciFlow.Analysis.Integration.Measure
open RicciFlow.Geometry.Comparison.Isoperimetry RicciFlow.Geometry.Manifold
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact local logarithmic Sobolev inequality for every real compactly
supported chartwise locally Lipschitz test. The original positive isoperimetric
constant is retained, including signed and zero tests without ambient
completeness or a positive-mass assumption. -/
theorem local_logSobolev (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) {U : Set M}
    (hiso : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      ENNReal.ofReal K * (riemannianVolumeMeasure (I := I) (M := M) g Ω) ^ n ≤
        boundaryArea g Ω ^ (n + 1))
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (hU : IsOpen U) (hs : tsupport f ⊆ U) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    4 * τ * (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) -
      (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ) +
      (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) ≥
      (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 * Real.log (4 * Real.pi * τ) +
        Real.log (K / (euclideanConstant (n + 1)).toReal)) * (∫ x, f x ^ 2 ∂μ) := by
  have ha (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun y => |f y|) ∘ (extChartAt I α).symm) := locallyLipschitzOn_abs (hf α)
  have hsupport : tsupport (fun y => |f y|) ⊆ tsupport f := by
    apply closure_mono
    intro x hx hz
    exact hx (by simp only [hz, abs_zero])
  have hca := hc.of_isClosed_subset (isClosed_tsupport _) hsupport
  have h := local_logSobolev_of_nonneg_locallyLipschitz g hn hK hτ hiso ha hca hU
    (hsupport.trans hs) (fun x => abs_nonneg (f x))
  have he := integral_congr_ae (ae_gradient_energy_abs_eq g hf)
  dsimp only at h
  simp only [sq_abs] at h
  rwa [he] at h

/-- The exact source C1 isoperimetric hypothesis gives the same local inequality
with correction log(1-delta), by restriction to connected smooth tests. -/
theorem local_logSobolev_of_almostEuclideanOn (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ τ : ℝ} (hδ : δ < 1) (hτ : 0 < τ) {U : Set M}
    (hiso : AlmostEuclideanOn g δ U) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (hU : IsOpen U) (hs : tsupport f ⊆ U) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    4 * τ * (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) -
      (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ) +
      (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) ≥
      (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 * Real.log (4 * Real.pi * τ) +
        Real.log (1 - δ)) * (∫ x, f x ^ 2 ∂μ) := by
  have hcpos := euclideanConstant_toReal_pos (Nat.succ_pos n)
  have hK : 0 < (1 - δ) * (euclideanConstant (n + 1)).toReal :=
    mul_pos (sub_pos.mpr hδ) hcpos
  have hi : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      ENNReal.ofReal ((1 - δ) * (euclideanConstant (n + 1)).toReal) *
        (riemannianVolumeMeasure (I := I) (M := M) g Ω) ^ n ≤
          boundaryArea g Ω ^ (n + 1) := by
    intro Ω ho hp hr hcompact hsub
    have h := hiso.smoothTestIsoperimetryOn Ω ho hp hr hcompact hsub
    unfold IsoperimetricInequality at h
    simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel,
      ENNReal.ofReal_mul (sub_nonneg.mpr hδ.le),
      ENNReal.ofReal_toReal (RicciFlow.Analysis.Rearrangement.euclideanConstant_ne_top (n + 1))]
      using h
  have h := local_logSobolev g hn hK hτ hi hf hc hU hs
  dsimp only at h
  rwa [mul_div_cancel_right₀ _ hcpos.ne'] at h

end RicciFlow.Pseudolocality.Static
