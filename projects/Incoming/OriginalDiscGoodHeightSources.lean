/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGoodHeight
import OriginalDiscDivisorSizeSources

/-! # Adapted center with the actual reference comparison -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The same density, discrepancy factors, reference form,
and scalar speed give both center comparisons. The clock
offset is the speed bound plus the real dimension. -/
def nativeDiscAdaptedCenterContract : Prop :=
  ∀ (c m D : ℝ), 0 < c → 0 < m → 0 ≤ D →
    ∃ κ : ℝ, 0 < κ ∧
    ∀ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [Fintype ι] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (G h : E →L[ℝ] E →L[ℝ] ℝ) (φ : ℝ → E → ℝ) (l q : E → ℝ)
      (r a : ι → ℝ) (p : E) (t C A W K V v R Z : ℝ),
      0 ≤ t → |φ t p| ≤ C → l p ≤ 0 → 0 < q p → q p ≤ ∏ i, r i →
      ContDiffAt ℝ 2 (φ t) p → ContDiffAt ℝ 2 l p →
      ContDiffAt ℝ 2 (Real.log ∘ q) p →
      HasDerivAt (fun i => φ i p) v t → |v| ≤ V →
      (∀ x y, G x y = G y x) → (∀ x, x ≠ 0 → 0 < G x x) →
      (∀ x y, h x y = h y x) → (∀ x, x ≠ 0 → 0 < h x x) →
      (∀ x, m * ‖x‖ ^ 2 ≤ h x x) → (∀ x, h x x ≤ A * ‖x‖ ^ 2) →
      (∀ x, c * h x x ≤ G x x - nativeDiscLevi (φ t) p x + nativeDiscLevi l p x) →
      (∀ x, |nativeDiscLevi (Real.log ∘ q) p x| ≤ D * ‖x‖ ^ 2) →
      (∀ i, r i ∈ Ioc (0 : ℝ) 1) → (∀ i, |a i| ≤ K) →
      0 < W → |Real.log W| ≤ K → 0 < R → 0 < Z →
      let g₀ := (Matrix.of (fun i j => G (e i) (e j))).det
      let h₀ := (Matrix.of (fun i j => h (e i) (e j))).det
      v = 2 * Real.log (Z * Real.sqrt g₀ / R) →
      R / (Z * Real.sqrt h₀) = W * ∏ i, (r i) ^ (a i) →
      let L := 1 - Real.log (∏ i, r i)
      let u := nativeDiscBarrier φ l q C (V + Module.finrank ℝ E) κ
      1 - κ * Real.log (q p) ≤ u t p ∧
      Real.exp (-V) * Real.exp (-(2 * K) * L) * h₀ ≤ g₀ ∧
      nativeDiscCenterData e G u p t (c / 2) A
        (Real.exp (V + 2 * K) * Real.exp (2 * K / κ * u t p))

/-- Obtain the barrier floor before inserting the upper
volume estimate. Both determinant comparisons refer to
the same physical speed and the same original frame. -/
theorem native_disc_adapted_center : nativeDiscAdaptedCenterContract := by
  intro c m D hc hm hD
  obtain ⟨κ, hk, htest⟩ := native_disc_strict_center c m D hc hm hD
  refine ⟨κ, hk, ?_⟩
  intro E ι _ _ _ _ e G h φ l q r a p t C A W K V v R Z ht hφ hl hq hqr hφ' hl' hq'
    hd hv hgs hgp hhs hhp hmin hmax hstrict hlog hr ha hw hK hR hZ g₀ h₀ he hratio L u
  let V' := V + (Module.finrank ℝ E : ℝ)
  have hV := (abs_nonneg _).trans hv
  have hV' : 0 ≤ V' := by unfold V'; positivity
  have hdu : (Module.finrank ℝ E : ℝ) ≤ v + V' := by
    unfold V'
    linarith only [(abs_le.mp hv).1]
  have hlow : 1 - κ * Real.log (q p) ≤ u t p := by
    change 1 - κ * Real.log (q p) ≤ φ t p - (l p + κ * Real.log (q p)) + (1 + C + V' * t)
    linarith only [(abs_le.mp hφ).1, hl, mul_nonneg hV' ht]
  have hg : 0 < g₀ := (native_disc_frame e G hgs hgp 0 0 0).1.det_pos
  have hh : 0 < h₀ := (native_disc_frame e h hhs hhp 0 0 0).1.det_pos
  obtain ⟨hlow', hu⟩ := native_disc_divisor_ratio r a W K g₀ h₀ Z R v V (q p) κ (u t p)
    hr ha hw hK hg hh hZ hR he hv hratio hq hqr hk hlow
  refine ⟨hlow, hlow', ?_⟩
  exact (htest κ ⟨hk, le_rfl⟩ e G h φ l q p t C V' A _ v ht hV' hφ hl hq
    hφ' hl' hq' hd hdu hhs hhp hmin hmax hu hstrict hlog).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_adapted_center))

end DifferentialGeometry.PDE.RicciFlow
end
