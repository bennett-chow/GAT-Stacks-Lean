/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineLevi
import OriginalDiscAnalyticDetSources

/-! # A common logarithmic perturbation of the strict pole -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The original scalar potential with the same time-independent
pole and logarithmic height on the open carrier. -/
def nativeDiscBarrier {X : Type*} (φ : ℝ → X → ℝ) (l q : X → ℝ)
    (C V κ t : ℝ) (x : X) : ℝ :=
  φ t x - (l x + κ * Real.log (q x)) + (1 + C + V * t)

/-- Choose a common positive coefficient before the point,
time or chart. The pole inequality is the one for the
background G minus the Levi form of the scalar potential. -/
def nativeDiscStrictCenterContract : Prop :=
  ∀ (c m D : ℝ), 0 < c → 0 < m → 0 ≤ D →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioc (0 : ℝ) κ₀,
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (G h : E →L[ℝ] E →L[ℝ] ℝ) (φ : ℝ → E → ℝ) (l q : E → ℝ)
      (p : E) (t C V A N v : ℝ),
      0 ≤ t → 0 ≤ V → |φ t p| ≤ C → l p ≤ 0 → 0 < q p →
      ContDiffAt ℝ 2 (φ t) p → ContDiffAt ℝ 2 l p →
      ContDiffAt ℝ 2 (Real.log ∘ q) p →
      HasDerivAt (fun r => φ r p) v t → (Module.finrank ℝ E : ℝ) ≤ v + V →
      (∀ x y, h x y = h y x) → (∀ x, x ≠ 0 → 0 < h x x) →
      (∀ x, m * ‖x‖ ^ 2 ≤ h x x) → (∀ x, h x x ≤ A * ‖x‖ ^ 2) →
      (Matrix.of (fun i j => G (a i) (a j))).det ≤
        N * (Matrix.of (fun i j => h (a i) (a j))).det →
      (∀ x, c * h x x ≤ G x x - nativeDiscLevi (φ t) p x + nativeDiscLevi l p x) →
      (∀ x, |nativeDiscLevi (Real.log ∘ q) p x| ≤ D * ‖x‖ ^ 2) →
      let u := nativeDiscBarrier φ l q C V κ
      1 - κ * Real.log (q p) ≤ u t p ∧
      nativeDiscCenterData a G u p t (c / 2) A N

/-- The threshold uses D + 1 to include D = 0. The strict
background leaves a margin c/2 in the unprojected test. -/
theorem native_disc_strict_center : nativeDiscStrictCenterContract := by
  intro c m D hc hm hD
  refine ⟨c * m / (2 * (D + 1)), by positivity, ?_⟩
  intro κ hk E _ _ a G h φ l q p t C V A N v ht hV hφ hl _ hreg hℓ hq hd hdu
    hs hp hm' ha hdet hstrict hlog u
  have hsmall : κ * D ≤ c / 2 * m := by
    have h₀ := (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp hk.2
    linarith only [h₀, hk.1]
  have hstart : 1 - κ * Real.log (q p) ≤ u t p := by
    unfold u nativeDiscBarrier
    linarith only [(abs_le.mp hφ).1, hl, mul_nonneg hV ht]
  let L := fun z => l z + κ * (Real.log ∘ q) z + 0
  obtain ⟨hL, he⟩ := native_disc_affine_levi l (Real.log ∘ q) p κ 0 hℓ hq
  obtain ⟨hU, hf⟩ := native_disc_affine_levi (φ t) L p (-1) (1 + C + V * t) hreg hL
  have hu : u t = fun z => φ t z + (-1) * L z + (1 + C + V * t) := by
    ext z
    simp [u, nativeDiscBarrier, L, sub_eq_add_neg]
  have hv : HasDerivAt (fun r => V * r) V t := by
    simpa using (hasDerivAt_id' t).const_mul V
  have hu' : HasDerivAt (fun r => u r p) (v + V) t :=
    (hd.sub_const (l p + κ * Real.log (q p))).add (hv.const_add (1 + C))
  refine ⟨hstart, hu.symm ▸ hU, v + V, h, hu', hdu, hs, hp, ha, hdet, ?_⟩
  intro x
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hlog x)).1 hk.1.le
  have h₂ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x‖)
  have h₃ := mul_le_mul_of_nonneg_left (hm' x) (half_pos hc).le
  rw [hu, hf x]
  have hLx : nativeDiscLevi L p x =
      nativeDiscLevi l p x + κ * nativeDiscLevi (Real.log ∘ q) p x := he x
  rw [hLx]
  linarith only [hstrict x, h₁, h₂, h₃]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_strict_center))

end DifferentialGeometry.PDE.RicciFlow
end
