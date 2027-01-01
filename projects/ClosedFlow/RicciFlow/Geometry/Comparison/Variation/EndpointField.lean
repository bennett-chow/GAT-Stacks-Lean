/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.Section
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Simultaneous endpoint interpolation fields

The first frame vector uses linear weights; transverse vectors use sine and cosine.
These are the exact weights in EntropyRevision iteration136, thm:distance-barrier.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology ContDiff Bundle
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {n : ℕ}

/-- Longitudinal linear and transverse cosine coefficients for the initial endpoint. -/
def initialEndpointWeight (L : ℝ) (i : Fin (n + 1)) (r : ℝ) : ℝ :=
  if i = 0 then 1 - r / L else Real.cos (Real.pi * r / (2 * L))

/-- Longitudinal linear and transverse sine coefficients for the terminal endpoint. -/
def terminalEndpointWeight (L : ℝ) (i : Fin (n + 1)) (r : ℝ) : ℝ :=
  if i = 0 then r / L else Real.sin (Real.pi * r / (2 * L))

@[simp] theorem initialEndpointWeight_zero (L : ℝ) (i : Fin (n + 1)) :
    initialEndpointWeight L i 0 = 1 := by simp [initialEndpointWeight]

@[simp] theorem terminalEndpointWeight_zero (L : ℝ) (i : Fin (n + 1)) :
    terminalEndpointWeight L i 0 = 0 := by simp [terminalEndpointWeight]

@[simp] theorem initialEndpointWeight_end {L : ℝ} (hL : L ≠ 0) (i : Fin (n + 1)) :
    initialEndpointWeight L i L = 0 := by
  have heq : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp
  simp [initialEndpointWeight, div_self hL, heq, Real.cos_pi_div_two]

@[simp] theorem terminalEndpointWeight_end {L : ℝ} (hL : L ≠ 0) (i : Fin (n + 1)) :
    terminalEndpointWeight L i L = 1 := by
  have heq : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp
  simp [terminalEndpointWeight, div_self hL, heq, Real.sin_pi_div_two]

theorem initialEndpointWeight_contDiff (L : ℝ) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (initialEndpointWeight L i) := by
  unfold initialEndpointWeight
  split_ifs <;> fun_prop

theorem terminalEndpointWeight_contDiff (L : ℝ) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (terminalEndpointWeight L i) := by
  unfold terminalEndpointWeight
  split_ifs <;> fun_prop

/-- The simultaneous endpoint field in a frame whose first vector is longitudinal. -/
def endpointInterpolationField (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (u v : Fin (n + 1) → ℝ) (r : ℝ) : TangentSpace I (γ r) :=
  ∑ i, (initialEndpointWeight L i r * u i + terminalEndpointWeight L i r * v i) • e i r

omit [IsManifold I ∞ M] in
@[simp] theorem endpointInterpolationField_zero (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r)) (r : ℝ) :
    endpointInterpolationField L e 0 0 r = 0 := by simp [endpointInterpolationField]

omit [IsManifold I ∞ M] in
@[simp] theorem endpointInterpolationField_initial (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r)) (u v : Fin (n + 1) → ℝ) :
    endpointInterpolationField L e u v 0 = ∑ i, u i • e i 0 := by
  simp [endpointInterpolationField]

omit [IsManifold I ∞ M] in
@[simp] theorem endpointInterpolationField_terminal {L : ℝ} (hL : L ≠ 0) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r)) (u v : Fin (n + 1) → ℝ) :
    endpointInterpolationField L e u v L = ∑ i, v i • e i L := by
  simp [endpointInterpolationField, initialEndpointWeight_end hL, terminalEndpointWeight_end hL]

theorem endpointInterpolationField_contMDiff (L : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (he : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, e i r⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ) I.tangent ∞
      (fun p : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
        (⟨γ p.2, endpointInterpolationField L e p.1.1 p.1.2 p.2⟩ :
        TangentBundle I M)) := by
  intro p
  apply (hγ.contMDiffAt.comp p contDiff_snd.contMDiff.contMDiffAt).sum_bundle Finset.univ
  intro i _
  apply ContMDiffAt.smul_bundle
  · apply ContDiffAt.contMDiffAt
    apply ContDiff.contDiffAt
    exact (((initialEndpointWeight_contDiff L i).comp contDiff_snd).mul
      ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.fst))).add
      (((terminalEndpointWeight_contDiff L i).comp contDiff_snd).mul
        ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.snd)))
  · exact (he i).contMDiffAt.comp p contDiff_snd.contMDiff.contMDiffAt


omit [IsManifold I ∞ M] in
@[simp] theorem endpointInterpolationField_smul (L s : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (u v : Fin (n + 1) → ℝ) (r : ℝ) :
    endpointInterpolationField L e (s • u) (s • v) r =
      s • endpointInterpolationField L e u v r := by
  unfold endpointInterpolationField
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  ring

omit [IsManifold I ∞ M] in
@[simp] theorem endpointInterpolationField_single_initial (L s : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r)) (i : Fin (n + 1)) (r : ℝ) :
    endpointInterpolationField L e (Pi.single i s) 0 r =
      (initialEndpointWeight L i r * s) • e i r := by
  classical
  simp [endpointInterpolationField, Pi.single_apply, mul_ite]

omit [IsManifold I ∞ M] in
@[simp] theorem endpointInterpolationField_single_terminal (L s : ℝ) {γ : ℝ → M}
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r)) (i : Fin (n + 1)) (r : ℝ) :
    endpointInterpolationField L e 0 (Pi.single i s) r =
      (terminalEndpointWeight L i r * s) • e i r := by
  classical
  simp [endpointInterpolationField, Pi.single_apply, mul_ite]

end DifferentialGeometry.Geometry.Riemannian.Variation
