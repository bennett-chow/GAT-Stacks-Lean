/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.InvariantSet.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Actual inward directions in real coordinate rectangles -/
noncomputable section
open Set Filter
open scoped Topology
namespace ODEInvariant

private theorem eventually_mem_Icc_affine {a b x v : ℝ} (hx : x ∈ Icc a b)
    (hl : x = a → 0 ≤ v) (hu : x = b → v ≤ 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), x + h * v ∈ Icc a b := by
  have hc : ContinuousAt (fun h : ℝ => x + h * v) 0 := by fun_prop
  have hlo : ∀ᶠ h in 𝓝[>] (0 : ℝ), a ≤ x + h * v := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hv := hl h.symm
      have ht' : 0 < t := ht
      nlinarith
    · have hh := hc.eventually_const_lt (by simpa using h)
      exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hh => hh.le
  have hhi : ∀ᶠ h in 𝓝[>] (0 : ℝ), x + h * v ≤ b := by
    rcases eq_or_lt_of_le hx.2 with h | h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hv := hu h
      have ht' : 0 < t := ht
      nlinarith
    · have hh := hc.eventually_lt_const (by simpa using h)
      exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hh => hh.le
  exact hlo.and hhi

/-- Face signs produce an actual positive tangent direction, including edges,
corners and degenerate rectangles. No tangent-cone certificate is assumed. -/
theorem mem_posTangentConeAt_Icc_prod {a b p v : ℝ × ℝ} (hp : p ∈ Icc a b)
    (hl₁ : p.1 = a.1 → 0 ≤ v.1) (hu₁ : p.1 = b.1 → v.1 ≤ 0)
    (hl₂ : p.2 = a.2 → 0 ≤ v.2) (hu₂ : p.2 = b.2 → v.2 ≤ 0) :
    v ∈ posTangentConeAt (Icc a b) p := by
  let γ : ℝ → ℝ × ℝ := fun h => p + h • v
  have hd : HasDerivAt γ v 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p using 1 <;> simp [γ]
  have hm : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ (0 + h) ∈ Icc a b := by
    filter_upwards [eventually_mem_Icc_affine ⟨hp.1.1, hp.2.1⟩ hl₁ hu₁,
      eventually_mem_Icc_affine ⟨hp.1.2, hp.2.2⟩ hl₂ hu₂] with h h₁ h₂
    exact ⟨⟨by simpa [γ] using h₁.1, by simpa [γ] using h₂.1⟩,
      ⟨by simpa [γ] using h₁.2, by simpa [γ] using h₂.2⟩⟩
  simpa [γ] using
    DifferentialGeometry.Analysis.ODE.HasDerivAt.mem_posTangentConeAt_of_eventually_mem_right hd hm

end ODEInvariant
