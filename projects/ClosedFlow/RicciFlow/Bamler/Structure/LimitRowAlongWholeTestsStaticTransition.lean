/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTransition

/-! # The static transition between two regular charts

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31), and
Bamler, *Compactness theory of the space of super Ricci flows*, Claim 9.12.1.

`regularChart_static_transition`: if the slice transitions of a metric flow are time independent
(`TransitionsTimeIndependent`, which holds for `H`-concentrated flows by
`IsHConcentrated.transitionsTimeIndependent`), then any two regular charts `c₁`, `c₂` through a
common point `c₁(y₁, σ₀) = c₂(y₂, σ₀)`, with `σ₀` interior to both chart intervals, are related
near that point by a static transition: there are one smooth local diffeomorphism `χ` on an open
`U ∋ y₁` with `χ y₁ = y₂` and an open interval-neighbourhood `O ∋ σ₀` of common chart times
with `c₂(χ y, σ) = c₁(y, σ)` for `y ∈ U`, `σ ∈ O`, and `χ` pulls `c₂.metric σ` back to
`c₁.metric σ` for every `σ ∈ O`. This generalizes `lrgl_static_transition`, whose second chart
is the lift of a convergence chart.

*Proof.* The time-independent transition `χ'` near `(y₁, σ₀)` agrees near `y₁` with the
smooth isometric slice transition at time `σ₀` (`RegularChart.exists_sliceTransition_isometry`),
by injectivity of `c₂.toSpaceTime`; at every other time `σ ∈ O` it agrees near each `y ∈ U` with
the slice transition at time `σ`, which gives the isometry at `σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **The static transition between two regular charts.** Under time-independent slice
transitions, two regular charts `c₁`, `c₂` through `c₁(y₁, σ₀) = c₂(y₂, σ₀)`, `σ₀` interior to
both chart intervals, satisfy `c₂(χ y, σ) = c₁(y, σ)` for one smooth local diffeomorphism `χ` on
an open `U ∋ y₁` with `χ y₁ = y₂` and all `σ` in an open `O ∋ σ₀` of common chart times, and `χ`
is an isometry from `c₁.metric σ` to `c₂.metric σ` for every `σ ∈ O`. -/
theorem regularChart_static_transition {I : Set ℝ} {F : MetricFlow.{u} I}
    (hF : F.TransitionsTimeIndependent) (c₁ c₂ : F.RegularChart) {y₁ : c₁.Carrier}
    {y₂ : c₂.Carrier} {σ₀ : ℝ} (h₁ : σ₀ ∈ interior c₁.times) (h₂ : σ₀ ∈ interior c₂.times)
    (hx : c₁.toSpaceTime (y₁, ⟨σ₀, interior_subset h₁⟩) =
      c₂.toSpaceTime (y₂, ⟨σ₀, interior_subset h₂⟩)) :
    c₁.dim = c₂.dim ∧ ∃ (χ : c₁.Carrier → c₂.Carrier) (U : Set c₁.Carrier) (O : Set ℝ),
      IsOpen U ∧ y₁ ∈ U ∧ χ y₁ = y₂ ∧ IsOpen O ∧ σ₀ ∈ O ∧ O ⊆ c₁.times ∧ O ⊆ c₂.times ∧
      IsLocalDiffeomorphOn (𝓡 c₁.dim) (𝓡 c₂.dim) ∞ χ U ∧
      (∀ y ∈ U, ∀ σ ∈ O, ∀ (h1 : σ ∈ c₁.times) (h2 : σ ∈ c₂.times),
        c₂.toSpaceTime (χ y, ⟨σ, h2⟩) = c₁.toSpaceTime (y, ⟨σ, h1⟩)) ∧
      ∀ y ∈ U, ∀ σ ∈ O, ∀ v w : TangentSpace (𝓡 c₁.dim) y,
        (c₂.metric σ).inner (χ y) (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) χ y v)
          (mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) χ y w) = (c₁.metric σ).inner y v w := by
  have hσ₁ : σ₀ ∈ c₁.times := interior_subset h₁
  have hσ₂ : σ₀ ∈ c₂.times := interior_subset h₂
  have hn₁ : c₁.times ∈ 𝓝 σ₀ := mem_interior_iff_mem_nhds.1 h₁
  have hn₂ : c₂.times ∈ 𝓝 σ₀ := mem_interior_iff_mem_nhds.1 h₂
  obtain ⟨χ, U₁, hU₁, J, hJ, hχ⟩ := hF c₁ c₂ y₁ y₂ σ₀
    ⟨hσ₁, mem_nhdsWithin_of_mem_nhds hn₁⟩ ⟨hσ₂, mem_nhdsWithin_of_mem_nhds hn₂⟩ hx
  obtain ⟨hdim, χ', U', hU', hy₁U', hχ'y, hχ', hχ'd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c₁ c₂ hσ₁ hσ₂ hx
  have hJ0 : {s : ℝ | s ∈ I → s ∈ J} ∈ 𝓝 σ₀ := by
    rw [mem_nhdsWithin_iff_eventually] at hJ
    exact hJ
  set O : Set ℝ := interior ({s : ℝ | s ∈ I → s ∈ J} ∩ c₁.times ∩ c₂.times) with hOdef
  have hσO : σ₀ ∈ O := mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hJ0 hn₁) hn₂)
  have hOsub : O ⊆ {s : ℝ | s ∈ I → s ∈ J} ∩ c₁.times ∩ c₂.times := interior_subset
  set U : Set c₁.Carrier := interior U₁ ∩ U' with hUdef
  have hUo : IsOpen U := isOpen_interior.inter hU'
  have hy₁U : y₁ ∈ U := ⟨mem_interior_iff_mem_nhds.2 hU₁, hy₁U'⟩
  have hUsub : U ⊆ U₁ ∩ U' := fun y hy => ⟨interior_subset hy.1, hy.2⟩
  -- the time-independent transition agrees with the slice transition at `σ₀`
  have hagree : ∀ y ∈ U, χ y = χ' y := by
    intro y hy
    have h0 := hχ y (hUsub hy).1 σ₀ hσ₁ hσ₂ (mem_of_mem_nhds hJ0 (c₁.times_subset hσ₁))
    exact congrArg Prod.fst (c₂.injective_toSpaceTime (h0.symm.trans (hχ' y (hUsub hy).2)))
  have hform : ∀ y ∈ U, ∀ σ ∈ O, ∀ (h1 : σ ∈ c₁.times) (h2 : σ ∈ c₂.times),
      c₁.toSpaceTime (y, ⟨σ, h1⟩) = c₂.toSpaceTime (χ' y, ⟨σ, h2⟩) := by
    intro y hy σ hσ h1 h2
    rw [← hagree y hy]
    exact hχ y (hUsub hy).1 σ h1 h2 ((hOsub hσ).1.1 (c₁.times_subset h1))
  refine ⟨hdim, χ', U, O, hUo, hy₁U, hχ'y, isOpen_interior, hσO, fun s hs => (hOsub hs).1.2,
    fun s hs => (hOsub hs).2, fun y => hχ'd ⟨y.1, (hUsub y.2).2⟩,
    fun y hy σ hσ h1 h2 => (hform y hy σ hσ h1 h2).symm, ?_⟩
  intro y hy σ hσ v w
  have h1 : σ ∈ c₁.times := (hOsub hσ).1.2
  have h2 : σ ∈ c₂.times := (hOsub hσ).2
  obtain ⟨-, χs, Us, hUs, hyUs, hχsy, hχs, -, hisos⟩ :=
    RegularChart.exists_sliceTransition_isometry c₁ c₂ h1 h2 (hform y hy σ hσ h1 h2)
  have hev : χ' =ᶠ[𝓝 y] χs := by
    filter_upwards [hUo.mem_nhds hy, hUs.mem_nhds hyUs] with b hbU hbUs
    have h := (hform b hbU σ hσ h1 h2).symm.trans (hχs b hbUs)
    exact congrArg Prod.fst (c₂.injective_toSpaceTime h)
  have hmv : mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) χ' y v = mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) χs y v := by
    rw [hev.mfderiv_eq]
    rfl
  have hmw : mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) χ' y w = mfderiv (𝓡 c₁.dim) (𝓡 c₂.dim) χs y w := by
    rw [hev.mfderiv_eq]
    rfl
  have h := hisos y hyUs v w
  rw [hχsy] at h
  rw [hmv, hmw]
  exact h

end RicciFlow.Bamler.Structure
