/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionDeterminant
import RicciFlow.Analysis.Elliptic.GeometricCore

/-! # Interior data for the spatial and product equations -/

open Filter Real Set Topology
open scoped ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y I Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [TopologicalSpace Z] {d n : ℕ}
  {C : RegularMassChart X Y n} {τ σ : Measure X} {θ : Measure Y}
  {D : I → LeviMean Y} {v : Y → ℝ} {h L : ℝ} {U : ℕ → Y → ℝ}
  {κ : X → Z} {b : Z → ℝ} {ρ : Fin d → Z → ℝ} {a : Fin d → ℝ}
  {δ : ℕ → ℝ} {old : ℕ → X → ℝ}

/-- Require the normal coordinate equations, compact coordinate neighborhoods,
the interior PDE implication, mean disks and extension theory. The relative
eigenbasis is for the same perturbed matrix as in the volume equation. -/
def HasGeometricPatches (C : RegularMassChart X Y n) (D : I → LeviMean Y)
    (τ : Measure X) (θ : Measure Y) (κ : X → Z) (b : Z → ℝ)
    (ρ : Fin d → Z → ℝ) (δ : ℕ → ℝ)
    (h : ℝ) (old : ℕ → X → ℝ) (U : ℕ → Y → ℝ)
    (H : X → Matrix (Fin n) (Fin n) ℂ) (r : X → ℝ) : Prop :=
  IsInducing C.inclusion ∧ (∀ x, Filter.map (C.chart x) (𝓝 0) = 𝓝 x) ∧
  ∃ (J : Type) (A : PotentialCover C.inclusion J) (m : (X → ℝ) → Measure X)
    (K L : X → Set (Fin n → ℂ)),
    C.HasRegularGeometry τ m A ∧ A.ExtendsLocal ∧
    HasPowerContinuity A.admissible (pushRegularMass C.inclusion m) θ ∧
    ∀ x, IsCompact (K x) ∧ Convex ℝ (K x) ∧ (0 : Fin n → ℂ) ∈ interior (K x) ∧
      (C.inclusion ∘ C.chart x) '' K x ∈ 𝓝 (C.inclusion x) ∧ K x ⊆ interior (L x) ∧
      IsCompact (L x) ∧ Convex ℝ (L x) ∧
      ∃ (Ω : Set (Fin n → ℂ)) (g : ℕ → X → Fin n → ℝ) (c : ℝ),
        IsOpen Ω ∧ L x ⊆ Ω ∧ 0 < c ∧
        HasGeometricCore C.inclusion κ ρ δ (fun j => U j ∘ C.inclusion)
          old (fun y => r y * b (κ y)) h g (C.chart x '' Ω)
          (fun j y => C.jetMatrix y (U j) (C.background y + δ j • H y)) ∧
        (∀ B l r : ℝ, (∀ j z, |C.chartValue x (U j) z| ≤ B) → 0 < l →
          (∀ j, ∀ y ∈ C.chart x '' Ω, ∀ i, g j y i ∈ Icc l r) →
            HasInteriorGain Ω (fun j => C.chartValue x (U j))) ∧
        ∀ i, (D i).carrier ⊆ (C.inclusion ∘ C.chart x) '' K x →
          (D i).HasResolvedDisk U g (C.chart x '' Ω) c

/-- The patch law, the trace data and the limit density now all use
the same sequence of regularizations. -/
theorem HasGeometricPatches.resolution [CompactSpace Y] [CompactSpace Z] [OpensMeasurableSpace X]
    {H : X → Matrix (Fin n) (Fin n) ℂ} {r : X → ℝ}
    (patch : C.HasGeometricPatches D τ θ κ b ρ δ h old U H r)
    (eq : C.HasSectionEquation τ σ κ b ρ a δ U old h H r)
    (bound : ∀ j x, |old j x| ≤ L)
    (prev : ∀ x, Tendsto (fun j => old j x) atTop (𝓝 (v (C.inclusion x))))
    (lift : IsRegularLift κ ρ) (data : HasDivisorWeights b ρ a)
    (small : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0)) (hh : 0 < h) :
    C.HasResolutionData D τ σ θ h v U := by
  obtain ⟨inc, charts, J, A, m, K, B, reg, ext, cont, all⟩ := patch
  obtain ⟨F, mf, mass, law⟩ := eq.law lift data small lim prev
  obtain ⟨cr, pr, _, density⟩ := eq
  refine ⟨charts, J, A, m, K, B, F, reg, ext, cont, mf, mass, ?_, law⟩
  intro x
  obtain ⟨ck, vk, center, nbr, sub, cb, vb, Ω, g, c, op, outer, hc, core, gain, disks⟩ := all x
  exact ⟨ck, vk, center, nbr, sub, cb, vb, Ω, g, c, op, outer, hc,
    core.data inc cr pr density lift data small bound hh, gain, disks⟩

end MeasureTheory.RegularMassChart
