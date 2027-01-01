/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the normalized incoming trace.
-/
import MarkedWitness

/-! # The target potential of the given scalar family

The disc inequalities and the integral limit refer to the same function
on the target. The scalar family need only be identified at proper times.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

/-- One bounded upper semicontinuous target potential gives the pointwise
trace on the resolution open and the integral trace on the resolution.
The submean tests use the local potentials of the terminal background. -/
def MarkedTrace {E Y V N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N]
    (Ω : TopologicalSpace.Opens Y) (q : Y → N) (H₁ : Y → E → ℝ) (iV : Ω → V)
    (T : ℝ) (φ : ℝ → V → ℝ) (Ψ : N → ℝ) : Prop :=
  UpperSemicontinuous Ψ ∧ (∃ K : ℝ, ∀ z, |Ψ z| ≤ K) ∧
  (∀ x : Ω, Tendsto (fun t => φ t (iV x)) (𝓝[<] T) (𝓝 (Ψ (q x)))) ∧
  (∃ U : Y → Set E,
    (∀ p, IsOpen (U p) ∧ U p ⊆ (chartAt E p).target ∧ chartAt E p p ∈ U p) ∧
    ∀ p, ∀ (G : ℂ → E) (R : ℝ), 1 < R →
      (∀ z ∈ Metric.ball (0 : ℂ) R, ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
      let A := fun z => Ψ (q ((chartAt E p).symm (G z))) + H₁ p (G z)
      A 0 ≤ Real.circleAverage A 0 1) ∧
  ∃ k : SmoothRiemannianMetric 𝓘(ℝ, E) Y, CanonicalKahlerPotential.IsKahler k ∧
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) Y k
    let F := fun t => Function.extend (Subtype.val : Ω → Y) (fun x => φ t (iV x)) (0 : Y → ℝ)
    Tendsto (fun t => ∫ y, |F t y - Ψ (q y)| ∂μ) (𝓝[<] T) (𝓝 0)

/-- The smooth family in the resolution construction agrees with the
prescribed family throughout the open time interval. Thus their extensions
by zero give identical integrals for all times sufficiently close to T. -/
theorem marked_trace
    {E Y V N δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N] [Fintype δ]
    [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {Ω : TopologicalSpace.Opens Y} [SigmaCompactSpace Ω]
    {n : ℕ} {α : δ → ℝ} {mem : Y → δ → Prop} {regular : Ω → Prop}
    {q : Y → N} {H₁ : Y → E → ℝ} {iV : Ω → V} {AV BV : Form E V 2}
    {T t₀ : ℝ} {l : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V} {φ : ℝ → V → ℝ}
    {D : TopologicalSpace.Opens Ω} {O : TopologicalSpace.Opens V}
    {kO : SmoothRiemannianMetric 𝓘(ℝ, E) O}
    (hw : MarkedWitness Ω n α mem regular q H₁ iV AV BV T t₀ l φ D O kO) (hT : 0 < T) :
    ∃ Ψ : N → ℝ, MarkedTrace Ω q H₁ iV T φ Ψ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, f, _, hf, _, _, _, _, k, hk, Ψ, hr,
    _, hlim, _⟩ := hw
  obtain ⟨_, _, _, usc, bd, disc, hint, _⟩ := hr
  refine ⟨Ψ, usc, bd, hlim, disc, k, hk, ?_⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) Y k
  let err := fun u : V → ℝ =>
    let F := Function.extend (Subtype.val : Ω → Y) (fun x => u (iV x)) (0 : Y → ℝ)
    ∫ y, |F y - Ψ (q y)| ∂μ
  refine hint.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  exact congrArg err (hf t ht)

end MMPCheck
end
