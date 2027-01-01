/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingChange

/-! # Uniform trace tests from a finite cover by closures -/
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

open DifferentialGeometry.Geometry

/-- Allow independent constants, volume measures and scale
thresholds on each of finitely many positive-dimensional pieces.
A singleton needs no trace or smooth volume. -/
def nativeDiscFiberPieces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (j : X → Y) : Prop :=
  ∃ (n : ℕ) (S : Fin n → Set X), (∀ a, ∃ i, a ∈ closure (S i)) ∧
    ∀ i, (∃ x, S i = {x}) ∨
      ∃ (σ : Measure X) (d : ℕ) (c D L m A : ℝ), IsFiniteMeasure σ ∧
        0 < c ∧ 0 < D ∧ 0 < L ∧ 0 < m ∧ 0 ≤ A ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S i),
          (∀ᶠ y in 𝓝[S i] a, nativeLogarithmicTest (σ.restrict (Metric.ball a t))
            d c D (L / t ^ d) (fun _ => 1) y) ∧
          ∃ (T : (Y → ℝ) → X → ℝ) (R : X → ℝ) (ℓ : Y → ℝ),
            nativeDiscSymmetricTrace h σ j T R ∧ (∫ x, R x ∂σ) ≤ A ∧
            ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ ∧ (∀ x, |ℓ (j x)| ≤ A * (1 - Real.log t)) ∧
            (∀ᵐ x ∂σ, 0 ≤ 1 + T ℓ x) ∧
            (∀ᵐ x ∂σ.restrict (Metric.ball a t), m ≤ t ^ d * (1 + T ℓ x))

/-- Take a common finite majorant and uniform constants on a fiber. -/
def nativeDiscMarkingUnionContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (j : X → Y), nativeDiscFiberPieces h j → nativeDiscFiberTests h j

/-- Sum the fixed measures only. The trace at an anchor still uses
just one piece even at points in several closures. -/
theorem native_disc_marking_union : nativeDiscMarkingUnionContract := by
  intro F _ _ Y _ _ _ h X _ _ _ j ht
  obtain ⟨n, S, hcover, hpieces⟩ := ht
  have hlocal (i : Fin n) :
      ∃ (ν : Measure X) (b A : ℝ), IsFiniteMeasure ν ∧ 0 < b ∧ 0 ≤ A ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S i), b ≤ ν.real {a} ∨
          ∃ (σ : Measure X) (d : ℕ) (c D L m : ℝ)
            (T : (Y → ℝ) → X → ℝ) (R : X → ℝ) (ℓ : Y → ℝ),
            σ ≤ ν ∧ 0 < c ∧ 0 < D ∧ 0 < L ∧ 0 < m ∧ b ≤ c * D * m / (2 * L) ∧
            (∀ᶠ y in 𝓝[S i] a, nativeLogarithmicTest (σ.restrict (Metric.ball a t))
              d c D (L / t ^ d) (fun _ => 1) y) ∧
            nativeDiscSymmetricTrace h σ j T R ∧ (∫ x, R x ∂σ) ≤ A ∧
            ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ ∧ (∀ x, |ℓ (j x)| ≤ A * (1 - Real.log t)) ∧
            (∀ᵐ x ∂σ, 0 ≤ 1 + T ℓ x) ∧
            (∀ᵐ x ∂σ.restrict (Metric.ball a t), m ≤ t ^ d * (1 + T ℓ x)) := by
    rcases hpieces i with ⟨x, hx⟩ | ⟨σ, d, c, D, L, m, A, hσ, hc, hD, hL, hm, hA, he⟩
    · refine ⟨Measure.dirac x, 1, 0, inferInstance, one_pos, le_rfl, ?_⟩
      rw [hx, closure_singleton]
      filter_upwards with t
      rintro a (rfl : a = x)
      exact Or.inl (by simp [Measure.real])
    refine ⟨σ, c * D * m / (2 * L), A, hσ, by positivity, hA, ?_⟩
    filter_upwards [he] with t ht'
    intro a ha
    obtain ⟨hl, T, R, ℓ, htr⟩ := ht' a ha
    exact Or.inr ⟨σ, d, c, D, L, m, T, R, ℓ, le_rfl, hc, hD, hL, hm, le_rfl, hl, htr⟩
  choose ν b A hν hb _ he using hlocal
  let : ∀ i, IsFiniteMeasure (ν i) := hν
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s < b i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hb i))
  obtain ⟨s, hsb, hs⟩ := (hsmall.and (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from
    self_mem_nhdsWithin)).exists
  have hlarge : ∀ᶠ C in atTop, ∀ i, A i ≤ C := eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨C, hC, hCA⟩ := ((eventually_ge_atTop 0).and hlarge).exists
  refine ⟨Measure.sum ν, s, C, inferInstance, hs, hC, ?_⟩
  filter_upwards [eventually_all.mpr he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht' ht₀ ht₁
  intro a
  obtain ⟨i, ha⟩ := hcover a
  have hle := Measure.le_sum ν i
  rcases ht' i a ha with hdir | ⟨σ, d, c, D, L, m, T, R, ℓ, hσ, hc, hD, hL, hm, hs',
    hlog, htr, hR, hℓ, hbound, hpos, hfloor⟩
  · exact Or.inl (((hsb i).le.trans hdir).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (hle {a})))
  have hlog' := Real.log_nonpos (show 0 < t from ht₀).le (le_of_lt ht₁)
  exact Or.inr ⟨σ, S i, d, c, D, L, m, T, R, ℓ, hσ.trans hle, ha, hc, hD, hL, hm,
    (hsb i).le.trans hs', hlog, htr, hR.trans (hCA i), hℓ, fun x => (hbound x).trans
      (mul_le_mul_of_nonneg_right (hCA i) (sub_nonneg.mpr (hlog'.trans zero_le_one))),
    hpos, hfloor⟩

end DifferentialGeometry.PDE.RicciFlow
end
