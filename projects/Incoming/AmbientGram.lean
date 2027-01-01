/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import ProjectedMinor
import ChartMoment

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open Matrix
open scoped Matrix ComplexOrder

/-- The coordinate volume identity for a map into a smooth ambient
Hermitian space, divided by a smooth source volume. The fixed basis is
used for the columns of the differential. All dimensional constants
and the reciprocal source density are included in the factor w. -/
def AmbientGram (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E N] (J : N → ℝ) : Prop :=
  Continuous J ∧ ∀ x : N,
    let e := chartAt E x
    let a := e x
    ∃ (m : ℕ) (u : Fin m → E → ℂ) (H : E → Matrix (Fin m) (Fin m) ℂ) (w : E → ℝ),
      let A := ambientColumns u (Module.finBasis ℂ E)
      ContinuousAt H a ∧ ContinuousAt w a ∧ 0 < w a ∧
      ∀ᶠ z in 𝓝 a, (∀ i, AnalyticAt ℂ (u i) z) ∧ (H z).PosDef ∧
        J (e.symm z) = w z * ((A z)ᴴ * H z * A z).det.re

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Positivity on a dense open supplies the nonzero projected determinant
at some point of every sufficiently small chart. -/
theorem dense_projection {J : N → ℝ} {S : Set N} (hd : Dense S) (hp : ∀ x ∈ S, 0 < J x)
    (x : N) {m : ℕ} (u : Fin m → E → ℂ) (H : E → Matrix (Fin m) (Fin m) ℂ) (w : E → ℝ)
    (he : ∀ᶠ z in 𝓝 (chartAt E x x), let A := ambientColumns u (Module.finBasis ℂ E) z
      J ((chartAt E x).symm z) = w z * (Aᴴ * H z * A).det.re) :
    ∃ᶠ z in 𝓝 (chartAt E x x), ∃ L : Matrix (Fin (Module.finrank ℂ E)) (Fin m) ℂ,
      (L * ambientColumns u (Module.finBasis ℂ E) z).det ≠ 0 := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hpos : ∃ᶠ z in 𝓝 (e x), 0 < J (e.symm z) := by
    apply (e.continuousAt hx).frequently
    exact ((mem_closure_iff_frequently.mp (hd x)).and_eventually
      (eventually_mem_set.mpr (e.open_source.mem_nhds hx))).mono fun y hy => by
        rw [e.left_inv hy.2]
        exact hp y hy.1
  apply (hpos.and_eventually he).mono
  rintro z ⟨hz, eq⟩
  let A := ambientColumns u (Module.finBasis ℂ E) z
  refine ⟨Aᴴ * H z, fun h => ?_⟩
  change J (e.symm z) = w z * (Aᴴ * H z * A).det.re at eq
  rw [h, Complex.zero_re, mul_zero] at eq
  exact hz.ne' eq

end MMPCheck
end
