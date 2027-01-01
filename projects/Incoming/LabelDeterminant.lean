/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the regular labels at the restart.
-/
import LiftPoleTransfer
import RegularTraceApplication

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} {N : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


variable {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

open DifferentialGeometry.DifferentialForm (pullback)
local notation "IC" => 𝓘(ℂ, E)
variable {S : Type} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S]
    [ConnectedSpace S] [ConnectedSpace V]

set_option maxHeartbeats 1300000 in
-- Transport the whole family through the labels, including the two scalar coefficients.
/-- Use the very same proper time T for the pole construction and for
the restriction of the physical solution. The prescribed trace is
uniform on the labels, with the target value from the incoming limit. -/
theorem label_determinant (d : N ≃ₘ⟮IC, IC⟯ S) (k : S → V)
    (hk : nativeDiscPointForward E k) (hr : nativeDiscPrincipalRange E (range k))
    (h k₀ : SmoothRiemannianMetric II N) (m U : N → ℝ) (ψ : S → ℝ)
    (he : ∀ x, U x = ψ (d x))
    (β σ : Form E N 2) {a c C : ℝ} (hin : TerminalData h k₀ m U β σ a c C)
    (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    {T b L : ℝ} (hb : 0 < b) (hbT : b < T) (ht : T < L)
    {μ : Measure V} {A χ : Form E V 2}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (hs : DensitySlope μ B χ) (sol : PositiveSolution L A χ μ φ g)
    (hg : ∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (g t))
    (low : ∀ p : N → ℝ, Continuous p → (∀ x, 0 < p x) →
      μ.comap (k ∘ d) = adaptedVolume h p → ∃ K : ℝ, ∀ x, K ≤ Real.log (m x / p x))
    (initial : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t (k x) - ψ x| ≤ ε t)
    (poles : let ck := SchwarzPotential.contMDiff_real_of_complex hk.1
             ComparisonPoles T (pullback k ck A) (pullback k ck χ))
    (matchA : pullback (k ∘ d)
      (SchwarzPotential.contMDiff_real_of_complex (hk.1.comp d.contMDiff)) A = β) :
    ∃ q : ℝ → SmoothRiemannianMetric II N, nativeDiscPointTransport (k ∘ d) g q ∧
      ∃ D : ℝ, let ν := ENNReal.ofReal (Real.exp D / ((Module.finrank ℂ E).factorial : ℝ)) •
          adaptedVolume h m
        IsFiniteMeasure ν ∧ IsFiniteMeasure (ν.map (k ∘ d)) ∧
        ∀ t ∈ Ioo 0 b, riemannianVolumeMeasure II N (q t) ≤ ν ∧
          riemannianVolumeMeasure II V (g t) ≤ ν.map (k ∘ d) := by
  have : ConnectedSpace N := d.symm.surjective.connectedSpace d.symm.continuous
  obtain ⟨hj, -, hrj⟩ := precompose_lift d k hk hr
  obtain ⟨ε, hε, htr⟩ := initial
  have hinit : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t ((k ∘ d) x) - U x| ≤ ε t := by
    filter_upwards [htr] with t h
    intro x
    rw [he x]
    exact h (d x)
  have hpol := lift_pole_transfer d k hk.1 (k ∘ d) hj.1 (fun _ => rfl) poles
  dsimp only at hpol
  rw [matchA] at hpol
  exact matched_determinant _ hj hrj h k₀ m U β σ hin B hb hbT hs
    (positive_shorten ht.le sol) (fun t h => hg t ⟨h.1, h.2.trans ht⟩)
    low hε hinit matchA hpol

end MMPCheck
end
