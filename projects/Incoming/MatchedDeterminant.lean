/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import RestartWeight
import TerminalData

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
variable [ConnectedSpace N] [ConnectedSpace V]

set_option maxHeartbeats 1500000 in
-- Keep the density on N and the volume of the full outgoing locus V together.
/-- Use the terminal data from the incoming resolution and the given
solution on the outgoing regular model. The ratio condition concerns
the unique positive continuous weight of its pulled-back measure. -/
theorem matched_determinant (j : N → V) (hj : nativeDiscPointForward E j)
    (hr : nativeDiscPrincipalRange E (range j))
    (h k : SmoothRiemannianMetric II N) (m U : N → ℝ)
    (β σ : Form E N 2) {a c C : ℝ} (hin : TerminalData h k m U β σ a c C)
    (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    {T b : ℝ} (hb : 0 < b) (hbT : b < T) {μ : Measure V} {A χ : Form E V 2}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (hs : DensitySlope μ B χ) (sol : PositiveSolution T A χ μ φ g)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t))
    (low : ∀ p : N → ℝ, Continuous p → (∀ x, 0 < p x) → μ.comap j = adaptedVolume h p →
      ∃ L : ℝ, ∀ x, L ≤ Real.log (m x / p x))
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (initial : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t (j x) - U x| ≤ ε t) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj.1
    let ξ := pullback j cj χ
    pullback j cj A = β →
    (∀ r ∈ Ioo 0 T, ∃ f : C^∞⟮II, N; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ f x}) ∧
      (∀ x, f x ≤ 0) ∧ ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
        0 ≤ β x e + r * ξ x e + manifoldDdc J f f.contMDiff x e) →
    ∃ q : ℝ → SmoothRiemannianMetric II N, nativeDiscPointTransport j g q ∧
      ∃ D : ℝ, let ν := ENNReal.ofReal (Real.exp D / ((Module.finrank ℂ E).factorial : ℝ)) •
          adaptedVolume h m
        IsFiniteMeasure ν ∧ IsFiniteMeasure (ν.map j) ∧
        ∀ t ∈ Ioo 0 b, riemannianVolumeMeasure II N (q t) ≤ ν ∧
          riemannianVolumeMeasure II V (g t) ≤ ν.map j := by
  intro cj ξ he poles
  obtain ⟨p, cp, hp, hμ, -, hl, hcurv, q, hq, hv, hsol⟩ :=
    restart_weight j hj hr h hin.2.2.2.1 B (hb.trans hbT) hs sol hg
  obtain ⟨L, hmin⟩ := low p cp hp hμ
  rw [he] at hsol
  obtain ⟨D, hfin, bound⟩ := terminal_domination h k m U β σ hin p cp hp hl ξ
    hcurv hmin hb hbT hsol poles hε initial
  refine ⟨q, hq, D, hfin, Measure.isFiniteMeasure_map _ _, ?_⟩
  intro t ht
  have hle := (bound t ht).2
  have hle' := Measure.map_mono_of_aemeasurable hle (hv t).measurable.aemeasurable
  rw [(hv t).map_eq] at hle'
  exact ⟨hle, hle'⟩

end MMPCheck
end
