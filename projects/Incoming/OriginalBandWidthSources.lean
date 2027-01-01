/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBandWidth
import OriginalSamplingScaleSources

/-! # Scalar sampling from estimates on the actual fiber -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

open UniformSpace

/-- Geometric estimates before choosing either the sampling power or
the band width. Distances on R and on the completion are separate. -/
def nativeScalarSamplingData {G R Y : Type*} [PseudoMetricSpace G] [MeasurableSpace G]
    [MetricSpace R] [MeasurableSpace R] [BorelSpace R] [MetricSpace Y]
    (j : G → R) (f : R → Y) (μ : Measure G) (mark : Completion G → Y) (L : ℝ≥0) : Prop :=
  Measurable j ∧
  ∃ (ρ : Measure G) (D θ : ℝ), IsFiniteMeasure ρ ∧ 0 ≤ D ∧ 0 < θ ∧
    (∀ B : Set G, MeasurableSet B → μ.real B ≤ D * ρ.real B ^ θ) ∧
    ∀ z : Completion G, let F := {a : R | f a = mark z}
      IsPreconnected F ∧
      ∃ (ν : Measure F) (b C H : ℝ) (k : ℕ) (N : Set R) (W : ℝ → R → ℝ) (e : ℝ → ℝ),
        IsFiniteMeasure ν ∧ 0 < b ∧ 0 ≤ C ∧ 0 ≤ H ∧ 0 < k ∧ MeasurableSet N ∧
        Tendsto e (𝓝[>] 0) (𝓝 0) ∧
        (∀ᶠ r in 𝓝[>] (0 : ℝ),
          let u := fun x : G => dist z (x : Completion G) - W r (j x)
          Measurable (W r) ∧ ContinuousOn (W r) F ∧
          IntegrableOn (fun x => u x ^ 2) (j ⁻¹' N) ρ ∧
          (∫ x in j ⁻¹' N, u x ^ 2 ∂ρ) ≤ C * r ^ 2 ∧
          (∀ δ : ℝ, 0 < δ → C * r ≤ δ → ∀ a : F,
            b - e r / δ ≤ ν.real {v : F | |W r v - W r a| < δ}) ∧
          (∀ x : G, dist (f (j x)) (mark z) ≤ L * r ^ k →
            j x ∈ N ∧ ∃ a : F, dist (j x) a.val ≤ H * r ^ 2) ∧
          ∀ x ∈ N, ∀ a : F, dist x a.val ≤ H * r ^ 2 →
            |W r x - W r a| ≤ C / r * dist x a.val) ∧
        ∀ A : ℕ, 1 < A → ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
          ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ N, ∀ a : F, dist x a.val ≤ H * r ^ 2 →
            |W (r ^ A) x - W r x| ≤ ε r

/-- Sampling for every required ball coefficient and exponent. -/
def nativeGeometricSamplingContract : Prop :=
  ∀ {G R Y : Type*} [PseudoMetricSpace G] [MeasurableSpace G] [BorelSpace G]
    [MetricSpace R] [MeasurableSpace R] [BorelSpace R] [MetricSpace Y]
    (j : G → R) (f : R → Y) (μ : Measure G) [IsFiniteMeasure μ]
    (mark : Completion G → Y) (L : ℝ≥0), nativeScalarSamplingData j f μ mark L →
    ∀ (c : ℝ) (Q : ℕ), 0 < c → Metric.ScalarMarking.Sampling j f μ mark L c Q

/-- Choose the power from the density gain and tube exponent before
selecting the common width. Both samples use the same scalar field. -/
theorem native_geometric_sampling : nativeGeometricSamplingContract := by
  intro G R Y _ _ _ _ _ _ _ j f μ _ mark L hs c Q hc z F
  obtain ⟨hj, ρ, D, θ, hρ, hD, hθ, hdom, hdata⟩ := hs
  obtain ⟨hF, ν, b, C, H, k, N, W, e, hν, hb, hC, hH, hk, hN, he, hall, hchange⟩ := hdata z
  obtain ⟨A, hA, hbad⟩ := native_bad_mass k Q θ hθ
  have hmass := hbad j μ ρ z N W c D C hj hN hc hD hC hdom
    (hall.mono fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
  obtain ⟨ε, hε, hscale⟩ := hchange A hA
  obtain ⟨δ, hδ, hwidth⟩ := native_band_width b C H e ε hb hC hH he hε
  refine ⟨hF, ν, hν, b / 2, half_pos hb, k, A, hk, hA, N, W, δ, hδ, ?_⟩
  filter_upwards [hall, hmass, hscale, self_mem_nhdsWithin] with r hr hsmall hs' hr'
  obtain ⟨_, hcont, _, _, hlaw, htube, hlip⟩ := hr
  obtain ⟨hd, hdC, hhalf, hshift, hnear⟩ := hwidth r hr'
  refine ⟨hd, hcont, fun a => hhalf.trans (hlaw _ hd hdC a), hsmall, ?_⟩
  intro x hx
  obtain ⟨hxN, a, ha⟩ := htube x hx
  exact ⟨hxN, (hs' _ hxN a ha).trans hshift, a, (hlip _ hxN a ha).trans (hnear _ ha)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_geometric_sampling))

end DifferentialGeometry.PDE.RicciFlow
end
