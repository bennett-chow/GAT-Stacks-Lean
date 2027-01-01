/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFormLineBound
import OriginalExteriorLineSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Oscillation from an exponential metric comparison -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation
variable [CompactSpace M] [ConnectedSpace M]

/-- One comparison on the original carriers bounds oscillation
simultaneously over all the admissible potentials. -/
def nativeMetricOscillationContract : Prop :=
  ∀ (θ : DifferentialForm II M 2) (P A : ℝ), 0 < P → 0 ≤ A →
    (∀ y, SemiposAt θ y) →
    ∃ C : ℝ, ∀ (f : C^∞⟮II, M; ℝ⟯) (m : ℝ),
      let Ω := θ + manifoldDdc JJ f f.contMDiff
      (∀ y, m ≤ f y) → (∃ y, f y = m) → (∀ y, SemiposAt Ω y) →
      (∀ (y : M) (v : TangentSpace II y), Ω y ![v, JJ y v] ≤
        A * Real.exp (P * (f y - m)) * θ y ![v, JJ y v]) →
      ∀ z, f z - m ≤ C

private theorem form_trace_pair {A D N B T t : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hn : 0 ≤ N) (hb : 0 ≤ B)
    (h : B ≤ D * N) (hl : 0 ≤ B + T / 2) (hu : B + T / 2 ≤ A * Real.exp t * B) :
    -(2 * (A + 1) * D) * N ≤ T ∧ T ≤ 2 * (A + 1) * D * Real.exp t * N := by
  constructor
  · linarith only [h, hl, mul_nonneg ha (mul_nonneg hd hn)]
  · have ht := (Real.exp_pos t).le
    linarith only [hu, hb, mul_le_mul_of_nonneg_left h (mul_nonneg ha ht),
      mul_nonneg (mul_nonneg hd hn) ht]

/-- The metric comparison yields the local trace estimates for
the original scalar functions on this same compact manifold. -/
theorem native_metric_oscillation : nativeMetricOscillationContract (E := E) (M := M) := by
  intro θ P A hp ha hθ
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let R := fun (u : M → ℝ) (m : ℝ) =>
    ∃ f : C^∞⟮II, M; ℝ⟯, u = f ∧
      let Ω := θ + manifoldDdc JJ f f.contMDiff
      (∀ y, SemiposAt Ω y) ∧ ∀ (y : M) (v : TangentSpace II y),
        Ω y ![v, JJ y v] ≤ A * Real.exp (P * (f y - m)) * θ y ![v, JJ y v]
  obtain ⟨C, hC⟩ := native_potential_oscillation (Measure.addHaar : Measure E) P hp R (by
    intro x
    obtain ⟨U, D, hu, hd, h⟩ := native_form_line_bound θ x
    refine ⟨U, 2 * (A + 1) * D, hu, by positivity, ?_⟩
    rintro u m ⟨f, rfl, hl, hh⟩ _ _ p hpx
    obtain ⟨hf, he⟩ := native_chart_ddc x f p hpx.2
    refine ⟨hf.of_le (by simp), fun v => ?_⟩
    let c := chartAt E x
    let y := c.symm p
    let w := mfderiv II II c.symm p v
    obtain ⟨hb, hw⟩ := h p hpx v
    have hD := (hw (manifoldDdc JJ f f.contMDiff)).trans (he v)
    have h₀ := hl y w
    have h₁ := hh y w
    rw [form_add_apply, hD] at h₀ h₁
    exact form_trace_pair ha hd (sq_nonneg ‖v‖) (hθ y w) hb h₀ h₁)
  refine ⟨C, ?_⟩
  intro f m Ω hm hmin hl hh
  exact hC f m ⟨f, rfl, hl, hh⟩ f.contMDiff.continuous hm hmin

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_oscillation))

end DifferentialGeometry.PDE.RicciFlow
end
