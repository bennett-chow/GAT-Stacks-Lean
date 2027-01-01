/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact
import OriginalAffineBallSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Cutoff estimate for the first derivatives of the chart metric -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- For any compact region in an open chart, two metric orders
and third order log volume bounds control all cutoff first derivatives. -/
def nativeChartCutoffDerivativeContract : Prop :=
  ∀ (x : M) (b : Frame) (V U : Set E) (ρ : E → ℝ) (R C : ℝ),
    let c := chartAt E x
    IsCompact V → IsOpen U → V ⊆ U → U ⊆ c.target →
    (∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) → (∀ z ∈ V, ρ z ≠ 0 → V ∈ 𝓝 z) →
    1 ≤ R → 0 ≤ C → (∀ i, ‖b i‖ ≤ R) →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
      DifferentialForm.exteriorDerivative Ω = 0 →
      let g := fun p a d => DifferentialForm.chartPullback c Ω p ![a, Complex.I • d]
      let W := fun p => Matrix.of fun i j => g p (b i) (b j)
      nativeJetBound U C 3 (fun p => Real.log (Real.sqrt (W p).det)) →
      (∀ z ∈ V, ∀ a : E, ‖a‖ ^ 2 ≤ R * g z a a ∧ g z a a ≤ R * ‖a‖ ^ 2) →
      ∀ z ∈ V, ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
        |ρ z * fderiv ℝ (fun p => g p a d) z v| ≤ D

open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection
open private direction_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact

private theorem cutoff_component_bound (K R x a d v : ℝ) (hk : 1 ≤ K) (hr : 1 ≤ R)
    (ha : 0 ≤ a ∧ a ≤ R) (hd : 0 ≤ d ∧ d ≤ R) (hv : 0 ≤ v ∧ v ≤ R)
    (h : x ^ 2 ≤ nativeTraceCeiling K * (a * d * v)) :
    |x| ≤ Real.sqrt (nativeTraceCeiling K * (R * R * R)) := by
  have hk₀ := zero_le_one.trans hk
  have hr₀ := zero_le_one.trans hr
  have hc : 0 ≤ nativeTraceCeiling K := by
    unfold nativeTraceCeiling nativeTraceWeight
    positivity
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul ha.2 hd.2 hd.1 hr₀)
      hv.2 hv.1 (mul_nonneg hr₀ hr₀)) hc))

/-- Apply the homogeneous estimate twice in the derivative
formula, with a constant chosen before the form. -/
theorem native_chart_cutoff_derivative :
    nativeChartCutoffDerivativeContract (E := E) (M := M) := by
  intro x b V U ρ R C c hv hu hsub ht hρ hi hr hC hb
  obtain ⟨K, hk, hdata⟩ := native_uniform_contact E b V ρ R C hv hρ hr hC hb
  let B := Real.sqrt (nativeTraceCeiling K * (R * R * R))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨B + B, add_nonneg hB hB, ?_⟩
  intro Ω ho hp hc g W hl horder z hz a d v ha hd hv'
  obtain ⟨G, hg, hpos, hball⟩ := native_chart_affine_ball Ω ho hp hc x
  have he (p u w : E) : g p u w = G p u w := (hg p u w).symm
  have h₁ (p : E) (h : p ∈ V) (u : E) :
      ‖u‖ ^ 2 ≤ R * G p u u ∧ G p u u ≤ R * ‖u‖ ^ 2 := by
    rw [← he]
    exact horder p h u
  have h₂ := hdata U G _ hu hsub hl h₁
  have hz' := ht (hsub hz)
  have h₃ := hball b V ρ R K hv (hsub.trans ht) hρ hi
    (fun p h => direction_bound R hr (G p) (h₁ p h)) hk h₂ z hz
  have h₄ (u : E) (h : ‖u‖ ≤ 1) : 0 ≤ G z u u ∧ G z u u ≤ R := by
    constructor
    · by_cases h₀ : u = 0
      · simp [h₀]
      exact ((hpos.2 z hz').2 u h₀).le
    · have hl' := pow_le_pow_left₀ (norm_nonneg u) h 2
      rw [one_pow] at hl'
      exact (h₁ z hz u).2.trans (mul_le_of_le_one_right (zero_le_one.trans hr) hl')
  have hm := (native_kahler_connection E c.target G hpos z hz').2.2.2.2.1
  have hsym : ∀ u w, G z u w = G z w u := hpos.1.2.2.1 z hz'
  simp only [he]
  rw [metric_derivative G z ((hpos.2 z hz').1.differentiableAt (by simp)), hm,
    hsym a (nativeKahlerGamma G z v d), mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (cutoff_component_bound K R _ _ _ _ hk hr (h₄ d hd) (h₄ a ha) (h₄ v hv') (h₃ d a v))
    (cutoff_component_bound K R _ _ _ _ hk hr (h₄ a ha) (h₄ d hd) (h₄ v hv') (h₃ a d v)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_cutoff_derivative))

end DifferentialGeometry.PDE.RicciFlow
end
