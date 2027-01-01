/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Two metric orders on compact subsets of the actual chart -/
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

/-- Transfer two orders relative to a fixed positive form to
the coordinate norm on a compact subset of its chart. -/
def nativeChartMetricOrdersContract : Prop :=
  ∀ (x : M) (V : Set E) (θ : DifferentialForm II M 2) (C : ℝ),
    let c := chartAt E x
    IsCompact V → V ⊆ c.target → (∀ y, PosAt θ y) → 1 ≤ C →
    ∀ᶠ R : ℝ in atTop, ∀ Ω : DifferentialForm II M 2,
      (∀ (y : M) (w : TangentSpace II y),
        θ y ![w, JJ y w] ≤ C * Ω y ![w, JJ y w] ∧
        Ω y ![w, JJ y w] ≤ C * θ y ![w, JJ y w]) →
      ∀ z ∈ V, ∀ a : E,
        let t := DifferentialForm.chartPullback c Ω z ![a, Complex.I • a]
        ‖a‖ ^ 2 ≤ R * t ∧ t ≤ R * ‖a‖ ^ 2

open private dir_continuous dir_eval dir_lift dir_scale from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionalMaximum
open private core_reciprocal from RicciFlow.Geometry.Flow.RicciFlow.NativeDensityEllipticity

private theorem transfer_unit {t w C B R : ℝ} (ht : 0 < t) (hc : 1 ≤ C) (hb : 1 ≤ B)
    (hr : B * C ≤ R) (ht₁ : 1 ≤ B * t) (ht₂ : t ≤ B)
    (hw₁ : t ≤ C * w) (hw₂ : w ≤ C * t) : 1 ≤ R * w ∧ w ≤ R := by
  have hc₀ : 0 < C := zero_lt_one.trans_le hc
  have hb₀ : 0 ≤ B := zero_le_one.trans hb
  have hw : 0 ≤ w := nonneg_of_mul_nonneg_right (ht.le.trans hw₁) hc₀
  constructor
  · calc
      1 ≤ B * t := ht₁
      _ ≤ B * (C * w) := mul_le_mul_of_nonneg_left hw₁ hb₀
      _ ≤ R * w := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr hw
  · exact hw₂.trans ((mul_le_mul_of_nonneg_left ht₂ hc₀.le).trans ((mul_comm C B).le.trans hr))

/-- Normalize in the model space, transfer the two comparisons
at the physical tangent vector and restore the original scale. -/
theorem native_chart_metric_orders :
    nativeChartMetricOrdersContract (E := E) (M := M) := by
  intro x V θ C c hc hu ht hC
  let Q := fun p : E × E => DifferentialForm.chartPullback c θ p.1 ![p.2, Complex.I • p.2]
  have hQ : ContinuousOn Q (V ×ˢ Metric.sphere (0 : E) 1) :=
    fun p hp => (dir_continuous x θ p (hu hp.1)).continuousWithinAt
  obtain ⟨A, ha⟩ := (hc.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hQ
  have hcl := hc.isClosed.closure_eq
  obtain ⟨B, hb, hab, hB⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop A).and (core_reciprocal θ ht x V (hcl.symm ▸ hc)
      (by rw [hcl]; exact hu)))).exists
  filter_upwards [eventually_ge_atTop (B * C)] with R hr
  intro Ω h z hz a t
  have hs := hu hz
  by_cases h₀ : a = 0
  · have he : t = 0 := by
      unfold t
      rw [h₀]
      exact (DifferentialForm.chartPullback c Ω z).map_coord_zero 0 rfl
    simp [h₀, he]
  let u := ‖a‖⁻¹ • a
  have hn : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h₀
  let w := mfderiv II II c.symm z u
  have hp : 0 < θ (c.symm z) ![w, JJ (c.symm z) w] :=
    ht _ _ (dir_lift x z hs u (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)))
  have h₁ := hB z hz u hn
  have h₂ : Q (z, u) ≤ B := (le_abs_self _).trans ((ha (z, u)
    ⟨hz, by simpa [Metric.mem_sphere] using hn⟩).trans hab)
  have hw := h (c.symm z) w
  have he : θ (c.symm z) ![w, JJ (c.symm z) w] = Q (z, u) := dir_eval x z hs u θ
  obtain ⟨hlo, hhi⟩ := transfer_unit hp hC hb hr (by rw [he]; exact h₁)
    (he.le.trans h₂) hw.1 hw.2
  have hscale : t = ‖a‖ ^ 2 * Ω (c.symm z) ![w, JJ (c.symm z) w] := by
    have he' : mfderiv II II c.symm z a = ‖a‖ • w := by
      let F : E →L[ℝ] TangentSpace II (c.symm z) := mfderiv II II c.symm z
      change F a = ‖a‖ • F (‖a‖⁻¹ • a)
      rw [map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀)]
    unfold t
    rw [← dir_eval x z hs a Ω, he', dir_scale]
  rw [hscale, mul_left_comm R]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hlo (sq_nonneg ‖a‖),
    by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖a‖)⟩

end DifferentialGeometry.PDE.RicciFlow
end
