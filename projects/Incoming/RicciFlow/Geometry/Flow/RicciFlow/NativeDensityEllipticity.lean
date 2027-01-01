/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeRicci
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Uniform order from coordinate bounds on a finite cover -/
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

/-- On a finite cover with compact cores, a bound on each
coordinate unit sphere controls all original directions. -/
def nativeDensityEllipticityContract : Prop :=
  ∀ (θ : DifferentialForm II M 2), (∀ y, PosAt θ y) →
    ∀ {N : ℕ} (x : Fin N → M) (U : Fin N → Set E),
    let c := fun i => chartAt E (x i)
    (∀ i, IsCompact (closure (U i))) → (∀ i, closure (U i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ (c i).symm z = y) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (η : DifferentialForm II M 2) (D : ℝ), 0 ≤ D →
      (∀ i, ∀ z ∈ U i, ∀ v : E, ‖v‖ = 1 →
        |DifferentialForm.chartPullback (c i) η z ![v, Complex.I • v]| ≤ D) →
      ∀ y v, |η y ![v, JJ y v]| ≤ B * D * θ y ![v, JJ y v]

open private dir_continuous dir_eval dir_lift dir_unit dir_scale
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionalMaximum

private theorem core_reciprocal (θ : DifferentialForm II M 2) (htp : ∀ y, PosAt θ y)
    (x : M) (U : Set E) (hk : IsCompact (closure U))
    (hs : closure U ⊆ (chartAt E x).target) :
    ∀ᶠ B : ℝ in atTop, ∀ z ∈ U, ∀ v : E, ‖v‖ = 1 →
      1 ≤ B * DifferentialForm.chartPullback (chartAt E x) θ z ![v, Complex.I • v] := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let Q := fun p : E × E =>
    DifferentialForm.chartPullback (chartAt E x) θ p.1 ![p.2, Complex.I • p.2]
  let K := closure U ×ˢ Metric.sphere (0 : E) 1
  have hpos (p : E × E) (hp : p ∈ K) : 0 < Q p := by
    have h := hp.2
    rw [Metric.mem_sphere, dist_zero_right] at h
    have hn := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    unfold Q
    rw [← dir_eval x p.1 (hs hp.1) p.2 θ]
    exact htp _ _ (dir_lift x p.1 (hs hp.1) _ hn)
  have hc : ContinuousOn Q K :=
    fun p hp => (dir_continuous x θ p (hs hp.1)).continuousWithinAt
  obtain ⟨C, hC⟩ := (hk.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
    (hc.inv₀ (fun p hp => (hpos p hp).ne'))
  filter_upwards [eventually_ge_atTop C] with B hb
  intro z hz v hv
  have hp : (z, v) ∈ K := ⟨subset_closure hz, by simpa [Metric.mem_sphere] using hv⟩
  have he : ‖(Q (z, v))⁻¹‖ ≤ B := (hC (z, v) hp).trans hb
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos _ hp))] at he
  exact (div_le_iff₀ (hpos _ hp)).mp (by rw [one_div]; exact he)

private theorem cancel_square {t b d a c : ℝ} (ht : t ≠ 0) (hd : 0 ≤ d)
    (h : |t ^ 2 * a| ≤ d) (hc : 1 ≤ b * (t ^ 2 * c)) : |a| ≤ b * d * c := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ht)
  linarith only [h, mul_le_mul_of_nonneg_left hc hd]

/-- Convert unit bounds by normalizing the inverse image of
each tangent vector. The scale cancels on the two forms. -/
theorem native_chart_order : nativeDensityEllipticityContract (E := E) (M := M) := by
  intro θ htp N x U c hk hs hcover
  obtain ⟨B, hb, hB⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_all.mpr fun i => core_reciprocal θ htp (x i) (U i) (hk i) (hs i))).exists
  refine ⟨B, hb, ?_⟩
  intro η D hd h y w
  by_cases hw : w = 0
  · rw [hw]
    have he (γ : DifferentialForm II M 2) : γ y ![0, JJ y 0] = 0 :=
      (γ y).map_coord_zero 0 rfl
    rw [he η, he θ, abs_zero, mul_zero]
  obtain ⟨i, z, hz, rfl⟩ := hcover y
  have hp := hs i (subset_closure hz)
  obtain ⟨v, hv, t, ht, he⟩ := dir_unit (x i) z hp w hw
  rw [Metric.mem_sphere, dist_zero_right] at hv
  have hi := h i z hz v hv
  have hj := hB i z hz v hv
  rw [← dir_eval (x i) z hp v η, he, dir_scale] at hi
  rw [← dir_eval (x i) z hp v θ, he, dir_scale] at hj
  exact cancel_square ht hd hi hj

end DifferentialGeometry.PDE.RicciFlow
end
