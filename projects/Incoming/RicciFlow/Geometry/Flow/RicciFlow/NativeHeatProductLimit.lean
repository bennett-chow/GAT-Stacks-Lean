/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatChartField

/-! # Strong convergence of a sequence to the given spatial path -/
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
variable {X : Type*} [MeasurableSpace X]

/-- A product class for a fixed spatial path and a strongly convergent tail representing w. -/
def nativeHeatProductLimitContract (ν : Measure X) : Prop :=
  IsFiniteMeasure ν → ∀ (a b : ℝ) (V : ℝ → Lp ℝ 2 ν) (w : ℕ → ℝ × X → ℝ),
    let τ := volume.restrict (Icc a b)
    let μ := τ.prod ν
    ContinuousOn V (Icc a b) → (∀ᶠ n in atTop, MemLp (w n) 2 μ) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      (∫ x, (w n (t, x) - V t x) ^ 2 ∂ν) ≤ ε) →
    ∃ (v : Lp ℝ 2 μ) (u : ℕ → Lp ℝ 2 μ),
      (∀ᵐ t ∂τ, (fun x => v (t, x)) =ᵐ[ν] (V t : X → ℝ)) ∧
      Tendsto u atTop (𝓝 v) ∧ ∀ᶠ n in atTop, (u n : ℝ × X → ℝ) =ᵐ[μ] w n

open private path_distance from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit

private lemma product_distance {τ : Measure ℝ} [IsFiniteMeasure τ]
    {ν : Measure X} [IsFiniteMeasure ν] {u v : Lp ℝ 2 (τ.prod ν)}
    {w : ℝ × X → ℝ} {V : ℝ → Lp ℝ 2 ν} {δ : ℝ}
    (hu : (u : ℝ × X → ℝ) =ᵐ[τ.prod ν] w)
    (hv : ∀ᵐ t ∂τ, (fun x => v (t, x)) =ᵐ[ν] (V t : X → ℝ))
    (h : ∀ᵐ t ∂τ, (∫ x, (w (t, x) - V t x) ^ 2 ∂ν) ≤ δ) :
    dist u v ^ 2 ≤ τ.real univ * δ := by
  have hi : Integrable (fun p => (u p - v p) ^ 2) (τ.prod ν) :=
    ((Lp.memLp u).sub (Lp.memLp v)).integrable_sq
  rw [path_distance (u := u) (v := v) EventuallyEq.rfl EventuallyEq.rfl,
    integral_prod _ hi, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae hi.integral_prod_left (integrable_const _) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hu, hv, h] with t ht he hb
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
  filter_upwards [ht, he] with x hx hy
  rw [show u (t, x) = w (t, x) from hx, show v (t, x) = V t x from hy]

/-- Fubini transfers the uniform squared error without selecting new time representatives. -/
theorem native_heat_product_limit (ν : Measure X) : nativeHeatProductLimitContract ν := by
  intro hν a b V w τ μ hc hw hl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hV : MemLp V 2 τ :=
    MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) B
      ((ae_restrict_mem measurableSet_Icc).mono hB)
  let v : Lp ℝ 2 μ := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hV.toLp V)
  have hv : ∀ᵐ t ∂τ, (fun x => v (t, x)) =ᵐ[ν] (V t : X → ℝ) := by
    filter_upwards [Lp.uncurry_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hV.toLp V),
      hV.coeFn_toLp] with t ht he
    rw [← he]
    exact ht
  have hx : ∀ n, MemLp (w n) 2 μ → ∃ u : Lp ℝ 2 μ, (u : ℝ × X → ℝ) =ᵐ[μ] w n :=
    fun n hn => ⟨hn.toLp _, hn.coeFn_toLp⟩
  choose! u hu using hx
  refine ⟨v, u, hv, ?_, hw.mono hu⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : 0 ≤ τ.real univ := measureReal_nonneg
  let δ := ε ^ 2 / (τ.real univ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hw, hl δ hd] with n hn he
  have hs := product_distance (hu n hn) hv ((ae_restrict_mem measurableSet_Icc).mono he)
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  apply lt_of_le_of_lt hs
  have heq : (τ.real univ + 1) * δ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
  linarith

end DifferentialGeometry.PDE.RicciFlow
end
