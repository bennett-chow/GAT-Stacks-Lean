/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGaussianMass

/-! # Convex truncation of a quadratic well -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The same bump and scale work for every metric with the upper
Laplacian bound on a single compact sublevel. -/
def nativeQuadraticBumpContract (p : M) (v : Sc) : Prop :=
  ∀ b D₀ : ℝ, 0 < b → 0 ≤ D₀ → (∀ x, 0 ≤ v x) → v p = 0 →
    IsCompact {x | v x ≤ 2 * b} →
    ∃ (h : Sc) (c L : ℝ), HasCompactSupport h ∧ (∀ x, h x ∈ Icc 0 1) ∧ h p = 1 ∧
      0 < c ∧ 0 ≤ L ∧ c * L = D₀ ∧
      (∀ x, min (v x) b ≤ c * (1 - h x)) ∧
      ∀ g : SmoothRiemannianMetric I M, (∀ x, v x ≤ 2 * b → ΔG g v x ≤ D₀) →
        ∀ x, -L ≤ ΔG g h x

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private laplace_off from RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion
open private profile_le from RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison

private lemma truncation_deficit {b : ℝ} (hb : 0 < b) (s : ℝ) :
    0 < rho 2 ∧ min s b ≤ b * rho 2 * (1 - (rho 2)⁻¹ * rho (2 + (-b⁻¹) * s)) := by
  obtain ⟨hc, _, _, _, hp, _, c, h₀, hl⟩ := rho_spec
  have hm := monotone_of_deriv_nonneg (hc.differentiable (by simp)) (fun x => (hp x).1)
  have h₂ := hl 2 (by norm_num)
  have hh : 0 < rho 2 := by linarith only [h₂, h₀.2]
  refine ⟨hh, ?_⟩
  rw [mul_sub, mul_one, ← mul_assoc, mul_assoc b, mul_inv_cancel₀ hh.ne', mul_one]
  let u := 2 + (-b⁻¹) * s
  rcases le_total s b with h | h
  · have h₁ : 1 ≤ u := by
      unfold u
      field_simp
      linarith
    rw [min_eq_left h, h₂, hl u h₁]
    unfold u
    field_simp
    exact le_of_eq (by ring)
  · have h₁ : u ≤ 1 := by
      unfold u
      field_simp
      linarith
    rw [min_eq_right h]
    have hu := mul_le_mul_of_nonneg_left (hm h₁) hb.le
    rw [hl 1 le_rfl] at hu
    change b ≤ b * rho 2 - b * rho u
    linarith only [hu, congrArg (fun r : ℝ => b * r) h₂]

omit [SigmaCompactSpace M] in
/-- The scaled lower Laplacian cost equals the original upper bound. -/
theorem native_quadratic_bump (p : M) (v : Sc) : nativeQuadraticBumpContract p v := by
  intro b D₀ hb hD hn hp hk
  obtain ⟨hc, _, hz, _, h₁, h₂, _⟩ := rho_spec
  have hm := monotone_of_deriv_nonneg (hc.differentiable (by simp)) (fun x => (h₁ x).1)
  have hr := (truncation_deficit hb 0).1
  let f : Sc := ContMDiffMap.const 2 + (-b⁻¹) • v
  let w : Sc := ⟨fun x => rho (f x), hc.contMDiff.comp f.contMDiff⟩
  let h : Sc := (rho 2)⁻¹ • w
  let c := b * rho 2
  have hpos : 0 < c := mul_pos hb hr
  have hs : tsupport h ⊆ {x | v x ≤ 2 * b} := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    by_contra hx'
    have hy : f x ≤ 0 := by
      change 2 + (-b⁻¹) * v x ≤ 0
      have ht : 2 * b < v x := lt_of_not_ge hx'
      field_simp
      linarith
    apply hx
    change (rho 2)⁻¹ * rho (f x) = 0
    rw [hz _ hy, mul_zero]
  have hL : 0 ≤ D₀ / c := div_nonneg hD hpos.le
  refine ⟨h, c, D₀ / c, hk.of_isClosed_subset (isClosed_tsupport h) hs,
    ?_, ?_, hpos, hL, mul_div_cancel₀ _ hpos.ne', fun x => (truncation_deficit hb (v x)).2, ?_⟩
  · intro x
    have hle : f x ≤ 2 :=
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inv_pos.mpr hb).le) (hn x))
    exact ⟨mul_nonneg (inv_pos.mpr hr).le (profile_le (f x)).1,
      (mul_le_mul_of_nonneg_left (hm hle) (inv_pos.mpr hr).le).trans
        (inv_mul_cancel₀ hr.ne').le⟩
  · change (rho 2)⁻¹ * rho (2 + (-b⁻¹) * v p) = 1
    rw [hp, mul_zero, add_zero, inv_mul_cancel₀ hr.ne']
  intro g hv x
  by_cases hx : x ∈ tsupport h
  · have he : ΔG g f x = -b⁻¹ * ΔG g v x := by
      unfold f
      rw [Δ_g_add, Δ_g_const, zero_add, laplace_scale]
    have he' := mul_le_mul_of_nonpos_left (hv x (hs hx)) (neg_nonpos.mpr (inv_pos.mpr hb).le)
    have hlow : -(b⁻¹ * D₀) ≤ ΔG g w x := by
      rw [show ΔG g w x = _ from Δ_g_comp_smooth g f rho hc x, he]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (h₂ _) (metric_inner_self_nonneg _ x _))
      calc
        _ = 1 * (-b⁻¹ * D₀) := by ring
        _ ≤ deriv rho (f x) * (-b⁻¹ * D₀) :=
          mul_le_mul_of_nonpos_right (h₁ _).2
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr hb).le) hD)
        _ ≤ _ := mul_le_mul_of_nonneg_left he' (h₁ _).1
    rw [show ΔG g h x = _ from laplace_scale g (rho 2)⁻¹ w x]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow (inv_pos.mpr hr).le)
    unfold c
    field_simp
  rw [laplace_off g h hx]
  exact neg_nonpos.mpr hL

end DifferentialGeometry.PDE.RicciFlow
end
