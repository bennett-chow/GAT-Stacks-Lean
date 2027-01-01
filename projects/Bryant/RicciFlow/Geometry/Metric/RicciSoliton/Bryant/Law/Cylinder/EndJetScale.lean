/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetScale
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RescaledCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PotentialLevels

/-! # Uniform curvature jet bounds on an escaping potential band

The intrinsic end hypothesis controls derivatives on the original soliton.
On any region `f ≥ c R` these bounds take the usual parabolic scale
`1 / sqrt R`, uniformly for every tensor in a finite list of derivative orders. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private theorem scaled_sqrt_le {u K c r s : ℝ} (k : ℕ) (hK : 0 ≤ K) (hc : 0 < c)
    (hr : 0 < r) (hcr : c * r ≤ s) (hu : u ≤ K / s ^ k) :
    √u ≤ √(K / c ^ k) * (√r)⁻¹ ^ k := by
  have hp := mul_pos hc hr
  have hu' : u ≤ K / (c * r) ^ k :=
    hu.trans (div_le_div_of_nonneg_left hK (pow_pos hp _) (pow_le_pow_left₀ hp.le hcr _))
  apply (Real.sqrt_le_sqrt hu').trans_eq
  have h : √(r ^ k) = (√r) ^ k := by
    clear hu hu'
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hr.le _), ih, pow_succ]
  rw [mul_pow,Real.sqrt_div hK,Real.sqrt_div hK,Real.sqrt_mul (pow_nonneg hc.le _),h,inv_pow]
  ring

/-- The actual curvature of the soliton has scale-uniform jets at every point
of the entire exterior sublevel complement. -/
theorem eventually_curvature_scale_jets (C : NormalEndChart g f)
    (h : C.ScaledCurvatureEstimates) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ x, c * R ≤ f x →
      ScaleJetBound g (metricRm04 g) x m 2 (√R)⁻¹ K := by
  have single (j : ℕ) : ∃ K ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ x, c * R ≤ f x →
      covariantJetSize g (metricRm04 g) j x ≤ K * (√R)⁻¹ ^ (2 + j) := by
    obtain ⟨H,hH,hh⟩ := h j
    let A := iterCov g 4 (metricRm04 g) j
    obtain ⟨s,hs⟩ := C.tail_to_potential (P := fun x =>
      normSq0S g x (4 + j) (A x) ≤ H / (f x) ^ (2 + j)) (by
        filter_upwards [hh,tendsto_comap.eventually_gt_atTop C.start] with v hv hstart
        rwa [C.potential_eq v ((C.source_iff v).mpr hstart)])
    refine ⟨√(H / c ^ (2 + j)),Real.sqrt_nonneg _,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (s / c)] with R hR hRs
    intro x hx
    apply scaled_sqrt_le _ hH hc hR hx
    exact hs x ((div_le_iff₀ hc).mp hRs |>.trans (by linarith only [hx]))
  induction m with
  | zero =>
    obtain ⟨K,hK,h⟩ := single 0
    refine ⟨K,hK,?_⟩
    filter_upwards [h] with R hR
    intro x hx j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact hR x hx
  | succ m ih =>
    obtain ⟨K,hK,h⟩ := ih
    obtain ⟨L,hL,h'⟩ := single (m + 1)
    refine ⟨max K L,le_max_of_le_left hK,?_⟩
    filter_upwards [h,h'] with R hR hR'
    intro x hx j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (hR x hx j (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity))
    · exact (hR' x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end BryantLaw
