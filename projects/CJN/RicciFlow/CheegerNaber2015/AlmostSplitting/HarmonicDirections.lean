/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ProductPoles
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarPole

/-!
# Harmonic coordinates along every Euclidean direction of a large product ball

A single based metric approximation produces the poles and all compatible
linear coordinates. No harmonic function, Hessian bound, or Gram hypothesis
is required as input.
-/

noncomputable section

open Bundle Manifold Set Metric WithLp
open scoped Manifold ContDiff ENNReal InnerProductSpace

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- One centered scalar splitting in every unit direction, approximating the
corresponding linear functional on the specified common product coordinates.
The pointed GH hypothesis uses the distortion and density on the buffered
target ball that define pointed GH convergence. -/
theorem exists_harmonic_directions_of_product_approximation (n : ℕ) (hn : 2 ≤ n)
    {r ε ζ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 4 * r < d⁻¹ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) →
      ∀ {k : ℕ} {Y : Type*} [PseudoMetricSpace Y] (y₀ : Y),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (Eucl n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      ∀ (F : ball p d⁻¹ → WithLp 2 ((Euc k) × Y)),
      (∀ x : ball p d⁻¹, x.val = p → F x = toLp 2 (0, y₀)) →
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ d) →
      (∀ z ∈ ball (toLp 2 (0, y₀)) (d⁻¹ - d), ∃ x, dist (F x) z ≤ d) →
      ∀ v : Euc k, ‖v‖ = 1 → ∃ h : M → ℝ, h p = 0 ∧
        IsComponentSplittingOnBall g (fun _ : Fin 1 => h) p r ε ∧
        ContMDiffOn (Eucl n) 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g p (4 * r)) ∧
        (∀ x ∈ riemannianBallOf g p (4 * r), laplacian (LeviCivita g) g h x = 0) ∧
        ∀ x : ball p d⁻¹, x.val ∈ riemannianBallOf g p (4 * r) →
          |h x.val - ⟪v, (F x).fst⟫_ℝ| ≤ ζ := by
  obtain ⟨t, L₀, ht, hL₀, hscalar⟩ := exists_scalar_splitting_of_remote_poles.{u} n hn hr hε
    (by positivity : 0 < ζ / 3)
  let R := 4 * r + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let L := max (L₀ + 2) (max (2 * R) (3 * R ^ 2 / ζ))
  have hL : 0 < L := (by linarith : 0 < L₀ + 2).trans_le (le_max_left _ _)
  have h2R : 2 * R ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hbudget : 3 * R ^ 2 / ζ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  let d := min 1 (min (t / 7) (min (ζ / 12) (1 / (L + 2))))
  have hd : 0 < d := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hrest := min_le_right 1 (min (t / 7) (min (ζ / 12) (1 / (L + 2))))
  have hdt : d ≤ t / 7 := hrest.trans (min_le_left _ _)
  have hrest₂ := hrest.trans (min_le_right _ _)
  have hdζ : d ≤ ζ / 12 := hrest₂.trans (min_le_left _ _)
  have hdinv : d ≤ 1 / (L + 2) := hrest₂.trans (min_le_right _ _)
  have hlarge : L + 2 ≤ d⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hd]
    simpa only [one_div] using hdinv
  have hLS : L < d⁻¹ - d := by linarith
  have h4r : 4 * r < d⁻¹ := by dsimp [R] at h2R; linarith
  refine ⟨d, hd, hd1, h4r, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k Y _ y₀
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (Eucl n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro F hp hdist hdense v hv
  have hRt : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * t) := fun x w =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left (by linarith : d ≤ t)
      (neg_nonpos.mpr (Nat.cast_nonneg _))) (metric_inner_self_nonneg g x w)).trans (hRic x w)
  have hS : 0 < d⁻¹ := inv_pos.mpr hd
  have hRL : 2 * (4 * r + d) ≤ L := by dsimp [R] at h2R; linarith
  obtain ⟨a, b, ha, hb, hex, hproj⟩ := exists_remote_poles_of_product_approximation p y₀
    hS hL hLS hRL F (hp ⟨p, mem_ball_self hS⟩ rfl) hdist hdense v hv
  have hfar : L₀ ≤ L - 2 * d := by linarith [le_max_left (L₀ + 2) (max (2 * R) (3 * R ^ 2 / ζ))]
  obtain ⟨h, hc, hs, hsm, hh, hap⟩ := hscalar M g hg p a b hRt (hfar.trans ha) (hfar.trans hb)
    (hex.trans (by linarith))
  refine ⟨h, hc, hs, hsm, hh, ?_⟩
  intro x hx
  have hxp : dist x.val p ≤ 4 * r := by
    rw [dist_comm]
    exact (ENNReal.toReal_lt_of_lt_ofReal hx).le
  have hgeom := abs_le.mp (hproj x hxp)
  have han := abs_le.mp (hap x.val hx)
  have hterm : (4 * r + d) ^ 2 / L ≤ ζ / 3 := by
    apply (div_le_iff₀ hL).mpr
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 4 * r + d) hR.le).mpr
      (by dsimp [R]; linarith : 4 * r + d ≤ R)
    nlinarith only [hsq, (div_le_iff₀ hζ).mp hbudget]
  have hl : -(ζ / 3) ≤ h x.val - (dist a.val x.val - dist a.val p) := han.1
  have hu : h x.val - (dist a.val x.val - dist a.val p) ≤ ζ / 3 := han.2
  exact abs_le.mpr ⟨by linarith [hgeom.1], by linarith [hgeom.2]⟩

end DifferentialGeometry
