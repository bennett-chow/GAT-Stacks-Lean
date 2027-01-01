/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PolarBandCapture

/-! # Capturing an entire marked ball inside a fixed physical polar sheet -/
noncomputable section
open Set Filter Manifold Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc 4) Y] [IsManifold I₄ ∞ Y]

/-- Bounded distance to one marked polar core captures the entire fixed-radius ball. -/
theorem eventually_ball_in_polar_middle [T2Space Y] {A W b r d s L D : ℝ}
    (hWA : W < A) (t : Iio (0 : ℝ)) (G : ℕ → SmoothRiemannianMetric I₄ Y)
    (f : ℕ → Euc 4 → Y) (h : ∀ n, IsLocalDiffeomorphOn I₄ I₄ ∞ (f n) (roundBandOpen (-A) A))
    (hi : ∀ n, InjOn (f n) (roundBandOpen (-A) A))
    (hc : MapCInfConvergenceOnCompacts (roundBandOpen (-A) A)
      (fun n => pullbackMetricCoefficients (G n) (f n))
      (pullbackMetricCoefficients (cylinderSliceMetric t) roundPolarDiffeomorph.symm))
    (q : RoundLink) (hd : 0 ≤ d)
    (hdiam : ∀ x y, riemannianEDistOf (scaleMetric (-4 * (t : ℝ))
      (by linarith [show (t : ℝ) < 0 from t.2])
      (roundMetric (E := Euc 4) (n := 3))) x y ≤ ENNReal.ofReal d)
    (hs : 0 < s) (hr : 2 * (d + s) < r) (hb : 12 * r < b) (hW : d + b < W)
    (hL : L + D ≤ 5 * r) (hD : 0 ≤ D) (hL₀ : 0 ≤ L) (p : ℕ → Y)
    (hnear : ∀ᶠ n in atTop, ∃ y ∈ f n '' (roundBandOpen (-s) s : Set (Euc 4)),
      riemannianEDistOf (G n) (p n) y < ENNReal.ofReal L) :
    ∀ᶠ n in atTop, ∀ z ∈ riemannianClosedBallOf (G n) (p n) D,
      ∃ x ∈ (univ : Set RoundLink) ×ˢ Ioo (-b) b, f n (roundPolarMap x) = z := by
  filter_upwards [eventually_polarBandChart_quadratic hWA t G f h hi hc,hnear] with n hn hnear
  let F := polarBandChart (f n) (h n) (hi n)
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,hclose⟩ := hnear
  intro z hz
  apply exists_mark_in_middle_band _ (G n) F q hd hdiam hs hr hb hW hL (add_nonneg hL₀ hD)
    (by rw [show F.source = _ from polarBandChart_source _ _ _]
        exact fun z hz => ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩)
    (fun z hz v => (hn z hz v).1) (fun z hz v => (hn z hz v).2) z
  refine ⟨x,⟨mem_univ _,Ioo_subset_Icc_self hx.2⟩,?_⟩
  calc
    riemannianEDistOf (G n) (F x) z ≤ riemannianEDistOf (G n) (F x) (p n) +
        riemannianEDistOf (G n) (p n) z := riemannianEDistOf_triangle _ _ _ _
    _ ≤ ENNReal.ofReal L + ENNReal.ofReal D := add_le_add
      ((riemannianEDistOf_comm (G n) _ _).trans_le hclose.le)
      hz
    _ = ENNReal.ofReal (L+D) := (ENNReal.ofReal_add hL₀ hD).symm

end BryantBlueprint.SphericalEnd
