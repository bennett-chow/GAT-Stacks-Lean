/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedCylinderRecenter
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IntrinsicStageCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IntrinsicCenterFamily
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IntrinsicCenterObservation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Theorem

/-! # Pointed spatial compact smooth convergence at every escaping sequence

The original time-minus-one heat-center charts cover a bounded rescaled ball
around each observer. Rigid cylinder motions and the scalar scale ratio give
actual charts centered at the observer on one exhaustion of the whole cylinder.
-/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Keep the actual intrinsic witnesses when recovering the marked heat centers
from the single metrically spherical tangent of the original closed blowup. -/
theorem SmoothCylindricalModel.intrinsic_spherical_centers (H : SmoothCylindricalModel g f) :
    ∃ C : OverlappingMarkedCenterLimits g, HasIntrinsicMarkedCenters g C.center C.scale := by
  obtain ⟨P,⟨S,hB⟩,⟨s,q,Q,ht,hr⟩,hdom,e,he⟩ := H.limits
  let b : Iio (0 : ℝ) := ⟨s,P.subset s.2⟩
  let x := (e b).symm q
  apply H.exists_intrinsic_marked_center_family hB hdom e he b x
  have hx : e b x = q := (e b).apply_symm_apply q
  intro V hV
  rw [hx] at hV
  exact H.measured_round_tangents hB hdom e he s q Q ht hr V hV

/-- Given any escaping physical points and any scales whose scalar product
tends to 3/2, a subsequence converges on an exhaustion by pointed whole-link
charts to the standard time-minus-one round product, with all covariant jets. -/
theorem SmoothCylindricalModel.exists_subsequence_pointed_cylinder_windows
    (H : SmoothCylindricalModel g f) (p : ℕ → M) (r : ℕ → ℝ)
    (hp : Tendsto p atTop (cocompact M)) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ)))
    (α : RoundLink) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (PointedCylinderWindowLimit g (p ∘ σ) (r ∘ σ) α) := by
  obtain ⟨Z,hZ⟩ := H.intrinsic_spherical_centers
  obtain ⟨L,hobs⟩ := Z.exists_observing_parameters H
  obtain ⟨t,ht,hp₀⟩ := hobs p hp
  obtain ⟨σ,hσ,q,hc,hzero,hD⟩ := hZ t ht
  let c n := Z.scale (t (σ n))
  let z n := Z.center (t (σ n))
  let D n := (hD n).some
  obtain ⟨C,hchart,_,hk,hmark,hscale,hgram⟩ := marked_round_convergence_with_charts_of_stages
    g z c hc hzero ⟨-1, by norm_num⟩ q D
  have hb : ∀ᶠ n in atTop, (p ∘ σ) n ∈
      riemannianBallOf g (C.chart n (C.angle,0)) (L / C.scale n) := by
    filter_upwards [hσ.tendsto_atTop.eventually hp₀] with n hn
    rw [hmark,hscale]
    exact hn
  obtain ⟨b,_,hsample,hR⟩ := SphericalEnd.MarkedRoundCylinderConvergence.capture_and_scalar
    C hgram (p ∘ σ) L hb
  have hR' : Tendsto (fun n => (c n ^ 2)⁻¹ * metricScalarAt g (p (σ n))) atTop (𝓝 (3 / 2 : ℝ)) := by
    simpa only [hscale,hk,comp_apply,show 6 / (-4 * ((⟨-1, by norm_num⟩ : Iio (0:ℝ)) : ℝ)) =
      (3 / 2 : ℝ) by norm_num] using hR
  have hratio := tendsto_metric_scale_ratio hc (fun n => hr (σ n)) hR' (hsc.comp hσ.tendsto_atTop)
  rw [hchart] at hsample
  obtain ⟨J,hJ⟩ := pointedCylinderWindowLimit_of_bounded_lifts g z (p ∘ σ) c (r ∘ σ) hc
    (fun n => hr (σ n)) α q D hsample hratio
  exact ⟨σ ∘ (fun n => n+J),hσ.comp (fun _ _ h => Nat.add_lt_add_right h J),hJ⟩

end BryantBlueprint
