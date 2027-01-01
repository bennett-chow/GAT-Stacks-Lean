/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedLevelCollar
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedQuadraticWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedSlabPinching

/-!
# Pinched level collars at marked centers

The same small graph simultaneously gives a quantitative level collar, scalar
control on its long band, and strict radial Ricci pinching on its middle. The
metric control uses the genuine large marked metric window before recentering.
-/

open Bundle Set Filter Metric Manifold Function Topology
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open BryantLaw
noncomputable section
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "S" => RoundLink
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Metric, curvature and orientation data of a physical potential level collar.
Both bounding balls use the intrinsic distance of the unscaled soliton metric. -/
structure PinchedLevelNeck (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (z : M) (r R b η : ℝ) where
  collar : S × ℝ → M
  openEmbedding : IsOpenEmbedding collar
  short : collarBand collar ⊆ riemannianBallOf g z r
  capture : riemannianBallOf g z (6*r) ⊆ openCollarBand collar b
  observed : openCollarBand collar b ⊆ riemannianBallOf g z R
  scalar : ∀ x ∈ openCollarBand collar b, metricScalarAt g x < η
  level : ∀ y, f (collar (y,0)) = f z
  side : (∀ y v, v ∈ Ioo (-(1/4 : ℝ)) 0 → f (collar (y,v)) < f z) ∨
    (∀ y v, v ∈ Ioo 0 (1/4 : ℝ) → f (collar (y,v)) < f z)
  pinched : ∀ y, let x := collar (y,0)
    let V := gradFun g f x
    2 * ricciTensor g x V V < metricScalarAt g x * normGradSqFun g f x

namespace MarkedRoundCylinderConvergence
variable [SigmaCompactSpace M] (D : MarkedRoundCylinderConvergence g)

/-- The metric and level controls are simultaneous on one collar at the physical
marked center. The quantitative upper bound for the scalar tends to zero at
precisely the original spatial scaling rate. -/
theorem eventually_pinchedLevelNecks {d r b A W E : ℝ} (hd : 0 ≤ d)
    (hdiam : ∀ p q, riemannianEDistOf
      (scaleMetric D.linkScale D.linkScale_pos roundLinkMetric) p q ≤ ENNReal.ofReal d)
    (hr : 2 * (d + 2) < r) (hb : 12 * r < b) (hA : d + (b + 1) < A)
    (hW : A < W) (hg : D.GramOn W) (hs : gradientRicciSoliton g (-f) 0)
    (hE : ∀ x, hamiltonEnergy g f x = E) :
    ∀ᶠ n in atTop, Nonempty (PinchedLevelNeck g f (D.chart n (D.angle,0))
      (r / D.scale n) (2*A / D.scale n) (b + 1/4) ((6/D.linkScale + 1) * D.scale n ^ 2)) := by
  have hA₁ : 2 ≤ A := by linarith
  have h₁ := D.eventually_cylinder_bands hd hdiam (by norm_num : (0:ℝ)<2) hr hb
    (show d + b < A by linarith) hW hg
  have h₂ := D.eventually_cylinder_bands hd hdiam (by norm_num : (0:ℝ)<2) hr
    (show 12 * r < b + 1 by linarith) hA hW hg
  have hsc := (Metric.tendstoUniformlyOn_iff.mp
    (D.scaled_scalar_uniform_on_slab (by linarith : 0 < W) hW hg)) 1 one_pos
  filter_upwards [D.eventually_hasOrientedLevelCollar (by linarith : 1 ≤ A) hs hE,
    D.eventually_radial_pinching hs hE,h₁,h₂,hsc] with n hn hpin hball hlarge hscalar
  obtain ⟨e,u,he,hEq,hu,hO,hm,hside⟩ := hn
  let F := D.chart n
  let E' := e ∘ shiftCollar u
  have heqC {s : ℝ} (hsA : s ≤ A) :
      e '' (univ ×ˢ Icc (-s) s) = F '' (univ ×ˢ Icc (-s) s) :=
    Set.image_congr (fun z hz => hEq ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩)
  have heqO {s : ℝ} (hsA : s ≤ A) : openCollarBand e s = F '' (univ ×ˢ Ioo (-s) s) :=
    Set.image_congr (fun z hz => hEq ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩)
  have hsmall : collarBand E' ⊆ F '' (univ ×ˢ Icc (-2 : ℝ) 2) := by
    apply (collarBand_comp_shift_subset e u hu).trans
    rw [heqC (by linarith)]
    exact image_mono (fun z hz => ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩)
  have hbig : F '' (univ ×ˢ Ioo (-b) b) ⊆ openCollarBand E' (b+1/4) := by
    have h := openCollarBand_subset_comp_shift (b := b+1/4) e u hu
    rw [add_sub_cancel_right,heqO (by linarith)] at h
    exact h
  have hout : openCollarBand E' (b+1/4) ⊆ F '' (univ ×ˢ Ioo (-(b+1)) (b+1)) := by
    apply (openCollarBand_comp_shift_subset e u hu).trans
    rw [heqO (by linarith)]
    exact image_mono (fun z hz => ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩)
  refine ⟨⟨E',hO,hsmall.trans hball.1,?_,hout.trans hlarge.2.2,?_,hm,hside,?_⟩⟩
  · rw [show 6 * (r / D.scale n) = 6*r / D.scale n by ring]
    exact hball.2.1.trans hbig
  · rintro x hx
    obtain ⟨z,hz,rfl⟩ := hout hx
    have h := hscalar z ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩
    rw [Real.dist_eq,abs_lt] at h
    have hh : metricScalarAt g (F z) / D.scale n ^ 2 < 6 / D.linkScale + 1 := by
      rw [div_eq_inv_mul]
      change _ * metricScalarAt g (D.chart n z) < _
      linarith [h.1]
    exact (div_lt_iff₀ (sq_pos_of_pos (D.scale_pos n))).mp hh
  · intro y
    apply hpin
    refine ⟨(y,u y),⟨mem_univ _,by linarith [(hu y).1],by linarith [(hu y).2]⟩,?_⟩
    change _ = e (y, (0:ℝ) + u y)
    rw [zero_add]
    exact (hEq ⟨mem_univ _,by linarith [(hu y).1],by linarith [(hu y).2]⟩).symm

end MarkedRoundCylinderConvergence
end BryantBlueprint
