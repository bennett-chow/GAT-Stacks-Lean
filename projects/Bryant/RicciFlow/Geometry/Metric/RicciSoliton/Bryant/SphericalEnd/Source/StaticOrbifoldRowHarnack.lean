/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldLiYau
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldRowRegularity

/-! # Differential Harnack for the actual raw compact-test kernel evolutions -/
open Set Filter Bundle Manifold Real Bamler MetricFlow
open scoped ContDiff Manifold NNReal ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {F : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X F}

/-- Add a positive constant, apply Li--Yau on an interior time slab, and send its
left endpoint to the actual initial time. No positivity of the original test is required. -/
theorem CylindricalModel.differentialHarnack_orbifold_row (H : CylindricalModel g f)
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
    (hRic : ∀ p (z : (A.chart p).Domain), metricRicciAt (g.lift p) z = 0)
    (hzero : ∀ p, gradFun (g.lift p) (f.lift p) (A.chart p).origin = 0)
    (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) (hn : ∀ x, 0 ≤ φ x)
    (s : Iio (0 : ℝ)) {r : ℝ} (hr : r ∈ Ioo (s : ℝ) 0) (o : X) :
    let P := kernelEvolutionIn e s φ
    0 ≤ 2 * P r o + (r-s)*deriv (fun t => P t o) r := by
  let P := kernelEvolutionIn e s φ
  let z := (A.chart o).origin
  have hrow (t : ℝ) (ht : t ∈ Ioo (s : ℝ) 0) (p : X) :=
    heat_on_uniformizer_of_zero_drift he hzero φ hK hn s ht p
  obtain ⟨C,hC⟩ := H.exists_lipschitz_row_time he φ hK hn
  obtain ⟨L,_,hL⟩ := g.exists_lipschitzWith_of_smooth_compact H.length φ hK
  let D := RealTimeInterval.openInterval (s : ℝ) 0 r hr
  have h (a : ℝ) (ha : a ∈ Ioo (s : ℝ) r) :
      0 ≤ 2*(P r o+(a-s))+(r-a)*deriv (fun t => P t o) r := by
    let ε := a-s
    let U := fun t x => P t x+ε
    have hε : 0 < ε := sub_pos.mpr ha.1
    have low (t : ℝ) (x : X) : ε ≤ U t x :=
      le_add_of_nonneg_left (kernelEvolutionIn_nonneg e s hn t x)
    have hU (p : X) : IsHeatOnStationary D (g.lift p)
        (fun t y => U t ((A.chart p).project y)) := by
      have hJ := (H.jointSmooth_row_on_uniformizer he hRic hzero φ hK hn s p).add
        (contMDiffOn_const (c := ε))
      refine ⟨hJ,hJ.continuousOn,fun t ht => (hrow t ht p).1.add contMDiff_const,?_⟩
      intro t ht y
      let v := fun t y => P t ((A.chart p).project y)
      have hh := ((hrow t ht p).2 y).add_const ε
      change HasDerivAt (fun t => v t y + ε) _ t at hh
      simp only [zero_mul,add_zero]
      change HasDerivAt (fun t => v t y + ε)
        (laplacian (LeviCivita (g.lift p)) (g.lift p) (fun y => v t y + ε) y) t
      rw [show (fun y => v t y + ε) = fun y => ε + v t y from funext fun _ => add_comm ..,
        laplacian_add_const (LeviCivita (g.lift p)) (g.lift p) _
        (Eventually.of_forall fun _ => (hrow t ht p).1.mdifferentiableAt (by simp))
        (gradientFun_mdiffAt (g.lift p) (hrow t ht p).1 y)]
      exact hh
    have hs (t : ℝ) (ht : t ∈ D.regular) : LipschitzWith L (U t) := by
      intro x y
      change edist (P t x+ε) (P t y+ε) ≤ _
      rw [edist_add_right]
      exact lipschitzWith_orbifold_row he H.length φ hK hL s ⟨t,ht.2⟩ ht.1.le x y
    have hT (x : X) : LipschitzOnWith C (fun t => U t x) D.regular := by
      intro t ht b hb
      change edist (P t x+ε) (P b x+ε) ≤ _
      rw [edist_add_right]
      exact hC s x ht hb
    have hI : Icc a r ⊆ D.regular := fun t ht => ⟨ha.1.trans_le ht.1,ht.2.trans_lt hr.2⟩
    have hly := H.liYau_of_static_heat hRic hzero U hU hε (fun t _ => low t) hs hT a r ha.2.le hI o
    let u := fun t y => U t ((A.chart o).project y)
    have hup : 0 < u r z := hε.trans_le (low _ _)
    have hh := (hU o).equation r hr z
    have heq := mul_liYauQuantity_log_eq (g.lift o) r z ((hU o).sliceSmooth r hr)
      hh.differentiableAt hup
    let q := liYauQuantity (g.lift o) (fun t y => log (u t y)) r z
    change (r-a)*q ≤ 2 at hly
    change u r z*q = normGradSqFun (g.lift o) (u r) z/u r z - deriv (fun t => u t z) r at heq
    have hdu : deriv (fun t => u t z) r = deriv (fun t => P t o) r := by
      dsimp only [u,U,z]; rw [A.center]; exact deriv_add_const _
    have huv : u r z = P r o+ε := by dsimp only [u,U,z]; rw [A.center]
    have hnon := div_nonneg (normGradSqFun_nonneg (g.lift o) (u r) z) hup.le
    have hscaled := mul_le_mul_of_nonneg_left hly hup.le
    rw [mul_comm (r-a) q,← mul_assoc,heq,hdu] at hscaled
    have hprod := mul_nonneg hnon (sub_nonneg.mpr ha.2.le)
    rw [huv] at hscaled hprod
    dsimp only [ε] at hscaled hprod
    linarith only [hscaled,hprod]
  have hc : Continuous (fun a : ℝ => 2*(P r o+(a-s))+(r-a)*deriv (fun t => P t o) r) := by fun_prop
  have hlim := ge_of_tendsto
    (hc.continuousAt (x := (s : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ a in 𝓝[>] (s : ℝ), 0 ≤ 2*(P r o+(a-s))+(r-a)*deriv (fun t => P t o) r by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.1)]
        with a ha hb
      exact h a ⟨ha,hb⟩)
  simpa only [sub_self,add_zero] using hlim

end BryantOrbifold
