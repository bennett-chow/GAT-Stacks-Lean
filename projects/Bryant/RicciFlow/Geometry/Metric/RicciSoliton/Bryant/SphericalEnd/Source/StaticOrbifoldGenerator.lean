/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldLaplacian

/-! # The unnormalized steady generator on compactly supported tests -/
open Set Filter Manifold
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
noncomputable section
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)
  (f φ : SmoothFunction A)

/-- The gradient pairing in the physical generator is smooth by polarization of
the intrinsic orbifold gradient energy. -/
theorem smooth_driftedHeatOperator : SmoothOnLifts A (driftedHeatOperator g f φ) := by
  let ψ : SmoothFunction A := ⟨fun y => f y + φ y, fun p => (f.smooth_lift p).add (φ.smooth_lift p)⟩
  let L := g.laplacianFunction φ
  have h (x : X) : driftedHeatOperator g f φ x =
      L x + (g.energy ψ x - g.energy f x - g.energy φ x) / 2 := by
    let z := (A.chart x).origin
    have hgrad : gradFun (g.lift x) (ψ.lift x) z =
        gradFun (g.lift x) (f.lift x) z + gradFun (g.lift x) (φ.lift x) z :=
      Operator.gradFun_add _ ((f.lift x).contMDiff.mdifferentiableAt (by simp))
        ((φ.lift x).contMDiff.mdifferentiableAt (by simp))
    let U := gradFun (g.lift x) (f.lift x) z
    let V := gradFun (g.lift x) (φ.lift x) z
    change L x + (g.lift x).inner z U (gradientFun (g.lift x) (φ.lift x) z) =
      L x + ((g.lift x).inner z (gradFun _ (ψ.lift x) z) (gradFun _ (ψ.lift x) z) -
        (g.lift x).inner z U U - (g.lift x).inner z V V) / 2
    apply congrArg (L x + ·)
    rw [hgrad,gradient_eq_gradFun]
    change (g.lift x).inner z U V = ((g.lift x).inner z (U+V) (U+V) -
      (g.lift x).inner z U U - (g.lift x).inner z V V) / 2
    simp only [map_add,add_apply]
    rw [(g.lift x).symm z V U]
    ring
  intro p
  rw [funext h]
  exact (L.smooth_lift p).add (((((g.gradientEnergy ψ).smooth_lift p).sub
    ((g.gradientEnergy f).smooth_lift p)).sub ((g.gradientEnergy φ).smooth_lift p)).div_const 2)

/-- Both terms of the steady generator vanish outside the topological support of the test. -/
theorem hasCompactSupport_driftedHeatOperator (hK : HasCompactSupport (φ : X → ℝ)) :
    HasCompactSupport (driftedHeatOperator g f φ) := by
  apply HasCompactSupport.intro hK
  intro p hp
  have hpr : Tendsto (A.chart p).project (𝓝 (A.chart p).origin) (𝓝 p) := by
    have hh := (A.chart p).continuous_project.continuousAt (x := (A.chart p).origin)
    simpa only [A.center] using hh.tendsto
  have he := (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto hpr
  obtain ⟨hL,hG⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const
    (LeviCivita (g.lift p)) (g.lift p) (χ := φ.lift p) he
  change laplacian (LeviCivita (g.lift p)) (g.lift p) (φ.lift p) _ +
    (g.lift p).inner _ _ (gradientFun (g.lift p) (φ.lift p) _) = 0
  rw [hL,hG,map_zero,add_zero]

/-- A uniform absolute bound for the generator of a single compact smooth test. -/
theorem exists_abs_driftedHeatOperator_le (hK : HasCompactSupport (φ : X → ℝ)) :
    ∃ C : ℝ≥0, ∀ x, |driftedHeatOperator g f φ x| ≤ (C : ℝ) := by
  let L : SmoothFunction A := ⟨_,smooth_driftedHeatOperator g f φ⟩
  obtain ⟨C,hC⟩ := ((hasCompactSupport_driftedHeatOperator g f φ hK).isCompact_range
    L.continuous).exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  exact ⟨⟨max C 0,le_max_right _ _⟩,fun x => (hC _ ⟨x,rfl⟩).trans (le_max_left _ _)⟩

end BryantOrbifold
