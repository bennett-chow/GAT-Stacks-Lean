/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.AnchoredSweep
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldNormalization
import DifferentialGeometry.Topology.Manifold.LocalExtrema

/-!
# Scalar curvature in a cap bounded by a potential level

At an extremum on a boundaryless chart the gradient vanishes. Consequently
Hamilton's identity gives a marker for each potential-level cap even before
rescaling the soliton. This works on singular orbifold points by lifting the
extremum to the centered uniformizing chart.
-/

open Set Filter Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
noncomputable section

namespace BryantBlueprint.SphericalEnd

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

theorem normGradSqFun_eq_zero_of_localExtr (g : SmoothRiemannianMetric I₄ M)
    {f : M → ℝ} {x : M} (hx : IsLocalExtr f x) : normGradSqFun g f x = 0 := by
  apply normGradSqFun_eq_zero_iff.mpr
  have hv : mvfderiv I₄ f x = 0 := hx.elim
    (fun h => h.mvfderiv_eq_zero BoundarylessManifold.isInteriorPoint)
    (fun h => h.mvfderiv_eq_zero BoundarylessManifold.isInteriorPoint)
  ext v
  apply (NormedSpace.fromTangentSpace (f x)).injective
  simp only [zero_apply, map_zero]
  rw [← mvfderiv_real_eq_mfderiv, hv]
  rfl

/-- The marker identity for a smooth potential in the original metric scale. -/
theorem scalar_eq_hamiltonConstant_of_localExtr (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) {C : ℝ} (hE : ∀ x, hamiltonEnergy g f x = C)
    {x : M} (hm : IsLocalExtr (f : M → ℝ) x) : metricScalarAt g x = C := by
  simpa only [hamiltonEnergy, normGradSqFun_eq_zero_of_localExtr g hm, add_zero] using hE x

/-- In the smooth model, scalar curvature attains the Hamilton constant in each
relatively compact cap bounded by a level of the potential. -/
theorem exists_scalar_eq_energy_in_level_cap (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) {C a : ℝ} (hE : ∀ x, hamiltonEnergy g f x = C)
    {U : Set M} (ho : IsOpen U) (hn : U.Nonempty) (hc : IsCompact (closure U))
    (hb : ∀ x ∈ frontier U, f x = a) : ∃ x ∈ U, metricScalarAt g x = C := by
  obtain ⟨x, hx, hm⟩ := exists_localExtr_of_eqOn_frontier ho hn hc f.contMDiff.continuous hb
  exact ⟨x, hx, scalar_eq_hamiltonConstant_of_localExtr g f hE hm⟩

end BryantBlueprint.SphericalEnd

namespace BryantOrbifold
open BryantBlueprint.SphericalEnd

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- The squared gradient norm of an orbifold potential vanishes at any local
extremum, including those at a singular point. -/
theorem RiemannianMetric.energy_eq_zero_of_localExtr (g : RiemannianMetric A)
    (f : SmoothFunction A) {x : X} (hx : IsLocalExtr (f : X → ℝ) x) : g.energy f x = 0 := by
  have hc : IsLocalExtr (f : X → ℝ) ((A.chart x).project (A.chart x).origin) := by
    simpa only [A.center] using hx
  exact normGradSqFun_eq_zero_of_localExtr (g.lift x)
    (hc.comp_continuous (A.chart x).continuous_project.continuousAt)

/-- The marker identity holds at both regular and singular orbifold points. -/
theorem scalar_eq_hamiltonConstant_of_localExtr (g : RiemannianMetric A) (f : SmoothFunction A)
    {C : ℝ} (hE : ∀ x, g.scalar x + g.energy f x = C)
    {x : X} (hm : IsLocalExtr (f : X → ℝ) x) : g.scalar x = C := by
  simpa only [g.energy_eq_zero_of_localExtr f hm, add_zero] using hE x

/-- Each relatively compact level cap contains a point where the scalar curvature
equals the Hamilton constant of the original effective orbifold metric. -/
theorem exists_scalar_eq_energy_in_level_cap (g : RiemannianMetric A) (f : SmoothFunction A)
    {C a : ℝ} (hE : ∀ x, g.scalar x + g.energy f x = C)
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) (hc : IsCompact (closure U))
    (hb : ∀ x ∈ frontier U, f x = a) : ∃ x ∈ U, g.scalar x = C := by
  obtain ⟨x, hx, hm⟩ := exists_localExtr_of_eqOn_frontier ho hn hc f.continuous hb
  exact ⟨x, hx, scalar_eq_hamiltonConstant_of_localExtr g f hE hm⟩

end BryantOrbifold
