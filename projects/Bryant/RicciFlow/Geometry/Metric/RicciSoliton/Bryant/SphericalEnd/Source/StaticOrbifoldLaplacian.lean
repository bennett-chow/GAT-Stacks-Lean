/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatContact
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # The ordinary Laplacian through isolated orbifold charts -/
open Bundle Filter Set Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Laplacian

noncomputable section
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- The ordinary chart Laplacian is natural under the actual metric-preserving
partial diffeomorphisms of overlapping orbifold charts. -/
theorem laplacian_change (φ : SmoothFunction A) (p q : X)
    (u : (A.chart p).Domain) (v : (A.chart q).Domain)
    (T : Change (A.chart p) (A.chart q) u v) :
    laplacian (LeviCivita (g.lift p)) (g.lift p) (φ.lift p) u =
      laplacian (LeviCivita (g.lift q)) (g.lift q) (φ.lift q) v := by
  have he : ((φ.lift q) ∘ T.lift) =ᶠ[𝓝 u] (φ.lift p) := by
    filter_upwards [T.lift.open_source.mem_nhds T.source] with z hz
    exact congrArg φ (T.over_base z hz)
  have h := laplacian_eq_of_partialDiffeomorph_inner (g.lift p) (g.lift q) T.lift T.source
    (by filter_upwards [T.lift.open_source.mem_nhds T.source] with z hz
        exact g.change_inner p q u v T z hz)
    ((φ.lift q).contMDiff.contMDiffAt.of_le (by simp))
  rw [T.at_base] at h
  exact (laplacian_congr_of_eventuallyEq _ _ (φ.lift p).contMDiff.contMDiffAt
    ((φ.lift q).contMDiff.contMDiffAt.comp u
      (T.lift.isLocalDiffeomorphAt model model ∞ T.source).contMDiffAt) he.symm).trans h

/-- The global ordinary Laplacian, with its induced smooth orbifold structure. -/
def laplacianFunction (φ : SmoothFunction A) : SmoothFunction A where
  value x := laplacian (LeviCivita (g.lift x)) (g.lift x) (φ.lift x) (A.chart x).origin
  smooth_lift p := by
    let L := laplacian (LeviCivita (g.lift p)) (g.lift p) (φ.lift p)
    have he : (fun x => laplacian (LeviCivita (g.lift x)) (g.lift x) (φ.lift x)
        (A.chart x).origin) ∘ (A.chart p).project = L := by
      funext z
      let q := (A.chart p).project z
      obtain ⟨T⟩ := A.compatible p q z (A.chart q).origin (A.center q).symm
      exact (g.laplacian_change φ p q z (A.chart q).origin T).symm
    rw [he]
    have hh : L = ΔG (g.lift p) (φ.lift p) :=
      funext (laplacian_levi_eq (g.lift p) (φ.lift p).contMDiff)
    rw [hh]
    exact Δ_g_contMDiff _ _

/-- Evaluation of the global operator on any point of any uniformizer. -/
theorem laplacianFunction_project (φ : SmoothFunction A) (p : X) (z : (A.chart p).Domain) :
    g.laplacianFunction φ ((A.chart p).project z) =
      laplacian (LeviCivita (g.lift p)) (g.lift p) (φ.lift p) z := by
  let q := (A.chart p).project z
  obtain ⟨T⟩ := A.compatible p q z (A.chart q).origin (A.center q).symm
  exact (g.laplacian_change φ p q z (A.chart q).origin T).symm

/-- Compactly supported orbifold tests have compactly supported Laplacian. -/
theorem hasCompactSupport_laplacianFunction [R1Space X] (φ : SmoothFunction A)
    (h : HasCompactSupport (φ : X → ℝ)) :
    HasCompactSupport (g.laplacianFunction φ : X → ℝ) := by
  apply HasCompactSupport.intro h
  intro p hp
  have he := notMem_tsupport_iff_eventuallyEq.mp hp
  have hpr : Tendsto (A.chart p).project (𝓝 (A.chart p).origin) (𝓝 p) := by
    have hh := (A.chart p).continuous_project.continuousAt (x := (A.chart p).origin)
    simpa only [A.center] using hh.tendsto
  exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g.lift p)) (g.lift p)
    (χ := φ.lift p) (he.comp_tendsto hpr)).1

end BryantOrbifold.RiemannianMetric
