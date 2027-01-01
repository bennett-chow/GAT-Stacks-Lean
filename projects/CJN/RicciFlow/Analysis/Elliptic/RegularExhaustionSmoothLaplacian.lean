/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionLocalRegularity

/-!
# The actual generator on smooth representatives

If a generator-domain element and its generator value have global smooth
representatives, their pointwise geometric Laplacian relation follows from local
elliptic regularity and full support of Riemannian volume.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionGenerator_smooth_laplacian
    (u : (regularExhaustionGenerator I g).domain) (f v : C^∞⟮I, M; ℝ⟯)
    (hf : (u : L2) =ᵐ[riemannianVolumeMeasure I M g] (f : M → ℝ))
    (hv : (regularExhaustionGenerator I g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (v : M → ℝ)) :
    ΔG g f = v := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  funext x
  obtain ⟨U, w, hU, hxU, _, hws, hwu, hwΔ⟩ :=
    regularExhaustionGenerator_local_smooth I g u v hv isOpen_univ v.contMDiff.contMDiffOn
      (mem_univ x)
  have heq : EqOn w f U := Measure.eqOn_open_of_ae_eq
    (hwu.trans (ae_restrict_of_ae hf)) hU hws.continuousOn f.contMDiff.continuous.continuousOn
  have hevent : w =ᶠ[𝓝 x] f := Filter.eventually_of_mem (hU.mem_nhds hxU) heq
  change ΔG g ⟨(f : M → ℝ), f.contMDiff⟩ x = v x
  rw [← laplacian_levi_eq g f.contMDiff x]
  rw [← laplacian_congr_of_eventuallyEq (DifferentialGeometry.Geometry.Connection.LeviCivita g) g
    ((hws x hxU).contMDiffAt (hU.mem_nhds hxU)) f.contMDiff.contMDiffAt hevent]
  exact hwΔ x hxU
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
