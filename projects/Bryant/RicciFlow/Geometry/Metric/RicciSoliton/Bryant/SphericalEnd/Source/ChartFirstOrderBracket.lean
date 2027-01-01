/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartJointDensity
import RicciFlow.Analysis.Entropy.SlicePerelmanWeighted
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket

/-! # First-order chart formula for the distinguished Perelman differential bracket

The conjugate heat equation eliminates the spatial Laplacian of the
density. The resulting expression uses only the first jets of the heat
density and its normalized potential, together with scalar curvature.
-/
noncomputable section
open Set Filter Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace Bamler.MetricFlow
open SmoothConvergence
universe u

/-- The canonical chart potential's full differential bracket equals a
first-order expression at every interior chart time of positive density. -/
theorem RegularChart.differentialBracket_eq_firstOrder {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ interior φ.times) {τ : ℝ} (hτ : 0 < τ)
    (hpos : ∀ y, 0 < pullFun φ id (nonterminalDensity hI μ) (t, y)) (x : φ.Carrier) :
    let v := pullFun φ id (nonterminalDensity hI μ)
    let f := perelmanPotential φ.dim τ (fun y => v (t, y))
    perelmanDifferentialBracket (φ.metric t) τ f x =
      τ * (normGradSqFun (φ.metric t) f x - metricScalarAt (φ.metric t) x +
        2 * deriv (fun s => v (s,x)) t / v (t,x)) + f x - (φ.dim : ℝ) := by
  let v := pullFun φ id (nonterminalDensity hI μ)
  let u := fun y => v (t, y)
  let f := perelmanPotential φ.dim τ u
  let g := φ.metric t
  obtain ⟨a,b,hta,hcd⟩ := φ.exists_isConjugateHeatOn_pullFun_nonterminalDensity hI μ ht
  have hu := hcd.sliceSmooth t (Ioo_subset_Icc_self hta)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) = φ.dim := finrank_euclideanSpace_fin
  have hw := slicePerelmanV_eq_energy_sub_laplacian g hu hpos hτ x
  unfold slicePerelmanV at hw
  rw [hn] at hw
  have hbr : perelmanDifferentialBracket g τ f x * u x =
      τ * (normGradSqFun g f x + metricScalarAt g x) * u x + (f x - (φ.dim : ℝ)) * u x -
        2 * τ * sliceLaplacian φ.metric t u x := by
    unfold perelmanDifferentialBracket
    rw [hn]
    exact hw
  have hd : deriv (fun s => v (s,x)) t =
      -sliceLaplacian φ.metric t u x + metricScalarAt g x * u x :=
    (φ.hasDerivAt_pullFun_nonterminalDensity hI μ ht x).deriv
  have hux : u x ≠ 0 := (hpos x).ne'
  change perelmanDifferentialBracket g τ f x = τ * (_ - _ + 2 * _ / u x) + f x - _
  calc
    _ = (_ + _ - 2 * τ * sliceLaplacian φ.metric t u x) / u x := (eq_div_iff hux).2 hbr
    _ = _ := by
      rw [hd]
      field_simp [hux]
      ring

end Bamler.MetricFlow
