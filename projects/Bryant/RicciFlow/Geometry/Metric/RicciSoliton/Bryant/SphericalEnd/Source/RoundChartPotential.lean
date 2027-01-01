/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularSolitonTensor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRepresentativeCurvature

/-! # Hamilton's identity on a measured round shrinking tangent

The additive constant is the Nash entropy actually achieved by the selected
original closed flows. The round scalar gives an eikonal equation for the
normalized potential and its lower bound on every regular chart.
-/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Entropy RicciFlow.Geometry
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}

/-- Hamilton's identity with its particular additive constant determined by
the source Nash entropy, for the true normalized distinguished potential. -/
theorem EntropyFlatTangent.hamilton_on_regular_chart
    (E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ))
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0) (x : K.lim.Carrier) :
    let f := perelmanPotential K.lim.dim (-t) (fun y => pullFun K.lim id
      (nonterminalDensity (hS.ordConnected_times none) (ofConjugateHeatFlowSupport μ).conjugate)
      (t,y))
    f x - (-t) * (metricScalarAt (K.lim.metric t) x + normGradSqFun (K.lim.metric t) f x) =
      E.entropy := by
  let f := perelmanPotential K.lim.dim (-t) (fun y => pullFun K.lim id
    (nonterminalDensity (hS.ordConnected_times none) (ofConjugateHeatFlowSupport μ).conjugate)
      (t,y))
  obtain ⟨hf,hsol⟩ := E.gradientRicciSoliton_on_regular_chart B hρ hS K ht ht₀
  have hb := E.distinguishedBracket_eq_entropy B hρ hS K ht ht₀ x
  simp only [RegularChart.distinguishedBracket,zero_sub] at hb
  change perelmanDifferentialBracket (K.lim.metric t) (-t) f x = E.entropy at hb
  unfold perelmanDifferentialBracket at hb
  rw [laplacian_levi_eq _ hf] at hb
  exact (gradientRicciSoliton_perelman_bracket (neg_pos.mpr ht₀).ne' hsol x).symm.trans hb

/-- On a measured round tangent, the true potential has the sharp spherical
contribution 3/2. Its excess is exactly the squared norm of its gradient
multiplied by backward time. -/
theorem EntropyFlatTangent.potential_excess_on_round_regular_chart
    (E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ))
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ))
    (x : K.lim.Carrier) :
    let f := perelmanPotential K.lim.dim (-t) (fun y => pullFun K.lim id
      (nonterminalDensity (hS.ordConnected_times none) (ofConjugateHeatFlowSupport μ).conjugate)
      (t,y))
    f x - E.entropy - 3 / 2 = (-t) * normGradSqFun (K.lim.metric t) f x ∧
      E.entropy + 3 / 2 ≤ f x := by
  let f := perelmanPotential K.lim.dim (-t) (fun y => pullFun K.lim id
    (nonterminalDensity (hS.ordConnected_times none) (ofConjugateHeatFlowSupport μ).conjugate)
      (t,y))
  obtain ⟨a,b,ht',hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (Filter.inter_mem (isOpen_interior.mem_nhds ht) (isOpen_Iio.mem_nhds ht₀))
  have htime := Icc_mem_nhds_iff.mp hn
  have hab := htime.1.trans htime.2
  have hR := regularChart_scalar_on_round_representative_slab hq e K.lim hab
    (hsub (right_mem_Icc.mpr hab.le)).2 (fun y hy => interior_subset (hsub hy).1) x ht'
  change metricScalarAt (K.lim.metric t) x = 6 / (-4 * t) at hR
  have hRS : (-t) * metricScalarAt (K.lim.metric t) x = 3 / 2 := by
    rw [hR]
    field_simp [ht₀.ne]
    ring
  have hH := E.hamilton_on_regular_chart B hρ hS K ht ht₀ x
  change f x - (-t) * (_ + normGradSqFun (K.lim.metric t) f x) = E.entropy at hH
  have hEq : f x - E.entropy - 3 / 2 = (-t) * normGradSqFun (K.lim.metric t) f x := by
    linarith only [hH,hRS]
  have hnon := mul_nonneg (neg_nonneg.mpr ht₀.le) (normGradSqFun_nonneg (K.lim.metric t) f x)
  exact ⟨hEq, by linarith only [hEq,hnon]⟩

end BryantBlueprint
