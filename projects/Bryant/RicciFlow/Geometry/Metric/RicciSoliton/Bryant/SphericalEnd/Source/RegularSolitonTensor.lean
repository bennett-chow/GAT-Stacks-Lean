/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ConstantPerelmanBracket
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularSolitonScalar
import RicciFlow.Geometry.RicciFlowSolution

/-! # The shrinking Ricci soliton tensor equation on the actual regular charts

The scalar equality from the entropically selected original flows holds
throughout the chart. Applied on a smaller reversed heat interval,
Perelman's local evolution identity gives Bamler III, equation (15.70),
with the canonical normalized logarithmic distinguished density.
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
namespace Bamler.MetricFlow

/-- A single constant differential bracket on the strict past of a regular
chart implies the full gradient-shrinker equation for its true log density. -/
theorem RegularChart.gradientRicciSoliton_of_distinguishedBracket {I : Set ℝ}
    (P : MetricFlowPair.{u} I) (hI : P.times.OrdConnected) (φ : P.flow.RegularChart) {W : ℝ}
    (hW : ∀ s ∈ interior φ.times, s < 0 → ∀ y, φ.distinguishedBracket P hI s (0 - s) y = W)
    {t : ℝ} (ht : t ∈ interior φ.times) (ht₀ : t < 0) :
    let f := perelmanPotential φ.dim (-t)
      (fun y => pullFun φ id (nonterminalDensity hI P.conjugate) (t,y))
    ∃ hf : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ f,
      gradientRicciSoliton (φ.metric t) ⟨f,hf⟩ (1 / (-t)) := by
  let v := pullFun φ id (nonterminalDensity hI P.conjugate)
  obtain ⟨a,b,_,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (Filter.inter_mem (isOpen_interior.mem_nhds ht) (isOpen_Iio.mem_nhds ht₀))
  have htime := Icc_mem_nhds_iff.mp hn
  have hab := htime.1.trans htime.2
  let D := RealTimeInterval.closed a b hab.le
  let Dr := RealTimeInterval.closed (-b) (-a) (neg_le_neg hab.le)
  let S := toSolutionOn φ.metric D
  let u := fun r y => v (0 - r,y)
  have hS : IsSolutionOn S := φ.isRicciFlowOn.isSolutionOn_closed hab
    (fun y hy => interior_subset (hsub hy).1)
  have hrev (r : ℝ) (hr : r ∈ Dr.carrier) : 0 - r ∈ interior φ.times ∩ Iio 0 := by
    change -b ≤ r ∧ r ≤ -a at hr
    apply hsub
    exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
  let σ := fun z : ℝ × φ.Carrier => (0 - z.1,z.2)
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡 φ.dim)) (𝓘(ℝ).prod (𝓡 φ.dim)) ∞ σ :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hsm (r : ℝ) (hr : r ∈ Dr.carrier) (y : φ.Carrier) :
      ContMDiffAt (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
        (fun z : ℝ × φ.Carrier => u z.1 z.2) (r,y) :=
    (φ.contMDiffAt_pullFun_nonterminalDensity hI P.conjugate (z := σ (r,y)) (hrev r hr).1).comp
      (r,y) hσ.contMDiffAt
  have hu : IsHeatPotOn Dr (reverseFamily (flowG S) 0) (fun r x => -S.scalar (0 - r) x) u := by
    refine ⟨fun z hz => (hsm z.1 (Dr.regular_subset hz.1) z.2).contMDiffWithinAt,
      fun z hz => (hsm z.1 hz.1 z.2).continuousAt.continuousWithinAt,?_,?_⟩
    · intro r hr y
      exact (hsm r hr y).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    · intro r hr y
      have hneg := (hasDerivAt_id r).const_sub 0
      have hd := (φ.hasDerivAt_pullFun_nonterminalDensity hI P.conjugate
        (hrev r (Dr.regular_subset hr)).1 y).comp r hneg
      apply hd.congr_deriv
      change (-sliceLaplacian φ.metric (0 - r) (u r) y +
        metricScalarAt (φ.metric (0 - r)) y * u r y) * (-1) =
        sliceLaplacian φ.metric (0 - r) (u r) y + (-metricScalarAt (φ.metric (0 - r)) y) * u r y
      ring
  have hp (r : ℝ) (hr : r ∈ Dr.regular ∩ Ioi (0 : ℝ)) (y : φ.Carrier) : 0 < u r y :=
    φ.pullFun_nonterminalDensity_pos P hI (hrev r (Dr.regular_subset hr.1)).1
  have hbr (r : ℝ) (hr : r ∈ Dr.regular ∩ Ioi (0 : ℝ)) (y : φ.Carrier) :
      perelmanDifferentialBracket (S.base.metric (0 - r)) r
        (perelmanPotential (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) r (u r)) y = W := by
    have h₁ := hW (0 - r) (hrev r (Dr.regular_subset hr.1)).1 (hrev r (Dr.regular_subset hr.1)).2 y
    simpa only [RegularChart.distinguishedBracket,zero_sub,neg_neg,finrank_euclideanSpace_fin,v,u,S,
      RicciFlow.Geometry.toSolutionOn] using h₁
  have hτ : -t ∈ Dr.regular := ⟨neg_lt_neg htime.2,neg_lt_neg htime.1⟩
  have hD : 0 - (-t) ∈ D.regular := by
    rw [sub_neg_eq_add, zero_add]
    exact htime
  have hsol := BryantBlueprint.SphericalEnd.gradientRicciSoliton_of_constant_differentialBracket
    S hS 0 u hu hp hbr hτ (neg_pos.mpr ht₀) hD
  have hv (y : φ.Carrier) : 0 < v (t,y) := φ.pullFun_nonterminalDensity_pos P hI ht
  obtain ⟨a',b',ht',hloc⟩ := φ.exists_isConjugateHeatOn_pullFun_nonterminalDensity hI P.conjugate ht
  refine ⟨contMDiff_perelmanPotential (hloc.sliceSmooth t (Ioo_subset_Icc_self ht')) hv
    (neg_pos.mpr ht₀) _,?_⟩
  simpa only [S,RicciFlow.Geometry.toSolutionOn,u,v,sub_neg_eq_add,zero_add,
    finrank_euclideanSpace_fin] using hsol

end Bamler.MetricFlow

namespace BryantBlueprint
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}

/-- The tensor equation on each strictly past chart of the measured entropy-flat
tangent, for the actual distinguished normalized logarithmic heat density. -/
theorem EntropyFlatTangent.gradientRicciSoliton_on_regular_chart
    (E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ))
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0) :
    let f := perelmanPotential K.lim.dim (-t) (fun y => pullFun K.lim id
      (nonterminalDensity (hS.ordConnected_times none) (ofConjugateHeatFlowSupport μ).conjugate)
      (t,y))
    ∃ hf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f,
      gradientRicciSoliton (K.lim.metric t) ⟨f,hf⟩ (1 / (-t)) :=
  K.lim.gradientRicciSoliton_of_distinguishedBracket (ofConjugateHeatFlowSupport μ)
    (hS.ordConnected_times none) (fun _ hs hneg y =>
      E.distinguishedBracket_eq_entropy B hρ hS K hs hneg y) ht ht₀

end BryantBlueprint
