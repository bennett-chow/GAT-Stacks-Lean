/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalRadiusData
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusGeometricAtlas

/-! # Parabolic control of the radius from original closed approximations

The original-data curvature-radius theorem is applied to the compact Ricci
flow metrics, their physical heat kernels, the actual second poles and the
same measured correspondence. Positivity detects smooth convergence. No
density or relative compactness of that smooth locus is assumed here.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- The selected physical limit of curvature radii is spatially 1-Lipschitz,
and its square varies at speed at most 34 along strict-past regular worldlines.
Both estimates apply to the very radius read off along every convergent sequence
of original closed-flow points. -/
theorem exists_original_parabolic_radius
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hf : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      let P := ofConjugateHeatFlowSupport μ
      let Cρ := reindexOriginalSources P B.flow B.measures ρ B.originalCorrespondenceOnSupports
      ∃ r : P.flow.SpaceTime → ℝ≥0∞, ContinuousOn r {z | (z.time : ℝ) < 0} ∧
        (∀ z : P.flow.SpaceTime, (z.time : ℝ) < 0 →
          ∀ (t : ∀ k, physicalWindow (ρ k)) (x : ℕ → S.Space),
            Cρ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (B.originalSolution (ρ k)) (x k) (t k))
              atTop (𝓝 (r z))) ∧
        (∀ (t : P.times), (t : ℝ) < 0 → ∀ x y : P.flow.Slice t,
          r ⟨t,x⟩ ≤ r ⟨t,y⟩ + edist x y) ∧
        ∃ (hi : P.times.OrdConnected) (hn : P.times.Nontrivial)
          (hcomp : ∀ φ ψ : P.flow.RegularChart,
            φ.toRegularPartChart.Compatible ψ.toRegularPartChart),
          ∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio 0 →
            ∀ γ : ℝ → P.flow.regularPart,
              (P.flow.regularPartSpacetime hi hn hcomp).IsWorldlineOn γ W →
              ∀ s t : W, r (γ s).val ^ (2 : ℕ) ≤
                r (γ t).val ^ (2 : ℕ) + 34 * edist s t := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let Pinf := ofConjugateHeatFlowSupport μ
  have hT : IsGreatest Pinf.times 0 := ⟨mem_Iic.mpr le_rfl, fun _ h => h⟩
  obtain ⟨p⟩ := Pinf.nonempty_slice ⟨0,hT.1⟩
  have hl (t : ℝ) (ht : t ∈ Pinf.times) : ∃ s ∈ Pinf.times, s < t := by
    have h : t ≤ 0 := ht
    exact ⟨t-1, show t-1 ≤ 0 by linarith, by linarith⟩
  have h := exists_canonical_original_radius_geometric_atlas (M := fun _ => S.Space)
    F μ hf ordConnected_Iic hl hc B.originalSolution (fun _ => ordConnected_Ioc)
    interior_subset_regular exists_earlier_source_time B.ricci B.rescaled hT greatest
    (τ₀ := 1) zero_lt_one R.terminal eventually_unit_time eventually_subset_physicalWindow p
    (fun k => (S.coords (R.physicalPoleTime (B.index k))).symm (R.physicalPole (B.index k)))
    B.eventually_unit_entropy B.originalCorrespondenceOnSupports
    B.originalCorrespondenceOnSupports_tendsto
  obtain ⟨ρ,hρ,C,_,_,_,hi,hn,hcomp,r,hcont,_,_,_,hfull,hspace,htime,_⟩ := h
  refine ⟨ρ,hρ,r,hcont,hfull,fun t ht x y => ((hspace t ht).1 x y).1,
    hi none,hn none,hcomp none,?_⟩
  intro W hW hneg γ hγ s t
  let C : ℝ≥0 := ⟨2 * ((4 : ℝ) ^ 2 + 1), by positivity⟩
  have he : C = 34 := by
    apply Subtype.ext
    change 2 * ((4 : ℝ) ^ 2 + 1) = 34
    norm_num
  have hb := (htime hW hneg γ hγ).1 s t
  change r (γ s).val ^ 2 ≤ r (γ t).val ^ 2 + (C : ℝ≥0∞) * edist s t at hb
  simpa only [he, ENNReal.coe_ofNat] using hb

end BryantBlueprint.PhysicalSourceSlabs
