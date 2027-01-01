/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalNashFromActualMaximalCharacteristics

/-! # Native velocity and clock of the same time-product characteristic -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The smoothness, unit physical clock, and native negative-gradient velocity
come from the same given time-product metric and actual distinguished
potential. No continuation, entropy comparison, or global map is used. -/
theorem covered_time_product_characteristic_native_data
    {I : Set ℝ} (R : MetricFlowPair.{u} I) (ord : R.times.OrdConnected)
    (past : R.times ⊆ Iio (0 : ℝ)) (A : Set R.flow.RegularChart) (n : ℕ)
    (c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n)) (W : ℝ) :
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    ∀ (G : SmoothRiemannianMetric J X), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G F
      ContMDiff J J.tangent ∞ (fun z => (⟨z,Z z⟩ : TangentBundle J X)) ∧
      (∀ z, mvfderiv J CoveredSpacetime.clock z (Z z) = 1) ∧
      ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2) := by
  intro X J F G prod Z
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      c.transitionsTimeIndependent η
  have sf := covered_distinguished_potential_joint_smooth R ord A n c past W
  refine ⟨CoveredSpacetime.contMDiff_characteristic compat G sf,
    CoveredSpacetime.characteristic_clock_derivative compat G prod F,?_⟩
  intro φ hφ hn p
  exact SpacetimeChart.clockGradientSuspension_eq_spatial_pushforward compat G prod
    φ.toRegularPartChart (mem_image_of_mem _ hφ) hn sf p

end RicciFlow.VolumeDichotomy
