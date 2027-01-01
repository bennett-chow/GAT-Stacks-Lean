/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalTwoPointHeatDilation

/-! # Ordinary two-point heat dilation on the same original maximal characteristics -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The ordinary heat kernel has its actual inverse-square dilation on two
surviving original maximal characteristics. The common scale domain is
constructed from both genuine maximal lifetimes; chart changes are glued
by local constancy. The native atlas is required to consist of actual
original smooth points, as supplied by the exact-image atlas producer. -/
abbrev OriginalTwoPointHeatDilationAtModelDimension
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart)
    (W : ℝ) (modelDim : ℕ) : Prop :=
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := modelDim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) :=
      IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    (∀ z : X, (CoveredRegularSpacetime.nativePoint z).val ∈ P.originalOpenSmoothLocus full conc) →
    ∀ (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)))
      (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2))
      (x p : X) (_ : CoveredSpacetime.clock x < CoveredSpacetime.clock p)
      (r : ℝ) (_ : 0 < r)
      (_ : r*CoveredSpacetime.clock x-CoveredSpacetime.clock x ∈ maximalIntegralCurveInterval Z x)
      (_ : r*CoveredSpacetime.clock p-CoveredSpacetime.clock p ∈ maximalIntegralCurveInterval Z p),
      let y := maximalIntegralCurve Z x (r*CoveredSpacetime.clock x-CoveredSpacetime.clock x)
      let q := maximalIntegralCurve Z p (r*CoveredSpacetime.clock p-CoveredSpacetime.clock p)
      R.flow.regularPartHeatKernel (CoveredRegularSpacetime.nativePoint p).val
        (CoveredRegularSpacetime.nativePoint x).val =
      r^2 * R.flow.regularPartHeatKernel (CoveredRegularSpacetime.nativePoint q).val
        (CoveredRegularSpacetime.nativePoint y).val

theorem original_maximal_characteristic_two_point_heat_dilation_four
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart) (W : ℝ) :
    P.OriginalTwoPointHeatDilationAtModelDimension full conc A W 4 := by
  have original : P.OriginalTwoPointHeatDilationAtModelDimension full conc A W
      (Module.finrank ℝ E) :=
    P.original_maximal_characteristic_two_point_heat_dilation vanish good dim full conc A W
  exact (congrArg (P.OriginalTwoPointHeatDilationAtModelDimension full conc A W) dim).mp original

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
