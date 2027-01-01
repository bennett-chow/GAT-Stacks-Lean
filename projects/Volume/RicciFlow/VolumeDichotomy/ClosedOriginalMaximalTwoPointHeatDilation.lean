/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalNativeGerm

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
theorem original_maximal_characteristic_two_point_heat_dilation
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (A : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart) (W : ℝ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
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
        (CoveredRegularSpacetime.nativePoint y).val := by
  intro R ord n X J c F allSmooth Z smooth unit field x p prior r positive aliveX aliveP y q
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let s := CoveredSpacetime.clock x
  let t := CoveredSpacetime.clock p
  let src (u : ℝ) := (CoveredRegularSpacetime.nativePoint (maximalIntegralCurve Z x (u-s))).val
  let dst (u : ℝ) := (CoveredRegularSpacetime.nativePoint (maximalIntegralCurve Z p (u-t))).val
  let scales : Set ℝ := {a | 0 < a ∧ a*s-s ∈ maximalIntegralCurveInterval Z x ∧
    a*t-t ∈ maximalIntegralCurveInterval Z p}
  have negativeS : s < 0 := (interior_subset x.property.1).1
  have negativeT : t < 0 := (interior_subset p.property.1).1
  have connected : scales.OrdConnected := by
    refine ⟨fun a ha b hb u hu => ?_⟩
    refine ⟨ha.1.trans_le hu.1,?_,?_⟩
    · exact ordConnected_maximalIntegralCurveInterval.out hb.2.1 ha.2.1
        ⟨sub_le_sub_right (mul_le_mul_of_nonpos_right hu.2 negativeS.le) s,
          sub_le_sub_right (mul_le_mul_of_nonpos_right hu.1 negativeS.le) s⟩
    · exact ordConnected_maximalIntegralCurveInterval.out hb.2.2 ha.2.2
        ⟨sub_le_sub_right (mul_le_mul_of_nonpos_right hu.2 negativeT.le) t,
          sub_le_sub_right (mul_le_mul_of_nonpos_right hu.1 negativeT.le) t⟩
  have zeroX := zero_mem_maximalIntegralCurveInterval (smooth.of_le (by simp) x)
  have zeroP := zero_mem_maximalIntegralCurveInterval (smooth.of_le (by simp) p)
  have one : (1 : ℝ) ∈ scales := by simpa only [scales,Set.mem_ofPred_eq,one_mul,sub_self] using
    (show 0 < (1 : ℝ) ∧ (0 : ℝ) ∈ maximalIntegralCurveInterval Z x ∧
      (0 : ℝ) ∈ maximalIntegralCurveInterval Z p from ⟨zero_lt_one,zeroX,zeroP⟩)
  have last : r ∈ scales := ⟨positive,aliveX,aliveP⟩
  have law := P.original_physical_two_point_heat_dilation_on_connected_scales
    vanish good dim full conc W src dst prior connected.isPreconnected
    (fun a ha => ha.1)
    (fun a _ => allSmooth (maximalIntegralCurve Z x (a*s-s)))
    (fun a _ => allSmooth (maximalIntegralCurve Z p (a*t-t)))
    (fun a ha => covered_maximal_characteristic_native_germ_at_surviving_time
      R ord inter_subset_left c A n W Z smooth unit field x (a*s) ha.2.1)
    (fun a ha => covered_maximal_characteristic_native_germ_at_surviving_time
      R ord inter_subset_left c A n W Z smooth unit field p (a*t) ha.2.2) one last
  simpa only [src,dst,one_mul,sub_self,maximalIntegralCurve_zero zeroX,
    maximalIntegralCurve_zero zeroP,one_pow,mul_one,one_mul,y,q,s,t] using law

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
