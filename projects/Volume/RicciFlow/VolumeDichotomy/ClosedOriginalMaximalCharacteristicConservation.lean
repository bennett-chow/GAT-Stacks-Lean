/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredCharacteristicPotentialDerivative
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPhysicalClock
import RicciFlow.VolumeDichotomy.ClosedCoveredPotentialDensityScaling
/-! # Conservation and the exact density on the actual maximal physical trajectory -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On the entire maximal surviving interval, the calibrated potential is conserved and
the distinguished density has exactly the inverse spatial volume scale. The velocity
assumption is the literal chart identity for the canonical physical characteristic. -/
theorem original_maximal_characteristic_conserves_potential_and_scales_density
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full conc).ordConnected_times none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c := (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    let k (x : X) := nonterminalDensity ord R.conjugate (CoveredRegularSpacetime.nativePoint x).val
    ∀ (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)))
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2))
      (x : X) (r : ℝ) (_ : r ∈ maximalIntegralCurveInterval Z x),
      let y := maximalIntegralCurve Z x r
      F y = F x ∧ k x =
        (Real.sqrt ((0-CoveredSpacetime.clock y)/(0-CoveredSpacetime.clock x))) ^ n * k y := by
  intro R ord n A X J c F k Z smooth chart x r alive y
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have sF := covered_distinguished_potential_joint_smooth R ord A n c inter_subset_left W
  have one := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have zero := zero_mem_maximalIntegralCurveInterval (one x)
  have flat (z : X) : mvfderiv J F z (Z z) = 0 := by
    obtain ⟨_,⟨i,rfl⟩,hn,p,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
    have velocity := chart (K i).lim (mem_range_self i) hn p
    exact (congrArg (mvfderiv J F _) velocity).trans
      (P.original_covered_characteristic_potential_differential_zero
        full conc vanish good σ hσ K W i hn p)
  have der (u : ℝ) (hu : u ∈ maximalIntegralCurveInterval Z x) :
      HasDerivAt (fun v => F (maximalIntegralCurve Z x v)) 0 u := by
    simpa only [flat] using maximal_characteristic_cutoff_hasDerivAt Z smooth F sF x hu
  have conserved : F y = F x := by
    have fixed := isOpen_maximalIntegralCurveInterval.is_const_of_deriv_eq_zero
      isPreconnected_maximalIntegralCurveInterval
      (fun u hu => (der u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (der u hu).deriv) alive zero
    simpa only [y,maximalIntegralCurve_zero zero] using fixed
  have age (z : X) : 0 < 0-CoveredSpacetime.clock z :=
    sub_pos.mpr ((interior_subset z.property.1).1)
  have ratio := div_pos (age y) (age x)
  exact ⟨conserved,actual_covered_density_scaling_of_equal_potential R ord c inter_subset_left
    A n W x y (Real.sqrt_pos.2 ratio) (Real.sq_sqrt ratio.le) conserved.symm⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
