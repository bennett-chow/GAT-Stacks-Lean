/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCoveredNativeGerm
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalPhysicalKernelDilation

/-! # Restarting actual original maximal paths in arbitrary native charts -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Every surviving time of the actual covered maximal path has the
original native velocity germ. The autonomous flow law keeps the literal
initial characteristic when the representing chart changes. -/
theorem covered_maximal_characteristic_native_germ_at_surviving_time {I : Set ℝ}
    (R : MetricFlowPair.{u} I) (ord : R.times.OrdConnected)
    (past : R.times ⊆ Iio (0 : ℝ)) {H : ℝ≥0} (conc : R.flow.IsHConcentrated H)
    (A : Set R.flow.RegularChart) (n : ℕ) (W : ℝ) :
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let F := coveredDistinguishedPotential R ord A n W
    ∀ (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)))
      (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2))
      (x : X) (q : ℝ) (_ : q-CoveredSpacetime.clock x ∈ maximalIntegralCurveInterval Z x),
      HasOriginalNativeCharacteristicAt R ord n W
        (fun t => (CoveredRegularSpacetime.nativePoint
          (maximalIntegralCurve Z x (t-CoveredSpacetime.clock x))).val) q := by
  intro X J F Z smooth unit field x q alive
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  let clock := CoveredSpacetime.clock (A := RegularChart.toRegularPartChart '' A) (n := n)
  let z := maximalIntegralCurve Z x (q-clock x)
  have cz : clock z = q := by
    rw [maximal_characteristic_physical_clock Z smooth clock
      (CoveredRegularSpacetime.contMDiff_clock conc) unit x alive]
    ring
  obtain ⟨φ,hφ,V,γ,ht,vel,rep⟩ :=
    covered_maximal_characteristic_exists_native_germ R ord past conc A n W Z smooth field z
  have time : CoveredSpacetime.clock z = q := cz
  rw [time] at ht vel rep
  refine ⟨φ,V,γ,ht,vel,?_⟩
  have near : ∀ᶠ t in 𝓝 q, t-clock x ∈ maximalIntegralCurveInterval Z x :=
    ((continuous_id.sub continuous_const).tendsto q)
      (isOpen_maximalIntegralCurveInterval.mem_nhds alive)
  filter_upwards [rep,near] with t represented survives
  obtain ⟨had,eq⟩ := represented
  refine ⟨had,?_⟩
  have add := TauCeti.maximalIntegralCurve_add (smooth.of_le (by simp)) alive
    (s := t-q) (by convert survives using 1; ring)
  have elapsed : q-clock x+(t-q) = t-clock x := by ring
  rw [elapsed] at add
  change maximalIntegralCurve Z x (t-clock x) = maximalIntegralCurve Z z (t-q) at add
  exact (congrArg (fun y : X => (CoveredRegularSpacetime.nativePoint y).val) add).trans eq

end RicciFlow.VolumeDichotomy
