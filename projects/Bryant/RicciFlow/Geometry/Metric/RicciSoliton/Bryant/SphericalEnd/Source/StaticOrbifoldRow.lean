/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldSpaceLip
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticStationaryRowTime
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldInitialTest
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticWeakSigned
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Intrinsic

/-! # Separate classical heat rows become jointly smooth on every Ricci-flat uniformizer -/
open Set Filter Bundle Manifold MeasureTheory Bamler MetricFlow
open scoped ContDiff Manifold NNReal ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {F : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X F}
  (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
    (fun _ => driftedHeatOperator g f))

include he in
/-- The physical metric-flow heat contraction persists through all singular points. -/
theorem lipschitzWith_orbifold_row (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) {C : ℝ≥0}
    (hC : LipschitzWith C (φ : X → ℝ)) (s t : Iio (0 : ℝ)) (hst : s ≤ t) :
    LipschitzWith C (kernelEvolutionIn e s φ t) := by
  let ψ := φ ∘ (e s).symm
  have hd' (b : Iio (0 : ℝ)) (x y : X) : edist (e b x) (e b y) = edist x y :=
    (he.distance b x y).trans (hd x y).symm
  have hs : LipschitzWith C ψ := fun x y => by
    change edist (φ ((e s).symm x)) (φ ((e s).symm y)) ≤ _
    simpa only [Homeomorph.apply_symm_apply] using (hC ((e s).symm x) ((e s).symm y)).trans_eq
      (congrArg ((C : ℝ≥0∞)*·) (hd' s ((e s).symm x) ((e s).symm y)).symm)
  have hi (z : F.Slice t) : Integrable ψ (F.kernel s t hst z) :=
    (φ.continuous.comp (e s).symm.continuous).integrable_of_hasCompactSupport
      (hK.comp_homeomorph (e s).symm)
  intro x y
  have h := F.lipschitzWith_heat s t hst ψ hs hi (e t x) (e t y)
  have ht : (t : ℝ) ∈ Iio 0 ∧ (s : ℝ) ≤ t := ⟨t.property,hst⟩
  unfold kernelEvolutionIn
  rw [dite_eq_left ht,dite_eq_left ht]
  simpa only [ψ,Function.comp_apply,hd'] using h

include he in
/-- Any one row on the open elapsed-time interval solves the ordinary heat equation
on each entire lift when the physical drift vanishes, even away from the centered lift. -/
theorem heat_on_uniformizer_of_zero_drift
    (hzero : ∀ p, gradFun (g.lift p) (f.lift p) (A.chart p).origin = 0)
    (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) (hn : ∀ x, 0 ≤ φ x)
    (s : Iio (0 : ℝ)) {r : ℝ} (hr : r ∈ Ioo (s : ℝ) 0) (p : X) :
    let P := fun t z => kernelEvolutionIn e s φ t ((A.chart p).project z)
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (P r) ∧ ∀ z, HasDerivAt (fun t => P t z)
      (laplacian (LeviCivita (g.lift p)) (g.lift p) (P r) z) r := by
  let b : Iio (0 : ℝ) := ⟨r/2,mem_Iio.mpr (div_neg_of_neg_of_pos hr.2 two_pos)⟩
  have hrb : r < (b:ℝ) := by dsimp only [b]; linarith [hr.2]
  have h := he.solves s b (hr.1.trans hrb) (fun t ht => ht.2.trans_lt b.property) _
    φ.smooth_lift hK hn
  obtain ⟨hu,hdu⟩ := h.2.2 r ⟨hr.1,hrb.le⟩
  let U : SmoothFunction A := ⟨_,hu⟩
  refine ⟨hu p,fun z => ?_⟩
  let x := (A.chart p).project z
  have ht := (hdu x).hasDerivAt (Icc_mem_nhds hr.1 hrb)
  have hL : driftedHeatOperator g f U x = g.laplacianFunction U x := by
    dsimp only [driftedHeatOperator]
    simp only [hzero,map_zero,zero_apply,add_zero]
    rfl
  change HasDerivAt (fun t => kernelEvolutionIn e s φ t x) (driftedHeatOperator g f U x) r at ht
  rw [show driftedHeatOperator g f U x =
    laplacian (LeviCivita (g.lift p)) (g.lift p) (U.lift p) z from
    hL.trans (g.laplacianFunction_project U p z)] at ht
  exact ht

include he in
/-- One uniform-in-pole temporal Lipschitz constant suffices for the complete past. -/
theorem CylindricalModel.exists_lipschitz_row_time (H : CylindricalModel g f) (φ : SmoothFunction A)
    (hK : HasCompactSupport (φ : X → ℝ)) (hn : ∀ x, 0 ≤ φ x) :
    ∃ C : ℝ≥0, ∀ (s : Iio (0 : ℝ)) (x : X),
      LipschitzOnWith C (fun r => kernelEvolutionIn e s φ r x) (Ioo (s : ℝ) 0) := by
  obtain ⟨C,hC⟩ := H.exists_initial_test_time_bound he φ hK hn
  exact ⟨C,lipschitz_row_time_of_initial_bound e he φ.smooth_lift
    (fun ψ h => (⟨ψ,h⟩ : SmoothFunction A).continuous) hK hn C hC⟩

end BryantOrbifold
