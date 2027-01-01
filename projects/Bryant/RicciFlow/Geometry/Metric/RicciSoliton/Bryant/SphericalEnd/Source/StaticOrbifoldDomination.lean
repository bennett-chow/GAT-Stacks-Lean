/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldRowHarnack
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldCutoff

/-! # Domination of actual backward heat laws by the integrated orbifold Li--Yau estimate -/
open Set Filter MeasureTheory Function Real Bamler MetricFlow Manifold
open scoped ContDiff Manifold NNReal ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
universe u
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- Positive compactly supported smooth orbifold tests determine the order of
finite Borel measures. The test may have nonzero value at a singular point. -/
theorem measure_le_smul_of_orbifold_tests [LocallyCompactSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Atlas X) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : ℝ≥0)
    (h : ∀ φ : SmoothFunction A, HasCompactSupport (φ : X → ℝ) → (∀ x, 0 ≤ φ x) →
      ∫ x, φ x ∂μ ≤ (C : ℝ)*∫ x, φ x ∂ν) : μ ≤ C • ν := by
  have hopen (U : Set X) (hU : IsOpen U) : μ U ≤ (C • ν) U := by
    apply le_of_forall_lt
    intro b hb
    obtain ⟨K,hKU,hK,hbK⟩ := hU.exists_lt_isCompact hb
    obtain ⟨φ,hC,hone,hsup,hφ⟩ := A.exists_smooth_cutoff hK hU hKU
    have hlow : μ K ≤ ENNReal.ofReal (∫ x, φ x ∂μ) :=
      (φ.continuous.integrable_of_hasCompactSupport hC).measure_le_integral
        (Eventually.of_forall fun x => (hφ x).1) (fun x hx => (hone hx).ge)
    have hhigh : ENNReal.ofReal (∫ x, φ x ∂ν) ≤ ν U := integral_le_measure
      (fun x _ => (hφ x).2)
      (fun x hx => (image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h))).le)
    apply hbK.trans_le (hlow.trans _)
    apply (ENNReal.ofReal_le_ofReal (h φ hC (fun x => (hφ x).1))).trans
    rw [ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal,Measure.smul_apply]
    exact mul_le_mul_of_nonneg_left hhigh zero_le
  intro S
  rw [S.measure_eq_iInf_isOpen (C • ν)]
  exact le_iInf fun U => le_iInf fun hSU => le_iInf fun hU => (measure_mono hSU).trans (hopen U hU)

/-- The genuine physical heat probabilities at two backward depths obey
the four-dimensional power-two one-point Harnack comparison. -/
theorem CylindricalModel.physicalHeatDepthDomination_of_singular_static
    [MeasurableSpace X] [BorelSpace X] (H : CylindricalModel g f)
    {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
    (hRic : ∀ o (z : (A.chart o).Domain), metricRicciAt (g.lift o) z = 0)
    (hzero : ∀ o, gradFun (g.lift o) (f.lift o) (A.chart o).origin = 0)
    (t : Iio (0 : ℝ)) (p : X) : HasPhysicalHeatDepthDomination e t p := by
  let _ := H.connected
  let _ := H.complete
  let _ : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let _ : SecondCountableTopology X := H.limits.secondCountable
  intro a b hba
  refine ⟨IsometryEquiv.refl X,?_⟩
  let C : ℝ≥0 := ⟨(((t : ℝ)-b)/((t : ℝ)-a))^2,sq_nonneg _⟩
  change (backwardProbabilityIn e t p a).toMeasure.map id ≤ ENNReal.ofReal (C : ℝ) • _
  rw [Measure.map_id,ENNReal.ofReal_coe_nnreal]
  change (backwardProbabilityIn e t p a).toMeasure ≤ C • (backwardProbabilityIn e t p b).toMeasure
  apply measure_le_smul_of_orbifold_tests A
  intro φ hs hn
  rw [integral_backwardProbabilityIn e t p a φ.continuous,
    integral_backwardProbabilityIn e t p b φ.continuous]
  have hA : (a : ℝ) < t := a.property
  have hB : (b : ℝ) < t := b.property
  have ht : (t : ℝ) < 0 := t.property
  have hab : (b : ℝ) ≤ a := hba
  let A₀ : Iio (0 : ℝ) := ⟨a,hA.trans ht⟩
  let B : Iio (0 : ℝ) := ⟨b,hB.trans ht⟩
  let r : Iio (0 : ℝ) := ⟨(b : ℝ)+((t : ℝ)-a),mem_Iio.mpr (by linarith)⟩
  have hBr : B < r := by change (b : ℝ) < b + ((t : ℝ) - a); linarith [a.property]
  have hrt : r ≤ t := by change (b : ℝ) + ((t : ℝ) - a) ≤ t; linarith
  have hI (s u : Iio (0 : ℝ)) : Icc (s : ℝ) u ⊆ Iio 0 := fun _ h => h.2.trans_lt u.property
  have heq := he.kernelEvolution_eq_of_sub_eq A₀ t B r a.property hBr
    (hI A₀ t) (hI B r) (by dsimp [A₀,B,r]; ring) φ.smooth_lift hs hn p
  rw [heq]
  let P := kernelEvolutionIn e B φ
  have hw := he.solves B t b.property (hI B t) φ φ.smooth_lift hs hn
  have hc := hw.1.comp (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo (fun τ : ℝ => (τ,p)) (Icc (B : ℝ) t) (Icc (B : ℝ) t ×ˢ univ)
      from fun _ hx => ⟨hx,mem_univ _⟩)
  have hder (z : ℝ) (hz : z ∈ Ioo (B : ℝ) t) : DifferentiableAt ℝ (fun τ => P τ p) z :=
    ((hw.2.2 z ⟨hz.1,hz.2.le⟩).2 p).hasDerivAt (Icc_mem_nhds hz.1 hz.2) |>.differentiableAt
  have hmono := monotoneOn_sq_elapsed_mul_of_differential_harnack
    (u := fun τ => P τ p) hc (fun z hz => (hder z hz).hasDerivAt.hasDerivWithinAt)
    (fun z hz => H.differentialHarnack_orbifold_row he hRic hzero φ hs hn B
      ⟨hz.1,hz.2.trans ht⟩ p)
  have hh := hmono (show (r : ℝ) ∈ Icc (B : ℝ) t from ⟨hBr.le,hrt⟩)
    (right_mem_Icc.mpr hB.le) hrt
  change ((r : ℝ)-b)^2 * _ ≤ _ at hh
  have har : (r : ℝ) - b = (t : ℝ) - a := by dsimp [r]; ring
  rw [har] at hh
  change _ ≤ (((t : ℝ)-b)/((t : ℝ)-a))^2 * _
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr a.property))]
  linarith only [hh]

end BryantOrbifold
