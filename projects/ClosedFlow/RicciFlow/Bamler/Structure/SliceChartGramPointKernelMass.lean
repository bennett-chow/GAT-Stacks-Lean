/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassDistortion
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassNoncollapse

/-! # Assembly: the pole-kernel ball-mass bound from its children

Bamler III (arXiv:2009.03243v2), Lemma `Lem_almost_eucl_slice_loc` (b). For
`x ∈ B_t(q, s/5)` the ball `B = B_t(x, ρ s)` lies in `B_t(q, s/4)`. On `B` the
conjugate kernel is at least `c₁ s⁻⁴` (pointwise child), and
`vol_{t'} B ≥ c₀ vol_t B ≥ c₀ c₂ s⁴` (distortion and noncollapsing children),
so the conjugate measure of `B` is at least `c₁ c₀ c₂`. The noncollapsing and
distortion children are proved; only the pointwise Gaussian lower bound remains.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- A time-`v` Riemannian ball of a closed source is Borel. -/
theorem ClosedUnitRicciSource.measurableSet_edist_ball (X : ClosedUnitRicciSource.{u} E)
    (v : ℝ) (x : X.data.M) (r : ℝ) :
    MeasurableSet {y | riemannianEDistOf (X.data.S.base.metric v) x y < ENNReal.ofReal r} := by
  let : PseudoMetricSpace X.data.M := (X.data.S.base.metric v).toPseudoMetricSpace
  let : MetricSpace X.data.M := MetricSpace.ofT0PseudoMetricSpace X.data.M
  have he : {y | riemannianEDistOf (X.data.S.base.metric v) x y < ENNReal.ofReal r} =
      Metric.ball x r := by
    ext y
    change edist x y < ENNReal.ofReal _ ↔ dist y x < _
    rw [edist_lt_ofReal, dist_comm]
  rw [he]
  exact measurableSet_ball

/-- The pointwise kernel bound, noncollapsing and volume distortion children give
the conjugate kernel mass bound on every ball `B_t(x, ρ s)`, `x ∈ B_t(q, s/5)`. -/
theorem sliceChartGramPointKernelMass_of_children
    (hP : SliceChartGramPointKernelPointwiseLowerStatement.{u, uE})
    (hV : SliceChartGramPointNoncollapseStatement.{u, uE})
    (hD : SliceChartGramPointVolumeDistortionStatement.{u, uE}) :
    SliceChartGramPointKernelMassStatement.{u, uE} := by
  intro A ρ h hρ hh
  obtain ⟨c₁, hc₁, hP'⟩ := hP h hh
  obtain ⟨c₂, ηV, hc₂, hηV, hV'⟩ := hV A ρ hρ
  obtain ⟨c₀, hc₀, hD'⟩ := hD
  refine ⟨c₁ * (c₀ * c₂), min ηV 1, by positivity, by positivity, ?_⟩
  intro E _ _ _ hE X hX hreg q t η s ht hη hs hks hcurv hent x hx t' ht'
  have hs0 : 0 < s := hs.1
  have hηpos : 0 < η := hη.1
  have hηV' : η ∈ Ioc (0 : ℝ) ηV := ⟨hηpos, hη.2.trans (min_le_left _ _)⟩
  have hη1 : η ≤ 1 := hη.2.trans (min_le_right _ _)
  have hks' : X.kernelStart ≤ t - s ^ 2 := by
    have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hηpos).2 hη1
    have hmul : s ^ 2 ≤ η⁻¹ * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) hi
    simp only [splittingStart] at hks
    linarith only [hks, hmul]
  let g := X.data.S.base.metric
  let B := {x' | riemannianEDistOf (g t) x x' < ENNReal.ofReal (ρ * s)}
  have hBsub : B ⊆ {y | riemannianEDistOf (g t) q y < ENNReal.ofReal (s / 4)} := by
    intro y hy
    have hρs : 0 ≤ ρ * s := mul_nonneg hρ.1.le hs0.le
    calc riemannianEDistOf (g t) q y
        ≤ riemannianEDistOf (g t) q x + riemannianEDistOf (g t) x y :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (s / 5) + ENNReal.ofReal (ρ * s) := ENNReal.add_lt_add hx hy
      _ = ENNReal.ofReal (s / 5 + ρ * s) := (ENNReal.ofReal_add (by positivity) hρs).symm
      _ ≤ ENNReal.ofReal (s / 4) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith only [hρ.2, hs0]
  have hBm : MeasurableSet B := X.measurableSet_edist_ball t x (ρ * s)
  have hhs : 0 < h * s ^ 2 := by have := hh.1; positivity
  have ht't : t' < t := by linarith only [ht'.2, hhs]
  have ht'D : t' ∈ Icc (t - s ^ 2 / 2) t := by
    refine ⟨?_, ht't.le⟩
    have hle : h * s ^ 2 ≤ s ^ 2 / 2 := by nlinarith only [hh.2, sq_nonneg s]
    linarith only [ht'.1, hle]
  have hvt : ENNReal.ofReal (c₂ * s ^ 4) ≤ sliceVolume g t B :=
    hV' E hE X hX hreg q t η s ht hηV' hs hks hcurv hent x hx
  have hvol : ENNReal.ofReal c₀ * ENNReal.ofReal (c₂ * s ^ 4) ≤ sliceVolume g t' B := by
    refine le_trans ?_ (hD' E hE X hX hreg q t s ht hs hks' hcurv B hBm hBsub t' ht'D)
    gcongr
  have hs4 : 0 < s ^ 4 := by positivity
  rw [conjugateKernelMeasure_of_lt _ _ ht't]
  calc ENNReal.ofReal (c₁ * (c₀ * c₂))
      = ENNReal.ofReal (c₁ / s ^ 4) *
          (ENNReal.ofReal c₀ * ENNReal.ofReal (c₂ * s ^ 4)) := by
        rw [← ENNReal.ofReal_mul hc₀.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (c₁ / s ^ 4) * sliceVolume g t' B := by gcongr
    _ = ∫⁻ _ in B, ENNReal.ofReal (c₁ / s ^ 4) ∂sliceVolume g t' :=
        (setLIntegral_const B _).symm
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (X.kernel q t y t') ∂sliceVolume g t' :=
        setLIntegral_mono' hBm fun y hy => ENNReal.ofReal_le_ofReal
          (hP' E hE X hX hreg q t s ht hs hks' hcurv y (hBsub hy) t' ht')
    _ = (sliceVolume g t').withDensity (fun y => ENNReal.ofReal (X.kernel q t y t')) B :=
        (withDensity_apply _ hBm).symm

/-- The kernel mass bound rests only on the local Gaussian lower bound for the
pole kernel; noncollapsing and volume distortion are proved. -/
theorem sliceChartGramPointKernelMass_of_pointwiseLower
    (hP : SliceChartGramPointKernelPointwiseLowerStatement.{u, uE}) :
    SliceChartGramPointKernelMassStatement.{u, uE} :=
  sliceChartGramPointKernelMass_of_children hP sliceChartGramPointNoncollapse
    sliceChartGramPointVolumeDistortion


end RicciFlow.Bamler.Structure
