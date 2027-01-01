/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedMassPersistence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedWorldlineRows

/-! # Finite physical coverings propagate a majority across the reference time -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S V} (B : PhysicalSourceSlabs R)

/-- If finitely many sets cover a region carrying half the probability, at least
one of them carries a proportion depending only on their number. -/
theorem exists_mass_of_finite_half_cover {X ι : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (F : Finset ι) (U : Set X) (K : ι → Set X)
    (hu : 1 / 2 ≤ μ.toMeasure.real U) (hC : U ⊆ ⋃ i ∈ F, K i) :
    ∃ i ∈ F, 1/(4*((F.card : ℝ)+1)) ≤ μ.toMeasure.real (K i) := by
  classical
  by_contra! h
  have hsum := hu.trans ((measureReal_mono (μ := μ.toMeasure) hC (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le F K))
  have hle := Finset.sum_le_sum (fun i hi => (h i hi).le)
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have h' := hsum.trans hle
  have hc : 0 ≤ (F.card : ℝ) := by positivity
  field_simp [show (4 : ℝ)*((F.card : ℝ)+1) ≠ 0 by positivity] at h'
  nlinarith

/-- A true closed-stage distinguished row agrees with its original terminal
conjugate kernel on all sets of physical labels. -/
theorem measure_eq_original_terminal_row (j : ℕ) (t : physicalWindow j) :
    ((B.measures j).probability t).toMeasure = conjugateKernelMeasure
      (R.physicalMetricFamily (B.index j)) (B.normalizedKernel j) 0
      ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))) t := by
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  exact ((B.flow j).conjugateHeatKernelOfGreatest_probability (greatest j) p t).trans
    (B.flow_kernel j (w := ⟨0,(greatest j).1⟩) t.2.2 p)

set_option maxHeartbeats 800000 in
-- The original smooth and supported slice measures have distinct carriers.
/-- A finite cover of a majority set at the moving anchor supplies a later
positive-mass ball on the same actual closed stage. Both balls use the later
metric, so the kernel estimate follows by varying one spatial cutoff in time. -/
theorem exists_later_mass_of_original_cover (A C₁ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (j : ℕ) (c t : physicalWindow j), c < t → (t : ℝ) < 0 →
      ∀ {ι : Type v} (F : Finset ι) (z : ι → S.Space) {r : ℝ}, 0 < r →
      (t : ℝ)-c ≤ A*r^2 → L/r^2*((t : ℝ)-c) ≤ 1/(8*((F.card : ℝ)+1)) →
      ∀ U : Set S.Space, 1 / 2 ≤ ((B.measures j).probability c).toMeasure.real U →
      U ⊆ ⋃ i ∈ F, riemannianBallOf (M := S.Space)
        (R.physicalMetricFamily (B.index j) t) (z i) (r/4) →
      (∀ i ∈ F, ∀ v ∈ Icc (c : ℝ) (t : ℝ), ∀ y,
        riemannianEDistOf (R.physicalMetricFamily (B.index j) t) (z i) y < ENNReal.ofReal (2*r) →
        curvDerivNorm 0 (R.physicalMetricFamily (B.index j) v) y ≤ (r^2)⁻¹) →
      (∀ i ∈ F, ∀ v ∈ Ioo (c : ℝ) (t : ℝ), ∀ y,
        riemannianEDistOf (R.physicalMetricFamily (B.index j) t) (z i) y < ENNReal.ofReal (r/2) →
        curvDerivNorm 1 (R.physicalMetricFamily (B.index j) v) y ≤
          C₁/(r^2*Real.sqrt (v-c))) →
      ∃ i ∈ F, 1/(8*((F.card : ℝ)+1)) ≤ ((B.measures j).probability t).toMeasure.real
        (riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) t) (z i) (r/2)) := by
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  obtain ⟨L,hL,hcut⟩ := forward_mass_in_ball_of_curvature.{u} (Euc 4) A C₁
  refine ⟨L,hL,?_⟩
  intro j c t hct ht ι F z r hr hgap hsmall U hU hcover hRm hDRm
  let G := R.physicalMetricFamily (B.index j)
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  obtain ⟨i,hi,hprev⟩ := exists_mass_of_finite_half_cover ((B.measures j).probability c) F U
    (fun i => riemannianBallOf (M := S.Space) (G t) (z i) (r/4)) hU hcover
  have hwin := ordConnected_Ioc.out c.2 (greatest j).1
  have hpart := (B.ricci j).mono (ordConnected_Ioc.out c.2 t.2)
  have hflow : RicciFlow.Geometry.IsRicciFlowOn G (Icc (c : ℝ) (t : ℝ)) :=
    ⟨fun _ ha _ hb _ => metricFamilyLocallySmoothOn_of_locallySmoothOn hpart.metric_local_extension
      (ordConnected_Icc.out ha hb),hpart.equation⟩
  have hm := hcut S.Space G p (z i) (B.rescaled j c 0 (lt_trans hct ht) hwin)
    (metricFamilyLocallySmoothOn_of_locallySmoothOn (B.ricci j).metric_local_extension hwin)
    hflow le_rfl hct ht le_rfl hr hgap
    (hRm i hi) (hDRm i hi)
  dsimp only at hm
  change (conjugateKernelMeasure G (B.normalizedKernel j) 0 p c).real _ - _ ≤
    (conjugateKernelMeasure G (B.normalizedKernel j) 0 p t).real _ at hm
  rw [← B.measure_eq_original_terminal_row j c,← B.measure_eq_original_terminal_row j t] at hm
  refine ⟨i,hi,?_⟩
  have hcoeff : 1/(4*((F.card : ℝ)+1)) = 2*(1/(8*((F.card : ℝ)+1))) := by
    field_simp
    ring
  rw [hcoeff] at hprev
  apply le_trans _ hm
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  exact (add_le_add_left hsmall _).trans ((two_mul _).symm.le.trans hprev)

end BryantBlueprint.PhysicalSourceSlabs
