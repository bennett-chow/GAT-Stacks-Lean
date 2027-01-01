/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Analysis.Heat.Evolving.MeanVariation
/-! # Time variation of the actual first-stage conjugate mass tested by a fixed cutoff -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open Metric DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection

/-- The native first-stage distinguished row on the full physical manifold is the
actual rescaled conjugate kernel based at its physical terminal pole. -/
theorem measure_probability_eq_conjugateKernel (n : ℕ) (s : Ioc a b) :
    ((B.measure B.rescaled n).probability s).toMeasure =
      conjugateKernelMeasure (B.metric n) (B.normalizedKernel n (B.kernel n))
        b (B.physicalPole n) s := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  rw [(B.flow B.rescaled n).conjugateHeatKernelOfGreatest_probability B.greatest (B.physicalPole n)]
  exact metricFlowOfRicciFlowOn_kernel ordConnected_Ioc (B.ricci n) (B.rescaled n) s.2.2
    (B.physicalPole n)

/-- A common bound for the Laplacian of a compact cutoff on a time band controls
the actual distinguished probability means on the physical finite-stage manifold. -/
theorem abs_test_mean_sub_le_of_laplacian_bound (n : ℕ) (s v : Ioc a b)
    (hsv : (s : ℝ) ≤ v) (hvb : (v : ℝ) < b) (w : S.Space → ℝ)
    (hw : ContMDiff (𝓘(ℝ, Euc 4)) 𝓘(ℝ) ∞ w) {L : ℝ}
    (hL : ∀ t ∈ Icc (s : ℝ) v, ∀ x, |laplacian (LeviCivita (B.metric n t))
      (B.metric n t) w x| ≤ L) :
    |(∫ x, w x ∂((B.measure B.rescaled n).probability v).toMeasure) -
        ∫ x, w x ∂((B.measure B.rescaled n).probability s).toMeasure| ≤ L * ((v : ℝ) - s) := by
  rw [B.measure_probability_eq_conjugateKernel,B.measure_probability_eq_conjugateKernel]
  let G := B.metric n
  let K := B.normalizedKernel n (B.kernel n)
  let ν (t : ℝ) := conjugateKernelMeasure G K b (B.physicalPole n) t
  have hsub : Icc (s : ℝ) b ⊆ Ioc a b := fun _ h => ⟨s.2.1.trans_le h.1,h.2⟩
  have hK := B.rescaled n s b (hsv.trans_lt hvb) hsub
  have hG := metricFamilyLocallySmoothOn_of_locallySmoothOn (B.ricci n).metric_local_extension hsub
  have hh := abs_conjugate_integral_sub_le_heat_residual hK hG le_rfl hvb le_rfl
    (B.physicalPole n) (fun _ x => w x) (hw.comp contMDiff_snd).contMDiffOn
    (right_mem_Icc.mpr hsv) (left_mem_Icc.mpr hsv)
  apply hh.trans
  let f (t : ℝ) := ∫ x, |laplacian (LeviCivita (G t)) (G t) w x| ∂ν t
  have hbd (t : ℝ) (ht : t ∈ Set.uIoc (s : ℝ) v) : ‖f t‖ ≤ L := by
    rw [Set.uIoc_of_le hsv] at ht
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate ht.1.le
      (ht.2.trans hvb.le) le_rfl (B.physicalPole n)
    have hb' := norm_integral_le_of_norm_le_const (μ := ν t)
      (f := fun x => |laplacian (LeviCivita (G t)) (G t) w x|) (C := L)
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs,abs_abs] using (hL t ⟨ht.1.le,ht.2⟩ x))
    simpa only [probReal_univ,mul_one,one_mul] using hb'
  have hder (t : ℝ) (x : S.Space) :
      derivWithin (fun _ : ℝ => w x) (Icc (s : ℝ) v) t = 0 :=
    congrFun (derivWithin_const (𝕜 := ℝ) (w x) (s := Icc (s : ℝ) v)) t
  calc
    _ = ∫ t in (s : ℝ)..v, f t := by
      apply intervalIntegral.integral_congr
      intro t _
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change |derivWithin (fun _ : ℝ => w x) (Icc (s : ℝ) v) t -
          laplacian (LeviCivita (G t)) (G t) w x| = _
        rw [hder t x,zero_sub,abs_neg]
    _ ≤ _ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hsv),mul_comm]
        using intervalIntegral.norm_integral_le_of_norm_le_const hbd)

end BryantBlueprint.FirstBlowupSlab
