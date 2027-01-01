/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSubsequencePairs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RadiusSublevelNullity
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass

/-! # Four-dimensional slice mass on the actual tangent

The constant is uniform over every center in a bounded past time range
and every slice in a fixed compact negative time interval. The measure is
the distinguished probability of the same supported physical limit.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

include B in
/-- On a compact negative time band every small P-star ball has distinguished
slice mass at most a constant times its radius to the fourth power. -/
theorem exists_original_limit_slice_mass_bound
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (u v q : ℝ) (huv : u ≤ v) (hv : v < 0) :
    let P := ofConjugateHeatFlowSupport μ
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : P.flow.SpaceTime), q ≤ (z.time : ℝ) →
      ∀ (s : P.times), (s : ℝ) ∈ Icc u v → ∀ (r : ℝ≥0), (r : ℝ) ^ 2 ≤ 1 / 4 →
        ∀ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ P.times,
          (P.conjugate.probability s).toMeasure.real (parabolicBallSlice P.flow s z r hb)
            ≤ D * (r : ℝ) ^ 4 := by
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  let P := ofConjugateHeatFlowSupport μ
  let a := min u q - 1
  have hau : a + 1 ≤ u := by dsimp [a]; linarith [min_le_left u q]
  have haq : a + 1 ≤ q := by dsimp [a]; linarith [min_le_right u q]
  obtain ⟨N,hN⟩ := exists_nat_gt (-a)
  let ρ : ℕ → ℕ := fun n => n + N
  have hρ : StrictMono ρ := by intro i j hij; dsimp [ρ]; omega
  have hfloor (k : ℕ) : -a < (ρ k : ℝ) + 1 := by
    have hk : (N : ℝ) ≤ (ρ k : ℝ) := by exact_mod_cast (show N ≤ ρ k by dsimp [ρ]; omega)
    linarith
  have hslab (k : ℕ) : Icc a 0 ⊆ (originalInterval (ρ k)).carrier := by
    intro t ht
    exact ⟨by linarith [hfloor k, ht.1], ht.2⟩
  let p (j : ℕ) := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  have hNash (k : ℕ) : -B.Y ≤ pointedNashEntropy (B.originalSolution (ρ k)).base.metric
      (B.normalizedKernel (ρ k)) u 0 (p (ρ k)) := by
    have he := B.entropy (ρ k) (-u) ⟨by linarith, by linarith [hfloor k]⟩
    rw [neg_neg] at he
    exact he
  obtain ⟨C, hC⟩ := B.exists_convergent_subsequence_supports hρ
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  have hmass := exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point
    (fun k => B.originalSolution (ρ k)) (fun _ => ordConnected_Ioc)
    (fun k => interior_subset_regular (ρ k)) (fun k => B.ricci (ρ k))
    (fun k => B.rescaled (ρ k)) (fun k => greatest (ρ k)) hslab huv
    (δ := 1) zero_lt_one (by linarith) (L := -u) (by linarith) (m := -v) (by linarith)
    (by linarith) (σ := 1) zero_lt_one (fun k => p (ρ k)) hNash P C hC
    ordConnected_Iic ordConnected_Iic (show a ≤ 0 by linarith) hc
    ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ hv
  let D := transportSliceKernelMassConstant 4 B.Y (-u) 1 ((-v)/2) 3 2 3 1
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro z hz s hs r hr hb
  obtain ⟨_, h⟩ := hmass z (haq.trans hz) s hs r hr
  have hle : (P.conjugate.probability s).toMeasure (parabolicBallSlice P.flow s z r hb) ≤
      ENNReal.ofReal (max D 0 * (r : ℝ) ^ 4) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left D 0) (by positivity : 0 ≤ (r : ℝ)^4)))
    calc
      _ ≤ ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ (Euc 4))
          B.Y (-u) 1 ((-v)/2) 3 2 3 1 * (r : ℝ) ^ Module.finrank ℝ (Euc 4)) := h
      _ = _ := by simp [D, Euc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (le_max_right D 0) (by positivity)))

include B in
/-- The physical source estimates provide the uniform mass input used to
integrate the small-curvature-radius covers over each negative time band. -/
theorem hasLocalFourthPowerMass
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4)) :
    HasLocalFourthPowerMass (ofConjugateHeatFlowSupport μ).conjugate :=
  B.exists_original_limit_slice_mass_bound hc

end BryantBlueprint.PhysicalSourceSlabs
