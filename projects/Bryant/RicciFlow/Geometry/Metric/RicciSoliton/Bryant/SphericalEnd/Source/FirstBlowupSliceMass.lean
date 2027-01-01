/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakParabolicNullity

/-! # Uniform four-dimensional parabolic slice masses on interior bands of the first limit -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t p l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
local notation "Q" => ofConjugateHeatFlowSupport ν

/-- On a band separated from the lower face, the recentered probability of every
small parabolic ball on a slice is bounded by a constant times its fourth power. -/
theorem RadiusAtlas.exists_limit_slice_mass_bound
    {q : (MetricFlowPair.ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩}
    (D : B.RadiusAtlas ν q) (hc : (Q).flow.IsHConcentrated (bamlerHn 4))
    {u v : ℝ} (hu : a + 1 < u) (huv : u ≤ v) (hv : v < b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (z : (Q).flow.SpaceTime), u-1/4 ≤ (z.time : ℝ) →
      ∀ (s : Ioc a b), (s : ℝ) ∈ Icc u v → ∀ r : ℝ≥0, (r : ℝ)^2 ≤ 1/8 →
        ∀ h : (z.time : ℝ) - (r^2 : ℝ≥0) ∈ Ioc a b,
          ((Q).conjugate.probability s).toMeasure.real (parabolicBallSlice (Q).flow s z r h)
            ≤ A * (r : ℝ)^4 := by
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  let c := u - 3/4
  have hslab : Icc c b ⊆ B.interval.carrier :=
    fun r h => ⟨by dsimp [c] at h; linarith [h.1],h.2⟩
  have hreg : interior B.interval.carrier ⊆ B.interval.regular := by
    change interior (Ioc a b) ⊆ Ioo a b
    rw [interior_Ioc]
  let y := -B.entropyFloor
  have hN (n : ℕ) : -y ≤ pointedNashEntropy (B.solution (D.1 n)).base.metric
      (B.normalizedKernel (D.1 n) (B.kernel (D.1 n))) u b (B.physicalPole (D.1 n)) := by
    rw [show -y = B.entropyFloor from neg_neg _]
    exact B.entropy _ u ⟨by linarith,huv.trans hv.le⟩ b B.greatest.1 (huv.trans_lt hv) _
  have h := exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point
    (fun n => B.solution (D.1 n)) (fun _ => ordConnected_Ioc) (fun _ => hreg)
    (fun n => B.ricci (D.1 n)) (fun n => B.rescaled (D.1 n)) (fun _ => B.greatest)
    (fun _ => hslab) huv (δ := 1/2) (by norm_num) (by dsimp [c]; linarith)
    (L := b-u) le_rfl (m := b-v) (sub_pos.mpr hv) le_rfl (σ := 1/2) (by norm_num)
    (fun n => B.physicalPole (D.1 n)) hN Q D.2.2.correspondence D.2.2.converges ordConnected_Ioc
    ordConnected_Ioc (show c ∈ Ioc a b from ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩)
    hc ⟨b,B.greatest.1⟩ hv
  let C := transportSliceKernelMassConstant 4 y (b-u) (1/2) ((b-v)/2) 3 2 3 1
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz s hs r hr hb
  obtain ⟨_,hh⟩ := h z (by dsimp [c]; linarith) s hs r (by norm_num at hr ⊢; linarith)
  have hle : ((Q).conjugate.probability s).toMeasure (parabolicBallSlice (Q).flow s z r hb) ≤
      ENNReal.ofReal (max C 0 * (r : ℝ)^4) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity : 0 ≤ (r : ℝ)^4)))
    calc
      _ ≤ ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ (Euc 4))
          y (b-u) (1/2) ((b-v)/2) 3 2 3 1 * (r : ℝ)^Module.finrank ℝ (Euc 4)) := hh
      _ = _ := by simp [C, Euc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (le_max_right C 0) (by positivity)))

end BryantBlueprint.FirstBlowupSlab
