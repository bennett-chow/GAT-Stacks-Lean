/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomAtlas
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass

/-! # Almost-everywhere full chart mass on the infinitesimal tangent at a zero-radius point -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  (E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν))

/-- Every selected subsequence has a correspondence using the actual terminal supports. -/
theorem exists_convergent_supports {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    ∃ C : Correspondence.{u,u} (fun o => (E.supportedPairs ρ o).flow) (Iic 0),
      ConvergesWithinOnCompacts (E.supportedPairs ρ) C ∅ := by
  let P := ofConjugateHeatFlowSupport ν
  let Cρ := reindexOriginalSources P E.slabFlow E.slabMeasure ρ E.sourceCorrespondence
  obtain ⟨C,_,_,hpair,_⟩ := exists_restrictSourceSupport_pairConvergence P
    (fun i => E.slabFlow (ρ i)) (fun i => E.slabMeasure (ρ i)) Cρ
  refine ⟨C,hpair ∅ ?_⟩
  intro a b hab
  refine ⟨?_,hρ.tendsto_atTop.eventually (E.eventually_subset_window a b hab),?_⟩
  · rw [sdiff_eq_empty.mpr hab, measure_empty]
  · have hh := ((E.sourceCorrespondence_tendsto a b hab).comp hρ.tendsto_atTop).congr'
      (Eventually.of_forall fun i => (fDistanceWithin_reindexOriginalSources_restrictTime
        P E.slabFlow E.slabMeasure E.sourceCorrespondence ρ i (E.slabMeasure (ρ i))
        P.conjugate ∅ (Icc a b)).symm)
    simpa only [empty_inter] using hh

include E in
/-- Four-dimensional upper mass bounds hold for balls around arbitrary centers on the
supported infinitesimal tangent, on every strictly negative compact time band. -/
theorem hasLocalFourthPowerMass
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4)) :
    HasLocalFourthPowerMass (ofConjugateHeatFlowSupport ν).conjugate := by
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  let P := ofConjugateHeatFlowSupport ν
  intro u v q huv hv
  let a := min u q - 1
  have hau : a + 1 ≤ u := by dsimp [a]; linarith [min_le_left u q]
  have haq : a + 1 ≤ q := by dsimp [a]; linarith [min_le_right u q]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (E.eventually_subset_window a 0 (fun _ h => h.2))
  let ρ (i : ℕ) := i + N
  have hρ : StrictMono ρ := fun _ _ h => Nat.add_lt_add_right h N
  have hslab (i : ℕ) : Icc a 0 ⊆ (E.interval (ρ i)).carrier := hN _ (Nat.le_add_left N i)
  let p (i : ℕ) := (E.point (ρ i)).val
  obtain ⟨A,hA⟩ := E.exists_slab_entropy_floor
  have hNash (i : ℕ) : -(-A) ≤ pointedNashEntropy (E.slabSolution (ρ i)).base.metric
      (E.zoomKernel (ρ i)) u 0 (p i) := (neg_neg A).le.trans
    (hA _ _ (hslab i ⟨by linarith,huv.trans hv.le⟩) _ (E.greatest _).1 (huv.trans_lt hv) _)
  obtain ⟨C,hC⟩ := E.exists_convergent_supports hρ
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  have hreg (i : ℕ) : interior (E.interval i).carrier ⊆ (E.interval i).regular := by
    change interior (Ioc _ _) ⊆ Ioo _ _
    rw [interior_Ioc]
  have hm := exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point
    (fun i => E.slabSolution (ρ i)) (fun _ => ordConnected_Ioc) (fun i => hreg (ρ i))
    (fun i => E.slab_ricci (ρ i)) (fun i => E.slab_kernel (ρ i)) (fun i => E.greatest (ρ i))
    hslab huv (δ := 1) zero_lt_one (by linarith) (L := -u) (by linarith) (m := -v) (by linarith)
    (by linarith) (σ := 1) zero_lt_one p hNash P C hC ordConnected_Iic ordConnected_Iic
    (show a ≤ 0 by linarith) hc ⟨0,show (0 : ℝ) ≤ 0 from le_rfl⟩ hv
  let K := transportSliceKernelMassConstant 4 (-A) (-u) 1 ((-v)/2) 3 2 3 1
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro z hz s hs r hr hb
  obtain ⟨_,h⟩ := hm z (haq.trans hz) s hs r hr
  have hle : (P.conjugate.probability s).toMeasure (parabolicBallSlice P.flow s z r hb) ≤
      ENNReal.ofReal (max K 0 * (r : ℝ)^4) := by
    refine h.trans ?_
    apply ENNReal.ofReal_le_ofReal
    simpa only [Euc, finrank_euclideanSpace_fin] using
      mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity : 0 ≤ (r : ℝ)^4)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (le_max_right K 0) (by positivity)))

variable {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- For almost every negative time, the inner atlas has full mass simultaneously for the heat
kernel of every later point, even if that later point is singular. -/
theorem ZoomAtlas.ae_full_chart_mass (D : E.ZoomAtlas p)
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4)) :
    let P := ofConjugateHeatFlowSupport ν
    ∀ᵐ s : ℝ, ∀ hs : s ∈ P.times, s < 0 → ∀ (b : P.times) (x : P.flow.Slice b)
      (hsb : (⟨s,hs⟩ : P.times) < b), (P.flow.kernelProbability ⟨s,hs⟩ b hsb.le x).toMeasure
        {y | (⟨⟨s,hs⟩,y⟩ : P.flow.SpaceTime) ∉ ⋃ j, range (D.chart j).lim.toSpaceTime} = 0 := by
  have hn := ae_kernel_null_zero_radius hc _ p D.radius D.covers (E.hasLocalFourthPowerMass hc)
  filter_upwards [hn] with s h
  intro hs hneg b x hsb
  refine measure_mono_null (fun y hy => ?_) (h hs hneg b x hsb)
  apply le_antisymm _ bot_le
  apply le_of_not_gt
  intro hp
  apply hy
  rw [D.image]
  exact ⟨hp,hneg⟩

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
