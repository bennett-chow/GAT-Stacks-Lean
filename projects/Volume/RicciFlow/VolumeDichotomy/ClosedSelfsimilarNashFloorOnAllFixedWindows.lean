/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentPhysicalSolitonError
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityAnchors
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls
import RicciFlow.Bamler.Structure.SelfsimilarEntropy

/-! # A single Nash floor on all fixed negative time windows of selfsimilar rows -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
-- Compare W and N on the same closed slab as the original entropy defect.
/-- The scale-one anchor controls the original Nash entropy throughout each fixed
compact strict-past interval with error at most the actual row tolerance. -/
theorem original_selfsimilar_nash_ge_anchor_sub_error
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (c d : ℝ) (neg : d < 0) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc c d, P.unitNashAnchor i - ε i ≤
      pointedNashEntropy (P.metric i) (P.originalKernel i) t 0 (P.pole i) := by
  have error := (P.tangent_rows_soliton_error_on_negative_band vanish (l := c) neg good).2.1
  have depth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [good,error,depth.eventually (eventually_gt_atTop (-c))] with i hi raw domain
  intro t ht
  let q := -((P.depth i : ℝ) + 1)
  have first : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
  have qt : q ≤ t := by dsimp only [q]; linarith only [domain,ht.1]
  have t0 := ht.2.trans_lt neg
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) 0 le_rfl) :=
    {base.metric := P.metric i}
  have flow : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn first (P.ricciFlow i)
  have kernel := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr first.le) 0
    (right_mem_Icc.mpr first.le) first.le
  have smooth := (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr first.le) 0
    (right_mem_Icc.mpr first.le) first.le
  have err := raw t ht
  rw [selfsimilarScalarError_eq_ofReal_integral kernel qt t0 le_rfl 1 (P.pole i)] at err
  have near := abs_pointedWEntropy_sub_le_integral_defect kernel qt t0 le_rfl (P.pole i)
    (P.unitNashAnchor i)
  have scalar := (ENNReal.ofReal_le_ofReal_iff hi.epsilon_pos.le).mp err
  simp only [one_pow,zero_sub] at scalar
  simp only [zero_sub] at near
  have lower := (abs_le.mp (near.trans scalar)).1
  have age : 0 - t ∈ Ioc (0 : ℝ) (0 - q) := ⟨sub_pos.mpr t0,sub_le_sub_left qt 0⟩
  have cmp := pointedWEntropy_le_nashEntropy S flow kernel smooth le_rfl (fun _ ht => ht)
    (fun _ ht => ht) age (P.pole i)
  simp only [SolutionOn.family_metric,zero_sub,neg_neg] at cmp
  dsimp only [S] at cmp
  change P.unitNashAnchor i - ε i ≤ pointedNashEntropy S.base.metric (P.originalKernel i)
    t 0 (P.pole i)
  apply le_trans _ cmp
  linarith only [lower]

/-- The floor is chosen before the physical scales. Only the tail depends on the
time window. The bound in the closed-source presentation suffices. -/
theorem original_selfsimilar_nash_floor_on_all_fixed_windows
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∀ c d : ℝ, d < 0 → ∀ᶠ i in atTop, ∀ t ∈ Icc c d,
      L - 1 ≤ pointedNashEntropy (P.metric i) (P.originalKernel i) t 0 (P.pole i) := by
  intro c d hd
  filter_upwards [P.original_selfsimilar_nash_ge_anchor_sub_error vanish good c d hd,
    P.entropy,good] with i atScale unit row t ht
  have anchor : L ≤ P.unitNashAnchor i := by simpa only [unitNashAnchor,zero_sub] using unit
  exact (sub_le_sub anchor row.epsilon_lt_one.le).trans (atScale t ht)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
