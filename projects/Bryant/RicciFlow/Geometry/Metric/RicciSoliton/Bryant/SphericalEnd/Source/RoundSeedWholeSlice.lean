/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedSynchronousNeighborhood
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedPathSurvival
import RicciFlow.Bamler.Structure.IntrinsicLimit

/-! # Propagation to every point of an unmarked time slice -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open scoped Topology NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ))

include D in
/-- Intrinsicity at every time of the future-continuous supported representative.
Here the original closed approximations supply the almost-always intrinsic slices. -/
theorem RadiusAtlas.isIntrinsic (hf : (V).flow.IsFutureContinuous) : (V).flow.IsIntrinsic := by
  let T : (V).times := ⟨0, mem_Iic.mpr le_rfl⟩
  let : Subsingleton ((B.subsequencePairs D.index none).flow.Slice T) := R.terminal.2
  exact RicciFlow.Bamler.Structure.limit_isIntrinsic_of_futureContinuous D.setting.converges
    (D.setting.ordConnected none) (D.ordConnected none) D.setting.hConcentrated
    D.setting.almostAlwaysIntrinsic hf T (fun t => mem_Iic.mp t.2)

include D hround e in
/-- The four-dimensional smooth slice manifold covers the entire native strict-past metric slice,
including at times where no metric identification was prescribed. -/
theorem RadiusAtlas.surjective_round_toSlice {t : (V).times} (ht : (t : ℝ) < 0) :
    Function.Surjective (SliceManifold.toSlice (F := (V).flow) (t := t.val) (n := 4) t.2) := by
  intro x
  let z : (V).flow.SpaceTime := ⟨t, x⟩
  let w : (V).flow.regularPart :=
    ⟨z, D.isRegularPoint_of_positive_radius z ht (D.radius_pos_of_round_seed hround e z ht)⟩
  obtain ⟨j, ⟨q, r⟩, hz, _, _, _, _, _, _, χ, _, hχ, _⟩ :=
    D.exists_synchronous_chart_at hround e z ht
  let φ := (D.chart j).lim
  have hdim := ((hχ q).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Euc φ.dim) = Module.finrank ℝ (Euc 3 × ℝ) at hdim
  have hd : φ.dim = 4 := by simpa [Euc, Module.finrank_prod] using hdim
  have hy := SliceManifold.exists_val_eq_of_toSpaceTime_eq w φ r.2 hz
  rw [hd] at hy
  obtain ⟨y, hy⟩ := hy
  refine ⟨y, ?_⟩
  have hmk : (⟨t, SliceManifold.toSlice t.2 y⟩ : (V).flow.SpaceTime) = ⟨t, x⟩ :=
    (SliceManifold.mk_toSlice t.2 y).trans (congrArg Subtype.val hy)
  exact eq_of_heq (SpaceTime.mk.inj hmk).2

include hround e in
/-- On the original round seed, existence of a worldline connecting two negative times
through one point of the initial slice implies survival through every point of that slice. -/
theorem RadiusAtlas.survival_whole_slice (hf : (V).flow.IsFutureContinuous)
    {t : (V).times} {s : ℝ} (ht : (t : ℝ) < 0) (hs : s < 0)
    (x y : SliceManifold (V).flow t 4)
    (hx : s ∈ ((V).flow.regularPartSpacetime (D.ordConnected none) (D.nontrivial none)
      (D.compatible none)).survivalTimes (x : (V).flow.regularPart)) :
    s ∈ ((V).flow.regularPartSpacetime (D.ordConnected none) (D.nontrivial none)
      (D.compatible none)).survivalTimes (y : (V).flow.regularPart) := by
  let j := SliceManifold.toSlice (F := (V).flow) (t := t.val) (n := 4) t.2
  have hjo := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := (V).flow) (t := t.val) t.2
    (by decide : (4 : ℕ) ≠ 0)
  let E := (Equiv.ofBijective j ⟨hjo.injective, D.surjective_round_toSlice hround e ht⟩
    ).toHomeomorphOfContinuousOpen hjo.continuous hjo.isOpenMap
  have hi : IsLengthSpace ((V).flow.Slice t) := D.isIntrinsic hf t
  obtain ⟨γ, hγ⟩ := hi.hasApproxMidpoints.exists_path_lipschitzWith (j x) (j y) zero_lt_one
  let π := projIcc (0 : ℝ) 1 zero_le_one
  let α := E.symm ∘ γ ∘ π
  have hK : LipschitzWith (Real.toNNReal (dist (j x) (j y) + 1)) (j ∘ α) := by
    have hfun : j ∘ α = γ ∘ π := funext fun v => E.apply_symm_apply _
    rw [hfun]
    simpa using hγ.comp (LipschitzWith.projIcc zero_le_one)
  have h0 : α 0 = x := by
    change E.symm (γ (projIcc 0 1 _ 0)) = x
    rw [projIcc_left, show γ ⟨0, _⟩ = E x from γ.source, E.symm_apply_apply]
  have h1 : α 1 = y := by
    change E.symm (γ (projIcc 0 1 _ 1)) = y
    rw [projIcc_right, show γ ⟨1, _⟩ = E y from γ.target, E.symm_apply_apply]
  rw [← h1]
  exact survives_at_end_of_path (D.ordConnected none) (D.nontrivial none) (D.compatible none)
    hround e (fun _ h => mem_Iic.mpr h.le)
    (fun z hz => D.isRegularPoint_of_positive_radius z hz
      (D.radius_pos_of_round_seed hround e z hz))
    α (E.symm.continuous.comp (γ.continuous.comp (LipschitzWith.projIcc zero_le_one).continuous))
    ht hs hK (h0.symm ▸ hx)

end BryantBlueprint.PhysicalSourceSlabs
