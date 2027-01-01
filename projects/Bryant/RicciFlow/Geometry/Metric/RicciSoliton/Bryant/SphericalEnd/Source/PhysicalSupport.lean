/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ClosedHeat
import RicciFlow.Bamler.MetricFlow.Support

/-! # Full support of every time slice in the given closed-flow presentation

Smooth separation of a point from the common support would produce heat
evolutions identically zero at every later time but initially one at that
point. Continuity at the initial face of the heat equation rules this out.
-/

open Set Filter MeasureTheory Bamler TopologicalSpace Manifold
open scoped Topology ContDiff Manifold
noncomputable section
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- The physical flow has full spatial support even at the initial time. -/
theorem ClosedFlowSource.sliceSupport_eq_univ (S : ClosedFlowSource.{u}) (a : Ico 0 S.endTime) :
    S.flow.sliceSupport a = univ := by
  apply eq_univ_of_forall
  intro z
  by_contra hz
  let x := (S.coords a).symm z
  let K := S.coords a ⁻¹' S.flow.sliceSupport a
  have hK : IsClosed K := (S.flow.isClosed_sliceSupport a).preimage (S.coords a).continuous
  have hx : x ∉ K := by simpa [x, K] using hz
  obtain ⟨φ, hzero, hone, hb⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I₄
    hK (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr hx)
  obtain ⟨b, hab, hbT⟩ := exists_between a.2.2
  let t : Ico 0 S.endTime := ⟨b, a.2.1.trans hab.le, hbT⟩
  have hI : Icc (a : ℝ) t ⊆ Ico (0 : ℝ) S.endTime := fun _ hr =>
    ⟨a.2.1.trans hr.1, hr.2.trans_lt t.2.2⟩
  let w := fun r : ℝ => kernelEvolutionIn S.coords a φ r x
  have hw := S.presentation.solves a t hab hI φ φ.contMDiff (HasCompactSupport.of_compactSpace _)
    (fun y => (hb y).1)
  have hc : ContinuousOn w (Icc (a : ℝ) t) :=
    hw.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr => ⟨hr, mem_univ _⟩
  have heq : EqOn w 0 (Ioc (a : ℝ) t) := by
    intro r hr
    have hmem := hI ⟨hr.1.le, hr.2⟩
    let v : Ico 0 S.endTime := ⟨r, hmem⟩
    dsimp only [w, kernelEvolutionIn]
    rw [dite_eq_left ⟨hmem, hr.1.le⟩]
    apply integral_eq_zero_of_ae
    have hfull := (S.flow.kernel a v hr.1.le (S.coords v x)).support_mem_ae
    rw [← S.flow.sliceSupport_eq_kernel_support a v hr.1 (S.coords v x)] at hfull
    filter_upwards [hfull] with y hy
    exact hzero (show (S.coords a).symm y ∈ K by simpa [K] using hy)
  have ha := heq.of_subset_closure hc continuousOn_const Ioc_subset_Icc_self
    (by rw [closure_Ioc (show (a : ℝ) ≠ t from hab.ne)])
    (left_mem_Icc.mpr hab.le)
  have hone' := hone (mem_singleton x)
  change w a = 0 at ha
  rw [show w a = φ x from kernelEvolutionIn_initial _ _ _ _] at ha
  exact one_ne_zero (hone'.symm.trans ha)

end BryantBlueprint
