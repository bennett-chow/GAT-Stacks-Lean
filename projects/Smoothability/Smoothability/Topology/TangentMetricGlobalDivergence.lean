/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentMetricLocalDivergence
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Zero total original divergence on a closed smooth manifold -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Finite original-chart localization proves zero total original metric
divergence for every smooth field on the original compact boundaryless manifold. -/
theorem integral_divergence_eq_zero_of_compact
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] (s : TangentSpinLift I M)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (Y y))) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (∫ x, divergence I Y x ∂riemannianVolume I M) = 0 := by
  classical
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun a : M => (chartAt H a).source) (fun a => (chartAt H a).open_source)
    (fun x _ => mem_iUnion_of_mem x (mem_chart_source H x))
  have hcover : (univ : Set M) ⊆ ⋃ a : t, (chartAt H a.val).source := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion_of_mem ⟨a, hat⟩ hxa
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun a : t => (chartAt H a.val).source) (fun a => (chartAt H a.val).open_source) hcover
  let Z : t → ∀ y : M, TangentSpace I y := fun a y => ρ a y • Y y
  have hZ (a : t) : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (Z a y)) := (ρ a).contMDiff.smul_section hY
  have hZi (a : t) : Integrable (divergence I (Z a)) (riemannianVolume I M) :=
    (contMDiff_divergence (I := I) (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) ((hZ a).of_le (by simp))).continuous.integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
  have hZint (a : t) : (∫ x, divergence I (Z a) x ∂riemannianVolume I M) = 0 := by
    apply s.integral_divergence_eq_zero_of_compact_chart_support a.val (Z a) (hZ a)
      (tsupport (ρ a)) (isClosed_tsupport _).isCompact
    · simpa only [extChartAt_source] using hρ a
    · intro x hx
      simp only [Z, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hsumY : (fun y => ∑ a : t, Z a y) = Y := by
    funext y
    have hr : ∑ a : t, ρ a y = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ y)
    change (∑ a : t, ρ a y • Y y) = Y y
    rw [← Finset.sum_smul, hr, one_smul]
  have hsumdiv (x : M) (u : Finset t) :
      divergence I (fun y => ∑ a ∈ u, Z a y) x = ∑ a ∈ u, divergence I (Z a) x := by
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change divergence I 0 x = 0
      exact divergence_zero (I := I) x
    | @insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
          (fun y => TotalSpace.mk' F y (∑ b ∈ u, Z b y)) x :=
        MDifferentiableAt.sum_section fun b _ => ((hZ b) x).mdifferentiableAt (by simp)
      have he := divergence_add I (Z a) (fun y => ∑ b ∈ u, Z b y) x
        (((hZ a) x).mdifferentiableAt (by simp)) hsum
      change divergence I (fun y => Z a y + ∑ b ∈ u, Z b y) x = _ at he
      rw [he, ih]
  change (∫ x, divergence I Y x ∂riemannianVolume I M) = 0
  calc
    (∫ x, divergence I Y x ∂riemannianVolume I M) =
        ∫ x, ∑ a : t, divergence I (Z a) x ∂riemannianVolume I M := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      rw [← hsumY]
      exact hsumdiv x Finset.univ
    _ = ∑ a : t, ∫ x, divergence I (Z a) x ∂riemannianVolume I M :=
      integral_finsetSum _ (fun a _ => hZi a)
    _ = 0 := Finset.sum_eq_zero fun a _ => hZint a

end Smoothability.TangentSpinLift
