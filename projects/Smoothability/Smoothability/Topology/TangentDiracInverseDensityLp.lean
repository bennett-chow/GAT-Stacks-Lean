/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartDensityRegularity
public import Smoothability.Analysis.CompactCoefficientLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Uniform original inverse-density control on a genuine compact chart subset -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- One bound for the ACTUAL inverse density, chosen before any supported L2
input. Only the original density's continuity and positivity on the genuine
compact chart subset are used; no global boundedness is assumed. -/
theorem exists_originalDiracChartDensity_inv_L2_bound
    (a : M) (L : Set F) (hL : IsCompact L)
    (hLt : L ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let ν := (Module.finBasis ℝ F).addHaar
    let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : F → S, MemLp u 2 ν → (∀ y, y ∉ L → u y = 0) →
      MemLp (fun y => (δ y)⁻¹ • u y) 2 ν ∧
        eLpNorm (fun y => (δ y)⁻¹ • u y) 2 ν ≤ ENNReal.ofReal C * eLpNorm u 2 ν := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let ν := (Module.finBasis ℝ F).addHaar
  let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
  have hd : ContDiffOn ℝ ∞ δ L := s.contDiffOn_originalDiracChartDensity a L hLt
  have hn (y : F) (hy : y ∈ L) : δ y ≠ 0 := by
    apply ne_of_gt (chartVolumeDensity_pos (I := I) a _)
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target (interior_subset (hLt hy))
  let k : F → S →L[ℝ] S := L.indicator
    (fun y => (δ y)⁻¹ • ContinuousLinearMap.id ℝ S)
  have hki : ContinuousOn (fun y => (δ y)⁻¹ • ContinuousLinearMap.id ℝ S) L :=
    (hd.inv hn).continuousOn.smul continuousOn_const
  have hk : ContinuousOn k L := hki.congr (fun y hy => Set.indicator_of_mem hy _)
  have hk0 (y : F) (hy : y ∉ L) : k y = 0 := Set.indicator_of_notMem hy _
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hk
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hkb (y : F) : ‖k y‖ ≤ C := by
    by_cases hy : y ∈ L
    · exact (hB y hy).trans (le_max_left _ _)
    · rw [hk0 y hy, norm_zero]
      exact hC
  refine ⟨C, hC, fun u hu hs => ?_⟩
  have hmem := memLp_two_clm_apply_of_memLp_two_restrict
    ν Set.univ L hL (subset_univ _) k hk hk0 u
    (by simpa only [Measure.restrict_univ] using hu)
  have he : (fun y => k y (u y)) = (fun y => (δ y)⁻¹ • u y) := by
    funext y
    by_cases hy : y ∈ L
    · simp only [k, Set.indicator_of_mem hy, _root_.smul_apply,
        ContinuousLinearMap.id_apply]
    · simp only [hk0 y hy, zero_apply, hs y hy, smul_zero]
  have hbnd := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmem.aestronglyMeasurable
    (Eventually.of_forall fun y => ((k y).le_opNorm (u y)).trans
      (mul_le_mul_of_nonneg_right (hkb y) (norm_nonneg _))) 2
  rw [he] at hmem hbnd
  exact ⟨hmem, hbnd⟩

/-- Original inverse density preserves L2 convergence under one genuine compact
support bound. Support and L2 membership of approximants are needed only
eventually, matching the positive-radius supported graph endpoint. -/
theorem tendsto_originalDiracChartDensity_inv_smul
    (a : M) (L : Set F) (hL : IsCompact L)
    (hLt : L ⊆ interior (extChartAt I a).target)
    {ι : Type*} (l : Filter ι) (u : ι → F → S) (v : F → S) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let ν := (Module.finBasis ℝ F).addHaar
    let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    MemLp v 2 ν → (∀ y, y ∉ L → v y = 0) →
    (∀ᶠ i in l, MemLp (u i) 2 ν ∧ ∀ y, y ∉ L → u i y = 0) →
    Tendsto (fun i => eLpNorm (u i - v) 2 ν) l (𝓝 0) →
    Tendsto (fun i => eLpNorm (fun y => (δ y)⁻¹ • u i y - (δ y)⁻¹ • v y) 2 ν)
      l (𝓝 0) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let ν := (Module.finBasis ℝ F).addHaar
  let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
  change MemLp v 2 ν → (∀ y, y ∉ L → v y = 0) →
    (∀ᶠ i in l, MemLp (u i) 2 ν ∧ ∀ y, y ∉ L → u i y = 0) →
    Tendsto (fun i => eLpNorm (u i - v) 2 ν) l (𝓝 0) →
    Tendsto (fun i => eLpNorm (fun y => (δ y)⁻¹ • u i y - (δ y)⁻¹ • v y) 2 ν)
      l (𝓝 0)
  intro hv hvs hu ht
  obtain ⟨C, _, hC⟩ := s.exists_originalDiracChartDensity_inv_L2_bound a L hL hLt
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ht (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hu] with i hi
  have hs (y : F) (hy : y ∉ L) : (u i - v) y = 0 := by
    simp only [Pi.sub_apply, hi.2 y hy, hvs y hy, sub_self]
  have hb := (hC (u i - v) (hi.1.sub hv) hs).2
  simpa only [Pi.sub_apply, smul_sub] using hb

end Smoothability.TangentSpinLift
