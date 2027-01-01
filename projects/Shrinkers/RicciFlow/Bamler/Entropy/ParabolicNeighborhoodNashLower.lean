/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.ParabolicBallLower

/-! # Original-anchor Nash bounds on general parabolic neighborhoods -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Entropy

/-- A uniform entropy loss chosen from the original anchor and physical extents. -/
def parabolicNeighborhoodNashLowerBudget
    (n : ℕ) (Y τ₀ : ℝ) (A Tm Tp : ℝ≥0) (η : ℝ) : ℝ :=
  nashTransportLowerBudget n (-(n : ℝ) / 2)
    (Y + (n : ℝ) / 2 * Real.log
      (max 1 (((Tm : ℝ) + η ^ 2 / 2) / τ₀) *
        (1 + 2 * ((Tm : ℝ) + η ^ 2 / 2) / η ^ 2)))
    (Real.toNNReal ((A : ℝ) / Real.sqrt (η ^ 2 / 2)))
    (Real.toNNReal (((Tm : ℝ) + Tp) / (η ^ 2 / 2)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The original Nash anchor controls every sufficiently small local scale
throughout the same general parabolic neighborhood, with its original past margin. -/
theorem pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b Y τ₀ η ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (o z : M × ℝ) (A Tm Tp : ℝ≥0) (hτ₀ : 0 < τ₀) (hη : 0 < η)
    (hanchor : a ≤ o.2 - τ₀) (hpast : a ≤ o.2 - (Tm : ℝ) - η ^ 2)
    (hz : z ∈ kernelParabolicNeighborhood hK o A Tm Tp)
    (hρ : ρ ∈ Ioc (0 : ℝ) (η / 2))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - τ₀) o.2 o.1) :
    -parabolicNeighborhoodNashLowerBudget (Module.finrank ℝ E) Y τ₀ A Tm Tp η ≤
      pointedNashEntropy S.base.metric K (z.2 - ρ ^ 2) z.2 z.1 := by
  let n : ℝ := Module.finrank ℝ E
  let r := o.2 - (Tm : ℝ)
  let s := r - η ^ 2 / 2
  let τ₂ := (Tm : ℝ) + η ^ 2 / 2
  let Φ := max 1 (τ₂ / τ₀) * (1 + 2 * τ₂ / η ^ 2)
  let Y' := Y + n / 2 * Real.log Φ
  let D := Real.toNNReal ((A : ℝ) / Real.sqrt (η ^ 2 / 2))
  let L := Real.toNNReal (((Tm : ℝ) + Tp) / (η ^ 2 / 2))
  have hn : 0 < Module.finrank ℝ E := NeZero.pos _
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hgap0 : 0 < η ^ 2 / 2 := half_pos hη2
  have hτ₂ : 0 < τ₂ := add_pos_of_nonneg_of_pos Tm.coe_nonneg hgap0
  obtain ⟨hbase, hob, hzt, hzb, hzup, hW⟩ := hz
  change r ≤ z.2 at hzt
  have has : a ≤ s := by dsimp only [s, r]; linarith only [hpast, hη2]
  have hsr : s < r := sub_lt_self _ hgap0
  have hro : r ≤ o.2 := sub_le_self _ Tm.coe_nonneg
  have hgap : r - s = η ^ 2 / 2 := by dsimp only [s]; ring
  have hotau : o.2 - τ₂ = s := by dsimp only [τ₂, s, r]; ring
  have hscalar (x : M) : -n / η ^ 2 ≤ metricScalarAt (S.base.metric s) x := by
    have hstart : o.2 - (Tm : ℝ) - η ^ 2 < s := by
      dsimp only [s, r]; linarith only [hη2]
    have hh := scalar_curvature_ge_neg_dim_div_two_time_of_complete S hS hstart
      (fun t (ht : t ∈ Icc (o.2 - (Tm : ℝ) - η ^ 2) s) =>
        hcarrier ⟨hpast.trans ht.1, ht.2.trans ((hsr.le.trans hro).trans hob)⟩)
      (fun t (ht : t ∈ Ioo (o.2 - (Tm : ℝ) - η ^ 2) s) =>
        hflow ⟨hpast.trans_lt ht.1, ht.2.trans_le ((hsr.le.trans hro).trans hob)⟩)
      (fun t _ => RiemannianMetricComplete.of_compact (S.base.metric t)) x
    change -n / (2 * (s - (o.2 - (Tm : ℝ) - η ^ 2))) ≤ _ at hh
    rwa [show 2 * (s - (o.2 - (Tm : ℝ) - η ^ 2)) = η ^ 2 by
      dsimp only [s, r]; ring] at hh
  have hflowo : Ioo a o.2 ⊆ J.regular := (Ioo_subset_Ioo le_rfl hob).trans hflow
  have hcarriero : Icc a o.2 ⊆ J.carrier := (Icc_subset_Icc le_rfl hob).trans hcarrier
  have hΦ : 1 ≤ Φ := by
    have hright : 1 ≤ 1 + 2 * τ₂ / η ^ 2 := le_add_of_nonneg_right (by positivity)
    exact one_mul (1 : ℝ) ▸ mul_le_mul (le_max_left 1 (τ₂ / τ₀)) hright
      zero_le_one (zero_lt_one.trans_le (le_max_left _ _)).le
  have hlog0 : 0 ≤ Real.log Φ := Real.log_nonneg hΦ
  have hcentral : -Y' ≤ pointedNashEntropy S.base.metric K s o.2 o.1 := by
    by_cases hsmall : τ₂ ≤ τ₀
    · have hbound := pointedNashEntropy_ge_of_reference_le S hS hK hg hob
        hflowo hcarriero hn hanchor
        (show o.2 - τ₀ ≤ s from by rw [← hotau]; exact sub_le_sub_left hsmall o.2)
        (hsr.trans_le hro) o.1 hN
      dsimp only [Y']
      have hloss : 0 ≤ n / 2 * Real.log Φ := mul_nonneg (half_pos hnpos).le hlog0
      linarith only [hbound, hloss]
    · have hτ₀₂ : τ₀ ≤ τ₂ := (lt_of_not_ge hsmall).le
      have hadmit : τ₂ ≤ o.2 - a := by rw [← hotau] at has; linarith only [has]
      have htwo := pointedNashEntropy_two_scale S hS hK hg hob hflowo hcarriero
        hn hτ₀ hτ₀₂ hadmit o.1 (fun x => by rw [hotau]; exact hscalar x)
      have he : τ₂ / τ₀ * (1 - (2 * (-n / η ^ 2) / n) * (τ₂ - τ₀)) =
          τ₂ / τ₀ * (1 + 2 * (τ₂ - τ₀) / η ^ 2) := by
        field_simp [hnpos.ne', hη2.ne', hτ₀.ne']
        ring
      change 0 < τ₂ / τ₀ * (1 - (2 * (-n / η ^ 2) / n) * (τ₂ - τ₀)) ∧ _ at htwo
      rw [he] at htwo
      have harg : τ₂ / τ₀ * (1 + 2 * (τ₂ - τ₀) / η ^ 2) ≤ Φ := by
        apply mul_le_mul (le_max_right 1 (τ₂ / τ₀))
        · apply add_le_add (le_refl 1)
          apply div_le_div_of_nonneg_right _ hη2.le
          exact mul_le_mul_of_nonneg_left (sub_le_self _ hτ₀.le) (by norm_num)
        · positivity
        · exact (zero_lt_one.trans_le (le_max_left _ _)).le
      have hlogs := Real.log_le_log htwo.1 harg
      have hloss := mul_le_mul_of_nonneg_left hlogs (half_pos hnpos).le
      have hbound := htwo.2.1
      rw [hotau] at hbound
      dsimp only [Y']
      change pointedNashEntropy S.base.metric K (o.2 - τ₀) o.2 o.1 -
        n / 2 * Real.log _ ≤ pointedNashEntropy S.base.metric K s o.2 o.1 at hbound
      linarith only [hbound, hN, hloss]
  have hRs (x : M) : (-n / 2) / (r - s) ≤ metricScalarAt (S.base.metric s) x := by
    rw [hgap, div_div_eq_mul_div]
    convert hscalar x using 1
    field_simp
  have hD : (D : ℝ) = (A : ℝ) / Real.sqrt (η ^ 2 / 2) :=
    Real.coe_toNNReal _ (div_nonneg A.coe_nonneg (Real.sqrt_nonneg _))
  have hL : (L : ℝ) = ((Tm : ℝ) + Tp) / (η ^ 2 / 2) :=
    Real.coe_toNNReal _ (div_nonneg (add_nonneg Tm.coe_nonneg Tp.coe_nonneg) hgap0.le)
  have htime : z.2 - r ≤ (L : ℝ) * (r - s) := by
    rw [hL, hgap, div_mul_cancel₀ _ hgap0.ne']
    dsimp only [r]
    linarith only [hzup]
  have hdist : (A : ℝ) = (D : ℝ) * Real.sqrt (r - s) := by
    rw [hD, hgap, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hgap0).ne']
  have htransport := pointedNashEntropy_ge_of_wassersteinOne_le (-n / 2) Y' D L
    S hS hK hg hflow hcarrier has hsr hro hzt hob hzb hn o.1 z.1 hRs htime
    (hW.le.trans_eq hdist) hcentral
  have hstarget : s ≤ z.2 - ρ ^ 2 := by
    have hsquare : ρ ^ 2 ≤ η ^ 2 / 4 := by
      nlinarith only [hρ.1, hρ.2, hη, sq_nonneg (ρ - η / 2)]
    dsimp only [s]
    linarith only [hzt, hsquare, hη2]
  exact pointedNashEntropy_ge_of_reference_le S hS hK hg hzb
    ((Ioo_subset_Ioo le_rfl hzb).trans hflow)
    ((Icc_subset_Icc le_rfl hzb).trans hcarrier) hn has hstarget
    (sub_lt_self _ (sq_pos_of_pos hρ.1)) z.1 htransport

end RicciFlow.Bamler.Entropy
