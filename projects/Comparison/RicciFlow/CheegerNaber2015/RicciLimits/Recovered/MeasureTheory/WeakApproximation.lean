/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.Closeds
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakMovingRestriction

/-! Weak finite-measure convergence is unchanged by uniformly small measurable displacements
in a compact metric target. Source masses may vary or vanish. -/

noncomputable section
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped Topology
namespace MeasureTheory.FiniteMeasure

theorem tendsto_map_of_uniform_dist_on_compact
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (σ : ∀ n, FiniteMeasure (X n)) (e F : ∀ n, X n → A)
    (he : ∀ n, Measurable (e n)) (hF : ∀ n, Measurable (F n))
    {μ : FiniteMeasure A}
    (hμ : Tendsto (fun n => (σ n).map (e n)) atTop (𝓝 μ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ n x, dist (e n x) (F n x) ≤ δ n) :
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ) := by
  obtain ⟨C, hC⟩ := hμ.mass.bddAbove_range
  have hm (n : ℕ) : (σ n).mass ≤ C := by
    have hmass : ((σ n).map (e n)).mass = (σ n).mass := by
      simp only [mass, map_apply _ (he n) MeasurableSet.univ, preimage_univ]
    rw [← hmass]
    exact hC (mem_range_self n)
  apply tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hge (n : ℕ) : Integrable (fun x => g (e n x)) (σ n : Measure (X n)) :=
    (g.integrable ((σ n).map (e n) : Measure A)).comp_measurable (he n)
  have hgF (n : ℕ) : Integrable (fun x => g (F n x)) (σ n : Measure (X n)) :=
    (g.integrable ((σ n).map (F n) : Measure A)).comp_measurable (hF n)
  have hmap (n : ℕ) (f : X n → A) (hf : Measurable f) :
      (∫ z, g z ∂((σ n).map f : Measure A)) = ∫ x, g (f x) ∂(σ n : Measure (X n)) :=
    integral_map hf.aemeasurable g.continuous.measurable.aestronglyMeasurable
  have ht := tendsto_iff_forall_integral_tendsto.mp hμ g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε / (3 * ((C : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη
  filter_upwards [hδ.eventually_lt_const hr,
    Metric.tendsto_nhds.mp ht (ε / 3) (by positivity)] with n hn htn
  rw [hmap n (e n) (he n)] at htn
  rw [hmap n (F n) (hF n)]
  have hpoint (x : X n) : ‖g (F n x) - g (e n x)‖ ≤ η := by
    rw [← dist_eq_norm]
    exact (hgr (by rw [dist_comm]; exact (herr n x).trans_lt hn)).le
  have hbound : |(∫ x, g (F n x) ∂(σ n : Measure (X n))) -
      ∫ x, g (e n x) ∂(σ n : Measure (X n))| ≤ η * (C : ℝ) := by
    rw [← integral_sub (hgF n) (hge n)]
    have h := norm_integral_le_of_norm_le_const (μ := (σ n : Measure (X n)))
      (C := η) (ae_of_all _ hpoint)
    simp only [Real.norm_eq_abs, Measure.real, ← ennreal_mass, ENNReal.coe_toReal] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm n) hη.le)
  have hsmall : η * (C : ℝ) < ε / 3 := by
    have hpos : 0 < (C : ℝ) + 1 := by positivity
    dsimp only [η]
    field_simp
    nlinarith
  have htri := dist_triangle
    (∫ x, g (F n x) ∂(σ n : Measure (X n)))
    (∫ x, g (e n x) ∂(σ n : Measure (X n)))
    (∫ z, g z ∂(μ : Measure A))
  simp only [Real.dist_eq] at htri htn ⊢
  linarith
/-- The same measurable approximations converge on the compact limit subtype itself. -/
theorem tendsto_map_to_compact_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (σ : ∀ n, FiniteMeasure (X n)) (e : ∀ n, X n → A)
    (he : ∀ n, Measurable (e n)) (L : NonemptyCompacts A)
    (F : ∀ n, X n → L) (hF : ∀ n, Measurable (F n))
    {μ : FiniteMeasure A}
    (hμ : Tendsto (fun n => (σ n).map (e n)) atTop (𝓝 μ))
    (hsupp : (μ : Measure A).support ⊆ (L : Set A))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ n x, dist (e n x) (F n x : A) ≤ δ n) :
    Tendsto (fun n => (σ n).map (F n)) atTop
      (𝓝 (μ.comap (Subtype.val : L → A))) := by
  have hmap : (μ.comap (Subtype.val : L → A)).map Subtype.val = μ := by
    apply FiniteMeasure.toMeasure_injective
    simp only [toMeasure_map, toMeasure_comap]
    calc
      ((μ : Measure A).comap (Subtype.val : L → A)).map Subtype.val =
          (μ : Measure A).restrict (L : Set A) :=
        map_comap_subtype_coe (s := (L : Set A)) L.isCompact.measurableSet (μ : Measure A)
      _ = (μ : Measure A) := by
        apply Measure.restrict_eq_self_of_ae_mem
        rw [ae_iff]
        exact measure_mono_null (compl_subset_compl.mpr hsupp) Measure.measure_compl_support
  have h := tendsto_map_of_uniform_dist_on_compact σ e
    (fun n x => (F n x : A)) he (fun n => measurable_subtype_coe.comp (hF n)) hμ hδ herr
  have hemb := Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure
    (Subtype.val : L → A) L.isCompact.isClosed.isClosedEmbedding_subtypeVal
  apply hemb.tendsto_nhds_iff.mpr
  rw [hmap]
  apply h.congr
  intro n
  apply FiniteMeasure.toMeasure_injective
  simp only [toMeasure_map]
  exact (Measure.map_map measurable_subtype_coe (hF n)).symm
theorem tendsto_restrict_map_to_compact_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (σ : ∀ n, FiniteMeasure (X n)) (e : ∀ n, X n → A)
    (he : ∀ n, Isometry (e n)) (L : NonemptyCompacts A)
    (F : ∀ n, X n → L) (hF : ∀ n, Measurable (F n))
    (o : ∀ n, X n) (p : L)
    (hp : Tendsto (fun n => e n (o n)) atTop (𝓝 (p : A)))
    {μ : FiniteMeasure A}
    (hμ : Tendsto (fun n => (σ n).map (e n)) atTop (𝓝 μ))
    (hsupp : (μ : Measure A).support ⊆ (L : Set A))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ n x, dist (e n x) (F n x : A) ≤ δ n)
    (r : ℝ) (hsphere : (μ : Measure A) (sphere (p : A) r) = 0) :
    Tendsto (fun n => ((σ n).restrict (ball (o n) r)).map (F n)) atTop
      (𝓝 ((μ.restrict (ball (p : A) r)).comap (Subtype.val : L → A))) := by
  have ht : Tendsto (fun n => ((σ n).restrict (ball (o n) r)).map (e n)) atTop
      (𝓝 (μ.restrict (ball (p : A) r))) := by
    have hh := tendsto_restrict_ball_of_sphere_null hμ hp tendsto_const_nhds hsphere
    apply hh.congr
    intro n
    apply FiniteMeasure.toMeasure_injective
    simp only [toMeasure_map, restrict_measure_eq]
    rw [Measure.restrict_map (he n).continuous.measurable measurableSet_ball,
      (he n).preimage_ball]
  apply tendsto_map_to_compact_of_uniform_dist
    (fun n => (σ n).restrict (ball (o n) r)) e (fun n => (he n).continuous.measurable)
    L F hF ht ?_ hδ herr
  exact (Measure.support_mono Measure.restrict_le_self).trans hsupp
end MeasureTheory.FiniteMeasure
