/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureCompactness
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureDefect
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.UnitBall
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakLimit
import DifferentialGeometry.Analysis.Integration.LpNorm

/-!
# Joint Sobolev and energy-measure compactness on a ball

Actual H¹ maps with bounds on their L² norms and Dirichlet energies admit a
subsequence converging strongly in L², almost everywhere, weakly in their
gradients, and weakly as energy measures with a nonnegative defect. A closed
target constraint passes to the limit. The limit is not assumed stationary.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(1), snapshot
`received-2026-10-23`. This is the fixed-unit-ball compactness step; compatible
extraction on expanding domains is a further obligation.
-/
open MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
local notation "B" => Metric.ball (0 : E) 1
local notation "mB" => volume.restrict B
variable {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

omit [NeZero d] in
/-- An actual strong L² map limit and bounded Dirichlet energy give genuine weak
derivatives after one common subsequence, on any domain. -/
theorem exists_subsequence_weakGradients_of_tendstoL2
    {Ω : Set E} {v : E → T}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hvm : MemLp v 2 (volume.restrict Ω)) {Λ : ℝ}
    (hΛ : ∀ i, (∫ x in Ω, weakEnergyDensity (hus i) x) ≤ Λ)
    (hlim : Tendsto (fun i => eLpNorm (fun x => us i x - v x) 2 (volume.restrict Ω))
      atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω), StrictMono s ∧
      ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (hus (s i) a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a)))) := by
  have hnorm (a : Fin n) (i : ℕ) : ‖gradLpOfWitness (hus i a)‖ ≤ Real.sqrt Λ := by
    have hgrad : eLpNorm (hus i a).weakGrad 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (Real.sqrt Λ) := by
      apply DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le
        (hus i a).weakGrad_memLp
      apply le_trans _ (hΛ i)
      apply integral_mono ((hus i a).weakGrad_memLp.norm.integrable_sq)
        (integrable_weakEnergyDensity (hus i))
      intro x
      rw [weakEnergyDensity_eq_sum_norm_weakGrad]
      exact Finset.single_le_sum (fun b _ => sq_nonneg ‖(hus i b).weakGrad x‖)
        (Finset.mem_univ a)
    rw [gradLpOfWitness, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgrad).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  have hcoord (a : Fin n) : Tendsto (fun i => eLpNorm (fun x => us i x a - v x a) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro i
    exact eLpNorm_mono_ae ((hus i a).memLp.sub (hvm.eval_piLp a)).aestronglyMeasurable
      (Eventually.of_forall fun x => PiLp.norm_apply_le (us i x - v x) a)
  obtain ⟨s, hv, hs, _, hw⟩ := exists_subseq_memW1pWitnesses_of_tendsto_L2_norm_bounded
    (fun a i x => us i x a) (fun a x => v x a) (fun a i => hus i a)
    (fun a => hvm.eval_piLp a) (fun _ => Real.sqrt Λ) hnorm hcoord
  refine ⟨s, hv, hs, ?_⟩
  intro a F
  have hF (w : Lp E 2 (volume.restrict Ω)) :
      F w = inner ℝ w ((InnerProductSpace.toDual ℝ (Lp E 2 (volume.restrict Ω))).symm F) := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simpa only [hF] using!
    hw a ((InnerProductSpace.toDual ℝ (Lp E 2 (volume.restrict Ω))).symm F)

/-- H¹ bounds on the unit ball produce an actual Sobolev limit, strong L² and
a.e. convergence, weak gradients, and preservation of a closed target. -/
theorem exists_subsequence_weakH1_unitBall
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) B)
    {A Λ : ℝ} (hA : ∀ i, (∫ x in B, ‖us i x‖ ^ 2) ≤ A)
    (hΛ : ∀ i, (∫ x in B, weakEnergyDensity (hus i) x) ≤ Λ)
    {K : Set T} (hK : IsClosed K) (himage : ∀ i, ∀ᵐ x ∂mB, us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T) (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) B),
      StrictMono s ∧ MemLp v 2 mB ∧
      Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2 mB) atTop (𝓝 0) ∧
      (∀ᵐ x ∂mB, Tendsto (fun i => us (s i) x) atTop (𝓝 (v x))) ∧
      (∀ᵐ x ∂mB, v x ∈ K) ∧
      ∀ a (F : Lp E 2 mB →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (hus (s i) a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a)))) := by
  have hum (i : ℕ) : MemLp (us i) 2 mB :=
    MemLp.of_eval_piLp (fun a => (hus i a).memLp)
  have hfun (a : Fin n) (i : ℕ) :
      eLpNorm (fun x => us i x a) 2 mB ≤ ENNReal.ofReal (Real.sqrt A) := by
    apply DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le
      (hus i a).memLp
    apply le_trans _ (hA i)
    apply integral_mono ((hus i a).memLp.norm.integrable_sq) ((hum i).norm.integrable_sq)
    intro x
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (us i x) a) 2
  have hgrad (a : Fin n) (i : ℕ) :
      eLpNorm (hus i a).weakGrad 2 mB ≤ ENNReal.ofReal (Real.sqrt Λ) := by
    apply DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le
      (hus i a).weakGrad_memLp
    apply le_trans _ (hΛ i)
    apply integral_mono ((hus i a).weakGrad_memLp.norm.integrable_sq)
      (integrable_weakEnergyDensity (hus i))
    intro x
    rw [weakEnergyDensity_eq_sum_norm_weakGrad]
    exact Finset.single_le_sum (fun b _ => sq_nonneg ‖(hus i b).weakGrad x‖)
      (Finset.mem_univ a)
  obtain ⟨s, v, hs, hvm, hlim, hae, hvK⟩ :=
    DifferentialGeometry.Analysis.Sobolev.rellich_kondrachov_W12_seq_unitBall_euclidean_closed_image
      us (fun a i => hus i a) (fun _ => max (Real.sqrt A) (Real.sqrt Λ))
      (fun a i => (hfun a i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (fun a i => (hgrad a i).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hK himage
  obtain ⟨t, hv, ht, hw⟩ := exists_subsequence_weakGradients_of_tendstoL2
    (fun i => hus (s i)) hvm (fun i => hΛ (s i)) hlim
  refine ⟨s ∘ t, v, hv, hs.comp ht, hvm, hlim.comp ht.tendsto_atTop, ?_, hvK, hw⟩
  filter_upwards [hae] with x hx
  exact hx.comp ht.tendsto_atTop

/-- A single subsequence carries the map, its weak gradient, the energy-measure
limit, and its nonnegative defect, while retaining the closed target constraint. -/
theorem exists_subsequence_energy_defect_unitBall
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) B)
    {A Λ : ℝ} (hA : ∀ i, (∫ x in B, ‖us i x‖ ^ 2) ≤ A)
    (hΛ : ∀ i, (∫ x in B, weakEnergyDensity (hus i) x) ≤ Λ)
    {K : Set T} (hK : IsClosed K) (himage : ∀ i, ∀ᵐ x ∂mB, us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T) (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) B)
      (μ ν : FiniteMeasure E),
      StrictMono s ∧ MemLp v 2 mB ∧
      Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2 mB) atTop (𝓝 0) ∧
      (∀ᵐ x ∂mB, Tendsto (fun i => us (s i) x) atTop (𝓝 (v x))) ∧
      (∀ᵐ x ∂mB, v x ∈ K) ∧
      (∀ a (F : Lp E 2 mB →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (hus (s i) a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a))))) ∧
      Tendsto (fun i => weakEnergyMeasure (hus (s i))) atTop (𝓝 μ) ∧
      μ = weakEnergyMeasure hv + ν ∧ (μ : Measure E).real univ ≤ Λ ∧
      μ (Metric.closedBall 0 1)ᶜ = 0 := by
  obtain ⟨s, v, hv, hs, hvm, hlim, hae, hvK, hw⟩ :=
    exists_subsequence_weakH1_unitBall hus hA hΛ hK himage
  obtain ⟨μ, hμΛ, hμsupp, t, ht, hμ⟩ := exists_subsequence_tendsto_weakEnergyMeasure
    (fun i => hus (s i)) Metric.isBounded_ball (fun i => hΛ (s i))
  have hw' (a : Fin n) (F : Lp E 2 mB →L[ℝ] ℝ) :
      Tendsto (fun i => F (gradLpOfWitness (hus ((s ∘ t) i) a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))) := (hw a F).comp ht.tendsto_atTop
  obtain ⟨ν, hν⟩ := exists_energy_defect_measure (fun i => hus ((s ∘ t) i)) hv hw' hμ
  refine ⟨s ∘ t, v, hv, μ, ν, hs.comp ht, hvm, hlim.comp ht.tendsto_atTop,
    ?_, hvK, hw', hμ, hν, hμΛ, ?_⟩
  · filter_upwards [hae] with x hx
    exact hx.comp ht.tendsto_atTop
  · simpa only [closure_ball (0 : E) (by norm_num : (1 : ℝ) ≠ 0)] using hμsupp
end DeGiorgi
