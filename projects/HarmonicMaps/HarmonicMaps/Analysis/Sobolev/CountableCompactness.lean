/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SobolevCompactnessBall
import DifferentialGeometry.Topology.Compactness.CountableSubsequence
import Mathlib.Analysis.LocallyConvex.WeakSpace
import HarmonicMaps.MeasureTheory.LocalLpLimits
import HarmonicMaps.MeasureTheory.AEGluing

/-!
# One Sobolev subsequence on countably many balls

The subsequence is chosen before the ball. Actual L² map classes, weak L²
gradient classes, and finite energy measures are diagonalized together. The
local limits retain the closed target and the nonnegative defect decomposition.
This does not identify a global measure or assert compatibility at boundaries.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

private theorem tendsto_toWeakSpace_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {v : X} :
    Tendsto (fun i => toWeakSpace ℝ X (u i)) atTop (𝓝 (toWeakSpace ℝ X v)) ↔
      ∀ F : X →L[ℝ] ℝ, Tendsto (fun i => F (u i)) atTop (𝓝 (F v)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto _
    (separatingDual_iff_injective.mp (inferInstance : SeparatingDual ℝ X))

private abbrev LimitState (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict Ω) ×
    (Fin n → WeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω))) ×
    FiniteMeasure (EuclideanSpace ℝ (Fin d))

private def limitState {Ω : Set E} {u : E → T}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (μ : FiniteMeasure E) :
    LimitState d n Ω :=
  ((MemLp.of_eval_piLp (fun a => (hu a).memLp)).toLp u,
    (fun a => toWeakSpace ℝ (Lp E 2 (volume.restrict Ω)) (gradLpOfWitness (hu a))), μ)

private theorem tendsto_limitState_iff {Ω : Set E}
    {us : ℕ → E → T} {v : E → T}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    {μs : ℕ → FiniteMeasure E} {μ : FiniteMeasure E} :
    Tendsto (fun i => limitState (hus i) (μs i)) atTop (𝓝 (limitState hv μ)) ↔
      Tendsto (fun i => eLpNorm (fun x => us i x - v x) 2 (volume.restrict Ω))
        atTop (𝓝 0) ∧
      (∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a))))) ∧ Tendsto μs atTop (𝓝 μ) := by
  have hLp := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) us
    (fun i => MemLp.of_eval_piLp (fun a => (hus i a).memLp)) v
    (MemLp.of_eval_piLp (fun a => (hv a).memLp))
  constructor
  · intro h
    refine ⟨hLp.mp ((continuous_fst.tendsto _).comp h), ?_,
      ((continuous_snd.comp continuous_snd).tendsto _).comp h⟩
    intro a
    apply tendsto_toWeakSpace_iff.mp
    exact (((continuous_apply a).comp (continuous_fst.comp continuous_snd)).tendsto _).comp h
  · rintro ⟨hm, hw, hμ⟩
    have hg : Tendsto
        (fun i a => toWeakSpace ℝ (Lp E 2 (volume.restrict Ω)) (gradLpOfWitness (hus i a)))
        atTop (𝓝 (fun a => toWeakSpace ℝ (Lp E 2 (volume.restrict Ω))
          (gradLpOfWitness (hv a)))) := by
      apply tendsto_pi_nhds.mpr
      intro a
      exact tendsto_toWeakSpace_iff.mpr (hw a)
    exact (hLp.mpr hm).prodMk_nhds (hg.prodMk_nhds hμ)

/-- One strictly increasing subsequence gives joint Sobolev and energy-measure
limits for a separate sequence on every ball in a countable family.
No compatibility between the different input sequences is asserted. -/
theorem exists_subsequence_energy_defect_countable_ball_families [NeZero d]
    {ι : Type*} [Countable ι]
    (b : ι → E) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    {us : ι → ℕ → E → T}
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => us j i x a) (Metric.ball (b j) (r j)))
    (A Λ : ι → ℝ)
    (hA : ∀ j i, (∫ x in Metric.ball (b j) (r j), ‖us j i x‖ ^ 2) ≤ A j)
    (hΛ : ∀ j i, (∫ x in Metric.ball (b j) (r j), weakEnergyDensity (hus j i) x) ≤ Λ j)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ j i, ∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), us j i x ∈ K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j,
      ∃ (v : E → T)
        (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)))
        (μ ν : FiniteMeasure E),
        MemLp v 2 (volume.restrict (Metric.ball (b j) (r j))) ∧
        Tendsto (fun i => eLpNorm (fun x => us j (s i) x - v x) 2
          (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), v x ∈ K) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball (b j) (r j))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (hus j (s i) a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        Tendsto (fun i => weakEnergyMeasure (hus j (s i))) atTop (𝓝 μ) ∧
        μ = weakEnergyMeasure hv + ν ∧ (μ : Measure E).real univ ≤ Λ j ∧
        μ (Metric.closedBall (b j) (r j))ᶜ = 0 := by
  let X (j : ι) := LimitState d n (Metric.ball (b j) (r j))
  let f (i : ℕ) (j : ι) : X j := limitState (hus j i) (weakEnergyMeasure (hus j i))
  have hcompact (j : ι) (s : ℕ → ℕ) (_hs : StrictMono s) :
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ x : X j,
        Tendsto (fun i => f (s (t i)) j) atTop (𝓝 x) := by
    obtain ⟨t, v, hv, μ, _, ht, _, hlim, _, _, hw, hμ, _, _, _⟩ :=
      exists_subsequence_energy_defect_ball (b j) (hr j) (fun i => hus j (s i))
        (fun i => hA j (s i)) (fun i => hΛ j (s i)) hK (fun i => himage j (s i))
    exact ⟨t, ht, limitState hv μ,
      (tendsto_limitState_iff (fun i => hus j (s (t i))) hv).mpr ⟨hlim, hw, hμ⟩⟩
  obtain ⟨s, hs, hdiag⟩ := exists_subseq_tendsto_of_countable_coordinatewise_subseq f hcompact
  refine ⟨s, hs, ?_⟩
  intro j
  obtain ⟨x, hx⟩ := hdiag j
  obtain ⟨t, v, hv, μ, ν, ht, hvm, hlim, _, hvK, hw, hμ, hν, hmass, hsupp⟩ :=
    exists_subsequence_energy_defect_ball (b j) (hr j) (fun i => hus j (s i))
      (fun i => hA j (s i)) (fun i => hΛ j (s i)) hK (fun i => himage j (s i))
  have hstate : Tendsto (fun i => f (s (t i)) j) atTop (𝓝 (limitState hv μ)) :=
    (tendsto_limitState_iff (fun i => hus j (s (t i))) hv).mpr ⟨hlim, hw, hμ⟩
  have heq : x = limitState hv μ := tendsto_nhds_unique (hx.comp ht.tendsto_atTop) hstate
  rw [heq] at hx
  obtain ⟨hL2, hweak, hmeasure⟩ := (tendsto_limitState_iff (fun i => hus j (s i)) hv).mp hx
  exact ⟨v, hv, μ, ν, hvm, hL2, hvK, hweak, hmeasure, hν, hmass, hsupp⟩

/-- One strictly increasing subsequence gives joint Sobolev and energy-measure
limits on every ball in a prescribed countable family. -/
theorem exists_subsequence_energy_defect_countable_balls [NeZero d]
    {ι : Type*} [Countable ι]
    (b : ι → E) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    {us : ℕ → E → T}
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => us i x a) (Metric.ball (b j) (r j)))
    (A Λ : ι → ℝ)
    (hA : ∀ j i, (∫ x in Metric.ball (b j) (r j), ‖us i x‖ ^ 2) ≤ A j)
    (hΛ : ∀ j i, (∫ x in Metric.ball (b j) (r j), weakEnergyDensity (hus j i) x) ≤ Λ j)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ j i, ∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), us i x ∈ K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j,
      ∃ (v : E → T)
        (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)))
        (μ ν : FiniteMeasure E),
        MemLp v 2 (volume.restrict (Metric.ball (b j) (r j))) ∧
        Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
          (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), v x ∈ K) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball (b j) (r j))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (hus j (s i) a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        Tendsto (fun i => weakEnergyMeasure (hus j (s i))) atTop (𝓝 μ) ∧
        μ = weakEnergyMeasure hv + ν ∧ (μ : Measure E).real univ ≤ Λ j ∧
        μ (Metric.closedBall (b j) (r j))ᶜ = 0 := by
  exact exists_subsequence_energy_defect_countable_ball_families
    b r hr (us := fun _ => us) hus A Λ hA hΛ hK himage

/-- On a countable ball cover, the common subsequence has one global map
representative with actual local Sobolev witnesses and local energy defects.
Each local input sequence need only eventually agree with the common raw sequence.
The finite limiting measures are retained separately on the balls. -/
theorem exists_subsequence_energy_defect_on_countable_cover_of_eventually_eq [NeZero d]
    {ι : Type*} [Countable ι]
    (b : ι → E) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hcover : ∀ x, ∃ j, x ∈ Metric.ball (b j) (r j))
    {us : ℕ → E → T} {vs : ι → ℕ → E → T}
    (hsame : ∀ j, vs j =ᶠ[atTop] us)
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => vs j i x a) (Metric.ball (b j) (r j)))
    (A Λ : ι → ℝ)
    (hA : ∀ j i, (∫ x in Metric.ball (b j) (r j), ‖vs j i x‖ ^ 2) ≤ A j)
    (hΛ : ∀ j i, (∫ x in Metric.ball (b j) (r j), weakEnergyDensity (hus j i) x) ≤ Λ j)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ j i, ∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), vs j i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T), StrictMono s ∧ (∀ᵐ x ∂volume, v x ∈ K) ∧ ∀ j,
      ∃ (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)))
        (μ ν : FiniteMeasure E),
        MemLp v 2 (volume.restrict (Metric.ball (b j) (r j))) ∧
        Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
          (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball (b j) (r j))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (hus j (s i) a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        Tendsto (fun i => weakEnergyMeasure (hus j (s i))) atTop (𝓝 μ) ∧
        μ = weakEnergyMeasure hv + ν ∧ (μ : Measure E).real univ ≤ Λ j ∧
        μ (Metric.closedBall (b j) (r j))ᶜ = 0 := by
  classical
  obtain ⟨s, hs, hall⟩ := exists_subsequence_energy_defect_countable_ball_families
    b r hr hus A Λ hA hΛ hK himage
  choose w hw μ ν hwm hL2v hwK hweak hmeasure hdefect hmass hsupp using hall
  have hL2 (j : ι) : Tendsto
      (fun i => eLpNorm (fun x => us (s i) x - w j x) 2
        (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) := by
    apply (hL2v j).congr'
    filter_upwards [(hsame j).comp_tendsto hs.tendsto_atTop] with i hi
    change vs j (s i) = us (s i) at hi
    rw [hi]
  have hcompat (i j : ι) : w i =ᵐ[volume.restrict
      (Metric.ball (b i) (r i) ∩ Metric.ball (b j) (r j))] w j :=
    ae_eq_on_inter_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (hL2 i) (hL2 j)
  obtain ⟨v, hv⟩ := exists_ae_eq_restrict_of_countable_cover
    (fun j => Metric.ball (b j) (r j)) (fun _ => measurableSet_ball) hcover w hcompat
  have hvK : ∀ᵐ x ∂volume, v x ∈ K := by
    have hU : (⋃ j, Metric.ball (b j) (r j)) = univ := iUnion_eq_univ_iff.mpr hcover
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hU]
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro j
    filter_upwards [hv j, hwK j] with x hx hKx
    rwa [hx]
  let hvg (j : ι) (a : Fin n) :
      MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)) :=
    (hw j a).congr ((hv j).symm.fun_comp (fun z : T => z a))
  refine ⟨s, v, hs, hvK, ?_⟩
  intro j
  have hgrad (a : Fin n) : gradLpOfWitness (hvg j a) = gradLpOfWitness (hw j a) := rfl
  have henergy : weakEnergyMeasure (hvg j) = weakEnergyMeasure (hw j) := rfl
  have heq (i : ℕ) :
      eLpNorm (fun x => us (s i) x - v x) 2 (volume.restrict (Metric.ball (b j) (r j))) =
        eLpNorm (fun x => us (s i) x - w j x) 2
          (volume.restrict (Metric.ball (b j) (r j))) :=
    eLpNorm_congr_ae ((hv j).mono fun x hx => by dsimp only; rw [hx])
  refine ⟨hvg j, μ j, ν j, MemLp.ae_eq (hv j).symm (hwm j), ?_, ?_,
    hmeasure j, ?_, hmass j, hsupp j⟩
  · simpa only [heq] using hL2 j
  · simpa only [hgrad] using hweak j
  · simpa only [henergy] using hdefect j

/-- On a countable ball cover, the common subsequence has one global map
representative with actual local Sobolev witnesses and local energy defects.
The finite limiting measures are retained separately on the balls. -/
theorem exists_subsequence_energy_defect_on_countable_cover [NeZero d]
    {ι : Type*} [Countable ι]
    (b : ι → E) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hcover : ∀ x, ∃ j, x ∈ Metric.ball (b j) (r j))
    {us : ℕ → E → T}
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => us i x a) (Metric.ball (b j) (r j)))
    (A Λ : ι → ℝ)
    (hA : ∀ j i, (∫ x in Metric.ball (b j) (r j), ‖us i x‖ ^ 2) ≤ A j)
    (hΛ : ∀ j i, (∫ x in Metric.ball (b j) (r j), weakEnergyDensity (hus j i) x) ≤ Λ j)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ j i, ∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T), StrictMono s ∧ (∀ᵐ x ∂volume, v x ∈ K) ∧ ∀ j,
      ∃ (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)))
        (μ ν : FiniteMeasure E),
        MemLp v 2 (volume.restrict (Metric.ball (b j) (r j))) ∧
        Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
          (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball (b j) (r j))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (hus j (s i) a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        Tendsto (fun i => weakEnergyMeasure (hus j (s i))) atTop (𝓝 μ) ∧
        μ = weakEnergyMeasure hv + ν ∧ (μ : Measure E).real univ ≤ Λ j ∧
        μ (Metric.closedBall (b j) (r j))ᶜ = 0 := by
  exact exists_subsequence_energy_defect_on_countable_cover_of_eventually_eq
    b r hr hcover (us := us) (vs := fun _ => us)
    (fun _ => Filter.EventuallyEq.refl _ _) hus A Λ hA hΛ hK himage

end DeGiorgi
