/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentialEnergyLimits
import HarmonicMaps.Analysis.Sobolev.TangentPairs
import HarmonicMaps.Analysis.Sobolev.LowDimensionalTangentPairs
import HarmonicMaps.Analysis.Sobolev.HomogeneousTangentCompactness
import HarmonicMaps.Analysis.Sobolev.DirectionalWeakDerivative
import HarmonicMaps.Analysis.Sobolev.HomogeneousEnergyDefect
import HarmonicMaps.Analysis.Sobolev.LocalEnergyMeasures
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.QuantitativeStratification.EnergyMeasureSymmetry
import HarmonicMaps.QuantitativeStratification.BlowupSymmetry
import HarmonicMaps.QuantitativeStratification.PairSymmetry

/-!
# One symmetric tangent pair from actual blow-up energy

Fixed-plane energy vanishing gives translation invariance of one specified
pair. Homogeneous compactness and a joint representative retain that same
pair and subsequence. Arbitrarily accurate positive-rank symmetry supplies
the required shrinking scales, including the one-dimensional case.

Source: Chow--Jiang--Naber, Chapter4 `c:stationary:symmetric_tangent_from_plane_decay` and
Chapter5 `t:main_classical_strat` (the local reverse inclusion),
complete working book V111.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi

/-- Vanishing fixed-plane energy in actual stationary blow-ups forces translation
invariance of the specified weak tangent map, total measure and defect. The map
identity is almost everywhere for each fixed translation. -/
theorem IsDomainStationary.tangent_pair_translation_of_tangential_blowup_energy
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hΩ : IsOpen Ω)
    (b : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (htan : ∀ R : ℝ, 0 < R → Tendsto
      (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        weakTangentialEnergyDensity
          (fun a => (hu a).compAddSmul b (hr i).ne') P x) atTop (𝓝 0))
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hlocal : ∀ j : ℕ, ∃ (N : ℕ)
      (hv : ∀ a, MemW1pWitness 2 (fun x => v x a)
        (ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)))
      (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (i + N) • x) a)
        (ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))),
      (∀ a (F : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))) →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a))))) ∧
      ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
        tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1) →
        Tendsto (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1),
          weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
        (∫ x, φ x ∂μ) =
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν) :
    ∀ a ∈ P, (fun x => v (x + a)) =ᵐ[volume] v ∧
      Measure.map (fun x => x - a) μ = μ ∧ Measure.map (fun x => x - a) ν = ν := by
  choose N hv htail hweak henergy using hlocal
  have htests (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :=
    tendsto_canonical_blowup_energy_tests_of_local_tangent_tests hu hΩ.measurableSet
      b hρ hball r hr hlim μ
      (fun j => ⟨N j, htail j, fun ψ hψ => (henergy j ψ hψ).1⟩) φ
  have hexhaust (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
      ∀ᶠ i in atTop, K ⊆ (fun x => b + r i • x) ⁻¹' Ω := by
    obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
    have hsmall : ∀ᶠ i in atTop, r i * (R + 1) ≤ ρ := by
      have hh : Tendsto (fun i => r i * (R + 1)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hlim.mul_const (R + 1)
      exact ((tendsto_order.mp hh).2 ρ hρ).mono fun _ hi => hi.le
    filter_upwards [hsmall] with i hi
    apply Subset.trans _ (ball_subset_blowup_domain b hball (hr i) hi)
    intro x hx
    simpa only [mem_ball, dist_zero_right] using
      (hbound x hx).trans_lt (lt_add_one R)
  intro a ha
  have hmap : (fun x => v (x + a)) =ᵐ[volume] v := by
    apply comp_add_ae_eq_of_locally_directional_eq_zero hv a
    intro j
    apply weakDifferential_ae_eq_zero_of_tendsto_tangential_energy
      (htail j) (hv j) (hweak j) P _ ha
    exact tendsto_tangential_blowup_energy_of_local_witnesses hu b hρ hball
      r hr hlim ((j : ℝ) + 1) (N j) (htail j) P (htan _ (by positivity))
  have hmtests (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
      (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ :=
    energyMeasure_limit_translation_invariance_of_exhausting_sources
      (fun i j => (hu j).compAddSmul b (hr i).ne')
      (fun i => hstat.compAddSmul b (hr i).ne')
      (fun _ => hΩ.preimage (by fun_prop)) hexhaust htests P htan hφ hφc a ha
  refine ⟨hmap, ?_, ?_⟩
  · exact energyMeasure_limit_map_sub_eq_self_of_exhausting_sources
      (fun i j => (hu j).compAddSmul b (hr i).ne')
      (fun i => hstat.compAddSmul b (hr i).ne')
      (fun _ => hΩ.preimage (by fun_prop)) hexhaust htests P htan a ha
  · change Measure.map (Homeomorph.subRight a) ν = ν
    let : (Measure.map (Homeomorph.subRight a) ν).Regular :=
      Measure.Regular.map (Homeomorph.subRight a)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    rw [(Homeomorph.subRight a).isClosedEmbedding.integral_map]
    apply integral_energyDefect_translate_of_totalEnergy_invariant hv a
      (by simpa only [add_comm a] using hmap) hmtests
      (fun j ψ hψ => (henergy j ψ hψ).2) φ.continuous φ.hasCompactSupport

end DeGiorgi

end


open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section

namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Actual stationary blow-ups with vanishing energy along one fixed plane have
one tangent pair with simultaneous pointwise map symmetries and homogeneous,
translation-invariant total energy and defect measures. All local convergence
and decomposition data belong to that same pair and subsequence. -/
theorem IsDomainStationary.exists_symmetric_tangent_energy_pair
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : IsOpen Ω) (b : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    (P : Submodule ℝ E)
    (htan : ∀ R : ℝ, 0 < R → Tendsto
      (fun i => ∫ x in Metric.ball (0 : E) R,
        weakTangentialEnergyDensity
          (fun a => (hu a).compAddSmul b (hr i).ne') P x) atTop (𝓝 0))
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (s : ℕ → ℕ) (w : E → T) (μ ν : Measure E),
      StrictMono s ∧ (∀ x, w x ∈ K) ∧
      (∀ t : ℝ, 0 < t → ∀ x, w (t • x) = w x) ∧
      (∀ a ∈ P, ∀ x, w (x + a) = w x) ∧
      μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧ ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (∀ φ : C_c(E, ℝ), ∀ t : ℝ, 0 < t →
        (∫ x, φ (t • x) ∂μ) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ) ∧
      (∀ φ : C_c(E, ℝ), ∀ t : ℝ, 0 < t →
        (∫ x, φ (t • x) ∂ν) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂ν) ∧
      (∀ a ∈ P, Measure.map (fun x => x - a) μ = μ ∧
        Measure.map (fun x => x - a) ν = ν) ∧
      ∀ j : ℕ, ∃ (N : ℕ)
        (hw : ∀ a, MemW1pWitness 2 (fun x => w x a) (Metric.ball 0 ((j : ℝ) + 1)))
        (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (s (i + N)) • x) a)
          (Metric.ball 0 ((j : ℝ) + 1))),
        MemLp w 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) ∧
        Tendsto (fun i => eLpNorm (fun x => u (b + r (s i) • x) - w x) 2
          (volume.restrict (Metric.ball 0 ((j : ℝ) + 1)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
            (𝓝 (F (gradLpOfWitness (hw a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
          Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity hw x * φ x) + ∫ x, φ x ∂ν := by
  obtain ⟨s, v, μ, ν, hs, hvK, hvscale, hmreg, hmfin, hnreg, hnfin,
      hμhom, hνhom, hlocal⟩ :=
    h.exists_homogeneous_tangent_energy_pair hd hΩ.measurableSet b hρ hball
      r hr hlim hK hKb himage
  let := hmfin
  let := hnfin
  choose N hv htail hmv hL2 hweak henergy using hlocal
  have htansub (R : ℝ) (hR : 0 < R) : Tendsto
      (fun i => ∫ x in Metric.ball (0 : E) R,
        weakTangentialEnergyDensity
          (fun a => (hu a).compAddSmul b (hr (s i)).ne') P x) atTop (𝓝 0) :=
    (htan R hR).comp hs.tendsto_atTop
  have htranslate : ∀ a ∈ P, (fun x => v (x + a)) =ᵐ[volume] v ∧
      Measure.map (fun x => x - a) μ = μ ∧ Measure.map (fun x => x - a) ν = ν :=
    h.tangent_pair_translation_of_tangential_blowup_energy hΩ b hρ hball
      (fun i => r (s i)) (fun i => hr (s i)) (hlim.comp hs.tendsto_atTop) P htansub
      (fun j => ⟨N j, hv j, htail j, hweak j, henergy j⟩)
  have hcover : (⋃ j : ℕ, Metric.ball (0 : E) ((j : ℝ) + 1)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    refine ⟨j, ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
  have hm : AEStronglyMeasurable v volume := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcover,
      aestronglyMeasurable_iUnion_iff]
    exact fun j => (hmv j).aestronglyMeasurable
  obtain ⟨w, hwv, hwK, hwtrans, hwscale⟩ :=
    MeasureTheory.exists_translation_dilation_invariant_representative hm.aemeasurable P
      (fun a ha => by simpa only [add_comm a] using (htranslate a ha).1)
      (fun t ht => Eventually.of_forall (hvscale t ht)) (Eventually.of_forall hvK)
  refine ⟨s, w, μ, ν, hs, hwK, hwscale, ?_, hmreg, hmfin, hnreg, hnfin,
    hμhom, hνhom, ?_, ?_⟩
  · intro a ha x
    simpa only [add_comm a] using hwtrans a ha x
  · intro a ha
    exact (htranslate a ha).2
  · intro j
    have he : v =ᵐ[volume.restrict (Metric.ball 0 ((j : ℝ) + 1))] w :=
      hwv.symm.filter_mono (ae_mono Measure.restrict_le_self)
    let hw (a : Fin n) : MemW1pWitness 2 (fun x => w x a)
        (Metric.ball 0 ((j : ℝ) + 1)) :=
      (hv j a).congr (he.mono fun _ hx => congrArg (fun y => y a) hx)
    refine ⟨N j, hw, htail j, MemLp.of_eval_piLp (fun a => (hw a).memLp), ?_, ?_, ?_⟩
    · apply (hL2 j).congr'
      apply Eventually.of_forall
      intro i
      apply eLpNorm_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    · exact hweak j
    · exact henergy j

end DeGiorgi

end


open MeasureTheory Filter Set Metric
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Arbitrarily accurate positive-rank symmetry at some scales below one gives
an actual symmetric tangent pair. The construction uses shrinking diagonal
scales even when the original good scales do not shrink. -/
theorem IsDomainStationary.exists_symmetric_tangent_pair_of_arbitrarily_symmetric_scales
    {u : E → T} {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : IsOpen Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : ball b ρ ⊆ Ω)
    {q : ℕ} (hq : 0 < q)
    (hgood : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      IsQuantitativelySymmetric hu q ε b t)
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (v : E → T) (ν : Measure E), (∀ x, v x ∈ K) ∧
      IsTangentPairAt u b v ν ∧ IsSymmetricPair q v ν := by
  obtain ⟨r, hr, hlim, P, hdim, htan⟩ :=
    h.exists_blowup_tangential_zero_of_arbitrarily_symmetric_scales
      hΩ.measurableSet b hρ hball hgood
  by_cases hd : 2 ≤ d
  · obtain ⟨s, v, μ, ν, hs, hvK, hvdil, hvtrans, hmreg, hmfin, hnreg, hnfin,
        hμhom, hνhom, htrans, hlocal⟩ :=
      h.exists_symmetric_tangent_energy_pair hd hΩ b hρ hball r hr hlim
        P htan hK hKb himage
    let := hnfin
    refine ⟨v, ν, hvK, ?_, P, hdim, ?_⟩
    · apply isTangentPairAt_of_strong_local_limits b (fun i => r (s i))
        (fun i => hr (s i)) (hlim.comp hs.tendsto_atTop) μ ν hmreg hmfin hnreg hnfin
      intro j
      obtain ⟨N, hv, htail, _, hL2, hweak, henergy⟩ := hlocal j
      exact ⟨N, hv, htail, hL2, hweak, henergy⟩
    · exact isSymmetricPairOn_of_pointwise_and_measure_invariance P v ν
        hvdil hvtrans hνhom (fun a ha => (htrans a ha).2)
  · have hqd := P.finrank_le
    rw [finrank_euclideanSpace_fin, hdim] at hqd
    have hd1 : d = 1 := by omega
    subst d
    obtain ⟨s, c, μ, ν, hs, hcK, hμ, hν, hmreg, hmfin, hnreg, hnfin, hlocal⟩ :=
      h.exists_constant_tangent_energy_pair_of_dimension_one hΩ.measurableSet b
        hρ hball r hr hlim hK hKb himage
    let := hnfin
    refine ⟨fun _ => c, ν, fun _ => hcK, ?_, P, hdim, ?_⟩
    · apply isTangentPairAt_of_strong_local_limits b (fun i => r (s i))
        (fun i => hr (s i)) (hlim.comp hs.tendsto_atTop) μ ν hmreg hmfin hnreg hnfin
      intro j
      obtain ⟨N, hc, htail, _, hL2, hweak, henergy⟩ := hlocal j
      exact ⟨N, hc, htail, hL2, hweak, henergy⟩
    · apply isSymmetricPairOn_of_pointwise_and_measure_invariance P (fun _ => c) ν
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      · intro φ t ht
        simp only [hν, integral_zero_measure, mul_zero]
      · intro a ha
        simp only [hν, Measure.map_zero]

end DeGiorgi

end
