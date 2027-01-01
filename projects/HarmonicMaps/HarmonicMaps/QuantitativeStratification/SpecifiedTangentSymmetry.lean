/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.SymmetricTangents

/-!
# Fixed-plane symmetry of the specified tangent pair

The first theorem uses the given radii and local weak-gradient/energy data.
The second unpacks the literal tangent pair and applies the first to its own
radii. Neither theorem chooses a new compactness subsequence or a replacement
pair. Only the representative of the specified almost-everywhere map class is
changed, simultaneously for all translations and positive dilations.

Source: Chow--Jiang--Naber, Chapter5 `t:main_classical_strat`, the common-plane
conclusion, and Chapter4 `t:stationary_tangents`. The geometric production of a
plane with the required decay at almost every stratum point is separate.
-/

section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi

/-- Vanishing fixed-plane tangential energy along the given actual blow-up
sequence makes the specified weak tangent map and its specified defect a
symmetric pair on that plane. No strong gradient convergence, limiting-map
stationarity, or compactness extraction is assumed or used. -/
theorem IsDomainStationary.isSymmetricPairOn_of_tangential_blowup_energy
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d) (hΩ : IsOpen Ω)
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
    IsSymmetricPairOn P v ν := by
  choose N hv htail hweak henergy using hlocal
  have hrad (j : ℕ) : ∀ᵐ x ∂volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)),
      weakDifferential (hv j) x x = 0 :=
    hstat.weakDifferential_radial_ae_eq_zero_of_blowup_limit hd hΩ.measurableSet
      b hρ hball (fun i => hr (i + N j))
      (hlim.comp (tendsto_add_atTop_nat (N j)))
      (by positivity) (htail j) (hv j) (hweak j)
  have hvdil (t : ℝ) (ht : 0 < t) : (fun x => v (t • x)) =ᵐ[volume] v :=
    comp_smul_ae_eq_of_locally_radial_eq_zero hv hrad ht
  have hμhom (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t : ℝ) (ht : 0 < t) :
      (∫ x, φ (t • x) ∂μ) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ :=
    hstat.integral_comp_smul_tangent_energy hd hΩ.measurableSet b hρ hball hr hlim
      (fun j => ⟨N j, htail j, fun ψ hψ => (henergy j ψ hψ).1⟩) hφ hφc ht
  have hνhom (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (t : ℝ) (ht : 0 < t) :
      (∫ x, φ (t • x) ∂ν) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂ν :=
    integral_comp_smul_energy_defect_of_radial_map hv hvdil hμhom
      (fun j ψ hψ => (henergy j ψ hψ).2) φ.continuous φ.hasCompactSupport ht
  have htranslate :=
    hstat.tangent_pair_translation_of_tangential_blowup_energy hΩ b hρ hball
      r hr hlim P htan
      (fun j => ⟨N j, hv j, htail j, hweak j, henergy j⟩)
  have hcover : (⋃ j : ℕ, ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)) =
      univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    refine ⟨j, ?_⟩
    simpa only [mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
  have hm : AEStronglyMeasurable v volume := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      ← hcover, aestronglyMeasurable_iUnion_iff]
    exact fun j => (MemLp.of_eval_piLp (fun a => (hv j a).memLp)).aestronglyMeasurable
  obtain ⟨w, hwv, _, hwtrans, hwdil⟩ :=
    MeasureTheory.exists_translation_dilation_invariant_representative
      hm.aemeasurable P
      (fun a ha => by simpa only [add_comm a] using (htranslate a ha).1)
      hvdil (K := univ) (Eventually.of_forall fun _ => mem_univ _)
  have hsym := isSymmetricPairOn_of_pointwise_and_measure_invariance P w ν hwdil
    (fun a ha x => by simpa only [add_comm a] using hwtrans a ha x)
    hνhom (fun a ha => (htranslate a ha).2.2)
  obtain ⟨hfin, w', hw'w, hrest⟩ := hsym
  exact ⟨hfin, w', hw'w.trans hwv, hrest⟩

/-- A plane with tangential-energy decay along every prescribed positive
shrinking sequence is a symmetry plane of every specified literal tangent pair.
The pair's defining sequence and both of its measures are retained. -/
theorem IsDomainStationary.isSymmetricPairOn_of_all_tangential_blowup_energy
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (b : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω)
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (htan : ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
      ∀ R : ℝ, 0 < R → Tendsto
        (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
          weakTangentialEnergyDensity
            (fun a => (hu a).compAddSmul b (hr i).ne') P x) atTop (𝓝 0))
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hpair : IsTangentPairAt u b v ν) : IsSymmetricPairOn P v ν := by
  obtain ⟨_, hνfin, r, hr, hlim, μ, _, hμfin, hlocal⟩ := hpair
  let := hνfin
  let := hμfin
  apply hstat.isSymmetricPairOn_of_tangential_blowup_energy hd hΩ b hρ hball
    r hr hlim P (htan r hr hlim) (μ := μ)
  intro j
  obtain ⟨N, hv, htail, _, hweak, henergy⟩ := hlocal j
  exact ⟨N, hv, htail, hweak, henergy⟩

end DeGiorgi
end

end
