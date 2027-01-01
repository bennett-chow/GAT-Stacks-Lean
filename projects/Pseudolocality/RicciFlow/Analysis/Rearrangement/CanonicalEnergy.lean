/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.Canonical
import RicciFlow.Analysis.Rearrangement.CappedInverseEnergy
import RicciFlow.Analysis.Rearrangement.DistributionDerivative

/-! # Exact regular-value energy formula for the canonical rearrangement -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal
namespace RicciFlow.Analysis.Rearrangement

/-- The exact distribution derivative gives the squared Euclidean surface
factor in the radial energy integrand. -/
theorem distributionRadius_energy_integrand {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) (u : X → ℝ) {s F' : ℝ}
    (hF : HasDerivAt (fun t => μ.real {x | t < u x}) F' s)
    (hpos : 0 < μ.real {x | s < u x}) (hne : F' ≠ 0) :
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
      (distributionRadius n μ u s ^ (n - 1) / (-deriv (distributionRadius n μ u) s)) =
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        distributionRadius n μ u s ^ (n - 1)) ^ 2 / (-F') := by
  rw [(hasDerivAt_distributionRadius hn μ u hF hpos).deriv]
  have hrpos : 0 < distributionRadius n μ u s :=
    Real.rpow_pos_of_pos (div_pos hpos (real_unitBall_volume_pos n)) _
  have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hω := (real_unitBall_volume_pos n).ne'
  have hp := pow_ne_zero (n - 1) hrpos.ne'
  field_simp

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Exact regular-value energy for the specified spherical rearrangement.
The geometric obligations are explicitly the decrease estimate and the negative
derivative of the actual source superlevel volume on regular values. -/
theorem integral_gradient_decreasingRearrangement {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hcpt : HasCompactSupport u)
    {M : ℝ} (hM : 0 ≤ M) {c : ℝ≥0} (hc : 0 < c)
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ distributionRadius n μ u a - distributionRadius n μ u b)
    (hlevels : ∀ s ∈ Ioo 0 M, ∃ x, s < u x)
    {N : Set ℝ} (hN : IsClosed N) (hN0 : volume N = 0)
    (hzero : 0 ∈ N) (hcap : M ∈ N) {F' : ℝ → ℝ}
    (hF : ∀ s ∈ Ioo 0 M \ N, HasDerivAt (fun t => μ.real {x | t < u x}) (F' s) s)
    (hneg : ∀ s ∈ Ioo 0 M \ N, F' s < 0) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (decreasingRearrangement n μ u M) x‖ ^ 2) =
      ∫ s in Ioo 0 M \ N,
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          distributionRadius n μ u s ^ (n - 1)) ^ 2 / (-F' s) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hr : AntitoneOn (distributionRadius n μ u) (Icc 0 M) :=
    (antitoneOn_distributionRadius μ n hcpt).mono Icc_subset_Ici_self
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 M) : 0 < μ.real {x | s < u x} :=
    real_superlevel_pos μ hu hcpt hs.1.le (hlevels s hs)
  have hrd (s : ℝ) (hs : s ∈ Ioo 0 M \ N) :=
    (hasDerivAt_distributionRadius hn μ u (hF s hs) (hpos s hs.1)).differentiableAt.hasDerivAt
  have hrneg (s : ℝ) (hs : s ∈ Ioo 0 M \ N) :=
    deriv_distributionRadius_neg hn μ u (hF s hs) (hpos s hs.1) (hneg s hs)
  have he := integral_radial_cappedInverse_energy
    (volume : Measure (EuclideanSpace ℝ (Fin n))) hM hc hr hgap hN hN0 hzero hcap
    hrd (fun s hs => (hrneg s hs).ne) (fun s hs =>
      distributionRadius_pos μ n hu hcpt hs.1.le (hlevels s hs))
  change (∫ x : EuclideanSpace ℝ (Fin n),
    ‖gradient (fun y => cappedAntitoneInverse (distributionRadius n μ u) M ‖y‖) x‖ ^ 2) = _
  rw [he]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (isOpen_Ioo.sdiff hN).measurableSet
  intro s hs
  exact distributionRadius_energy_integrand hn μ u (hF s hs) (hpos s hs.1) (hneg s hs).ne

/-- The regular-value energy formula is a finite integral; this is derived from
the actual compactly supported Lipschitz rearrangement and inverse substitution. -/
theorem integrableOn_decreasingRearrangement_energy {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hcpt : HasCompactSupport u)
    {M : ℝ} (hM : 0 ≤ M) {c : ℝ≥0} (hc : 0 < c)
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ distributionRadius n μ u a - distributionRadius n μ u b)
    (hlevels : ∀ s ∈ Ioo 0 M, ∃ x, s < u x)
    {G : Set ℝ} (hG : IsOpen G) (hGI : G ⊆ Ioo 0 M) {F' : ℝ → ℝ}
    (hF : ∀ s ∈ G, HasDerivAt (fun t => μ.real {x | t < u x}) (F' s) s)
    (hneg : ∀ s ∈ G, F' s < 0) :
    IntegrableOn (fun s =>
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        distributionRadius n μ u s ^ (n - 1)) ^ 2 / (-F' s)) G := by
  let : NeZero n := ⟨hn.ne'⟩
  have hr : AntitoneOn (distributionRadius n μ u) (Icc 0 M) :=
    (antitoneOn_distributionRadius μ n hcpt).mono Icc_subset_Ici_self
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 M) : 0 < μ.real {x | s < u x} :=
    real_superlevel_pos μ hu hcpt hs.1.le (hlevels s hs)
  have hrd (s : ℝ) (hs : s ∈ G) :=
    (hasDerivAt_distributionRadius hn μ u (hF s hs) (hpos s (hGI hs))).differentiableAt.hasDerivAt
  have hrneg (s : ℝ) (hs : s ∈ G) :=
    deriv_distributionRadius_neg hn μ u (hF s hs) (hpos s (hGI hs)) (hneg s hs)
  have hi := integrableOn_radius_energy (volume : Measure (EuclideanSpace ℝ (Fin n)))
    hM hc hr hgap hG hGI hrd (fun s hs => (hrneg s hs).ne)
    (fun s hs => distributionRadius_pos μ n hu hcpt (hGI hs).1.le (hlevels s (hGI hs)))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hi
  apply (hi.const_mul ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))).congr
  filter_upwards [ae_restrict_mem hG.measurableSet] with s hs
  exact distributionRadius_energy_integrand hn μ u (hF s hs) (hpos s (hGI hs)) (hneg s hs).ne

end RicciFlow.Analysis.Rearrangement
