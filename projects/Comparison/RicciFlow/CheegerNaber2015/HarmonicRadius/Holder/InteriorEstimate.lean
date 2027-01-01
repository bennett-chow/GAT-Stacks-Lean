/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.WeakBlowup
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.SourceControl

/-! # Uniform first-jet Hölder estimates for bounded divergence-form right hand sides -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

/-- A family with uniformly bounded gradients and scalar divergence has
uniformly Hölder first derivatives below exponent one. The leading matrices
are symmetric, uniformly coercive and Lipschitz on a common neighborhood
of the compact support. -/
theorem exists_holder_fderiv_of_bounded_elliptic_divergence
    {a : ℕ → I → I → E → ℝ} {u : ℕ → E → ℝ} {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (hs : ∀ s, tsupport (u s) ⊆ S)
    (ha : ∀ s i j, ContDiffOn ℝ ∞ (a s i j) U) {L : ℝ≥0}
    (hL : ∀ s i j, LipschitzOnWith L (a s i j) U)
    {K B J P : ℝ} (hB : 0 ≤ B) (hA : ∀ s, ∀ x ∈ U, ∀ i j, |a s i j x| ≤ K)
    (hsymm : ∀ s, ∀ x ∈ U, ∀ i j, a s i j x = a s j i x)
    (he : ∀ s, ∀ x ∈ U, ∀ d : I → ℝ,
      ∑ i, d i ^ 2 ≤ B * (∑ i, ∑ j, a s i j x * d i * d j))
    (hJ : ∀ s x, ‖fderiv ℝ (u s) x‖ ≤ J)
    (hdiv : ∀ s, ∀ x ∈ U, |coordinateDiv (coordinateFlux (a s) (u s)) x| ≤ P)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) : ∃ C, ∀ s, HolderWith C α (fderiv ℝ (u s)) := by
  classical
  suffices hb : BddAbove (range fun s => holderSeminorm (fderiv ℝ (u s)) α) by
    obtain ⟨D, hD⟩ := hb
    refine ⟨Real.toNNReal D, fun s => holderWith_iff_dist_bound.mpr fun x y => ?_⟩
    obtain ⟨_, hc⟩ := exists_holder_fderiv_of_smooth_compact (hu s)
      (hS.of_isClosed_subset (isClosed_tsupport _) (hs s)) hα'.le
    exact (dist_le_holderSeminorm_mul hc x y).trans (mul_le_mul_of_nonneg_right
      ((hD (mem_range_self s)).trans (Real.le_coe_toNNReal _)) (Real.rpow_nonneg dist_nonneg _))
  by_contra hm
  obtain ⟨H⟩ := exists_firstJetNormalization hS hu hs hJ hα' hm
  obtain ⟨σ, w, hσ, hws, hwα, hnon, hconv⟩ := H.exists_nonaffine_limit hu hα
  let j t := H.index t
  let c := H.center
  have hc t : c t ∈ U := hSU (H.center_mem t)
  obtain ⟨τ, A, hτ, hpos, hmat⟩ := exists_positiveDefinite_matrix_subsequence
    (fun s i j' => a (j (σ s)) i j' (c (σ s))) hB
    (fun s => hA _ _ (hc (σ s))) (fun s => hsymm _ _ (hc (σ s)))
    (fun s => he _ _ (hc (σ s)))
  let ι := σ ∘ τ
  let z t := zoom (c (ι t)) (H.radius (ι t))
  let a' t (i k : I) := a (j (ι t)) i k ∘ z t
  let f t := H.function (ι t)
  have hfs t : ContDiff ℝ ∞ (f t) := contDiff_firstJetBlowup (hu _) _ _ _
  have hι : Tendsto ι atTop atTop := (hσ.comp hτ).tendsto_atTop
  have hz t : ContDiff ℝ ∞ (z t) := by unfold z zoom; fun_prop
  have hmap (K : Set E) (hK : IsCompact K) : ∀ᶠ t in atTop, MapsTo (z t) K U :=
    eventually_mapsTo_zoom_of_isCompact hU hS hSU (fun t => H.center_mem (ι t))
      (fun t => (H.radius_pos (ι t)).le) (H.radius_zero.comp hι) K hK.isBounded
  have hsm (K : Set E) (hK : IsCompact K) : ∀ᶠ t in atTop, ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧
      ∀ i k, ContDiffOn ℝ ∞ (a' t i k) V := by
    filter_upwards [hmap K hK] with t ht
    exact ⟨z t ⁻¹' U, hU.preimage (hz t).continuous, ht, fun i k =>
      (ha _ i k).comp (hz t).contDiffOn (mapsTo_preimage ..)⟩
  have hcoeff (i k : I) (K : Set E) (hK : IsCompact K) :
      TendstoUniformlyOn (fun t => a' t i k) (fun _ => A i k) atTop K :=
    tendstoUniformlyOn_comp_zoom (fun t => hL (j (ι t)) i k) (fun t => hc (ι t))
      (fun t => (H.radius_pos (ι t)).le) (H.radius_zero.comp hι) (hmat i k) hK.isBounded
      (hmap K hK)
  obtain ⟨C, hC⟩ := exists_bound_rescaled_divergence hU hu ha hL hJ hdiv
  have hforce (K : Set E) (hK : IsCompact K) : TendstoUniformlyOn
      (fun s => coordinateDiv (coordinateFlux (a' s) (f s))) (fun _ => 0) atTop K := by
    have hη := (H.source_zero.comp hι).mul_const C
    rw [zero_mul] at hη
    apply tendstoUniformlyOn_zero_of_vanishing_bound hη
    filter_upwards [hmap K hK] with t ht x hx using
      hC (j (ι t)) _ _ _ _ (H.radius_pos _) (H.factor_pos _) (ht hx)
  apply hnon
  intro x
  apply fderiv_eq_of_weak_constant_frame (modelBasis n) hpos hws _ hα' hwα
  intro φ hφ hφc
  have hh := integral_frozen_pairing_eq_zero hfs hws hsm hcoeff
    (fun K hK => (hconv K hK).seq_tendstoUniformlyOn τ hτ.tendsto_atTop) hforce φ hφ hφc
  apply Eq.trans _ hh
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hsym : A k i = A i k := by simpa using hpos.isHermitian.apply i k
  rw [hsym]
  unfold partialDeriv
  ring

end DifferentialGeometry.HarmonicRadius
