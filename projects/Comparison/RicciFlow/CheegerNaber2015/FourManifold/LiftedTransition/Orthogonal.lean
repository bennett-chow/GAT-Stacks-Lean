/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.AffineJet
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.MarkedOverlap

/-! A radial mark removes affine translation from the limiting coordinate change. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)

private theorem affine_offset_zero {p c : V} (A : V ≃ₗᵢ[ℝ] V)
    (hp : ‖A p + c‖ = ‖p‖) (hn : ‖A (-p) + c‖ = ‖-p‖) : c = 0 := by
  have hneg : ‖A p - c‖ = ‖p‖ := by
    rw [map_neg,norm_neg,show -A p+c = -(A p-c) by abel] at hn
    simpa only [norm_neg] using hn
  have h := parallelogram_law_with_norm ℝ (A p) c
  rw [hp,hneg,A.norm_map] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg c]

/-- Vanishing Cartesian strain on a bounded connected open domain gives one orthogonal
map for a subsequence and for every inner compact set at once. Radial marking at antipodal
points eliminates the translation of the limiting affine map. -/
theorem exists_orthogonal_limit_of_lifted_jets {S : Set V} {p : V} {R : ℝ}
    (hS : IsOpen S) (hc : IsPreconnected S) (hp : p ∈ S) (hn : -p ∈ S)
    (hR : 0 ≤ R) (hbound : ∀ x ∈ S, ‖x‖ ≤ R)
    (F : ℕ → V → V) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hpos : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ 1)
    (hs : ∀ i, ContDiffOn ℝ ∞ (F i) S)
    (hrad : ∀ i x, x ∈ S → |‖F i x‖ - ‖x‖| ≤ 2 * δ i)
    (hD : ∀ i v, ‖fderiv ℝ (F i) p v‖ ≤ 2 * ‖v‖)
    (hsq : ∀ i v, |‖fderiv ℝ (F i) p v‖ ^ 2 - ‖v‖ ^ 2| ≤ 5 * δ i * ‖v‖ ^ 2)
    (hDD : ∀ i x, x ∈ S → ‖fderiv ℝ (fderiv ℝ (F i)) x‖ ≤ 54 * δ i) :
    ∃ (σ : ℕ → ℕ) (A : V ≃ₗᵢ[ℝ] V), StrictMono σ ∧ ∀ K : Set V, IsCompact K → K ⊆ S →
      TendstoUniformlyOn (fun i => F (σ i)) A atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (F (σ i))) (fun _ => A.toContinuousLinearEquiv
        |>.toContinuousLinearMap) atTop K := by
  let L i := fderiv ℝ (F i) p
  let c i := F i p - L i p
  have hL i : L i ∈ closedBall 0 2 := by
    rw [mem_closedBall_zero_iff]
    exact (L i).opNorm_le_bound (by norm_num) (hD i)
  have hb i : c i ∈ closedBall 0 (3*R+2) := by
    rw [mem_closedBall_zero_iff]
    have hh := (abs_le.mp (hrad i p hp)).2
    exact (norm_sub_le _ _).trans (by linarith [hbound p hp,hD i p,hle i])
  obtain ⟨⟨T,t⟩,_,σ,hσ,hconv⟩ := ((isCompact_closedBall (0 : V →L[ℝ] V) 2).prod
    (isCompact_closedBall (0 : V) (3*R+2))).tendsto_subseq
      (fun i => show (L i,c i) ∈ _ from ⟨hL i,hb i⟩)
  have hT : Tendsto (fun i => L (σ i)) atTop (𝓝 T) := hconv.fst_nhds
  have ht : Tendsto (fun i => c (σ i)) atTop (𝓝 t) := hconv.snd_nhds
  have hd : Tendsto (fun i => δ (σ i)) atTop (𝓝 0) := hδ.comp hσ.tendsto_atTop
  have hnorm (v : V) : ‖T v‖ = ‖v‖ := by
    have hv := ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto T).comp hT
    have he : Tendsto (fun i => |‖L (σ i) v‖^2 - ‖v‖^2|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun i => hsq (σ i) v) (by
        simpa only [mul_zero,zero_mul] using (hd.const_mul 5).mul_const (‖v‖^2))
    have hz : |‖T v‖^2 - ‖v‖^2| = 0 :=
      tendsto_nhds_unique (((hv.norm.pow 2).sub_const (‖v‖^2)).abs) he
    have heq := abs_eq_zero.mp hz
    nlinarith [norm_nonneg (T v),norm_nonneg v]
  let A₀ : V →ₗᵢ[ℝ] V := ⟨T.toLinearMap,hnorm⟩
  let A := LinearIsometryEquiv.ofSurjective A₀ (LinearMap.injective_iff_surjective.mp A₀.injective)
  have hv (K : Set V) (hK : IsCompact K) (hKS : K ⊆ S) :
      TendstoUniformlyOn (fun i => F (σ i)) (fun x => T x + t) atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (F (σ i))) (fun _ => T) atTop K := by
    obtain ⟨C,hC,h⟩ := exists_compact_affine_jet_bound V hS hc hp hK hKS hR hbound
    have hclose i := h (F (σ i)) (54*δ (σ i)) (mul_nonneg (by norm_num) (hpos _)) (hs _) (hDD _)
    have h₀ : Tendsto (fun i => C*(54*δ (σ i))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hd.const_mul 54).const_mul C
    have h₁ : Tendsto (fun i => ‖L (σ i)-T‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (hT.sub_const T).norm
    have h₂ : Tendsto (fun i => ‖c (σ i)-t‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (ht.sub_const t).norm
    constructor <;> apply Metric.tendstoUniformlyOn_iff.mpr <;> intro ε hε
    · have H : Tendsto (fun i => C*(54*δ (σ i)) + ‖L (σ i)-T‖*R + ‖c (σ i)-t‖) atTop
          (𝓝 0) := by simpa only [zero_mul,zero_add] using (h₀.add (h₁.mul_const R)).add h₂
      filter_upwards [H.eventually_lt_const hε] with i hi x hx
      rw [dist_comm,dist_eq_norm]
      apply lt_of_le_of_lt _ hi
      have he : F (σ i) x - (T x+t) =
          F (σ i) x - (L (σ i) x+c (σ i)) + (L (σ i)-T) x + (c (σ i)-t) := by
        simp only [sub_apply]; abel
      rw [he]
      apply (norm_add_le _ _).trans
      gcongr
      apply (norm_add_le _ _).trans
      exact add_le_add (hclose i x hx).2 (((L (σ i)-T).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (hbound x (hKS hx)) (norm_nonneg _)))
    · have H : Tendsto (fun i => C*(54*δ (σ i)) + ‖L (σ i)-T‖) atTop (𝓝 0) := by
        simpa only [add_zero] using h₀.add h₁
      filter_upwards [H.eventually_lt_const hε] with i hi x hx
      apply lt_of_le_of_lt _ hi
      rw [dist_comm,dist_eq_norm]
      calc
        _ ≤ ‖fderiv ℝ (F (σ i)) x - L (σ i)‖ + ‖L (σ i)-T‖ := by
          simpa only [dist_eq_norm] using dist_triangle (fderiv ℝ (F (σ i)) x) (L (σ i)) T
        _ ≤ _ := add_le_add_left (hclose i x hx).1 _
  have hpmark (x : V) (hx : x ∈ S) : ‖A x + t‖ = ‖x‖ := by
    have hv' := (hv {x} isCompact_singleton (singleton_subset_iff.mpr hx)).1.tendsto_at
      (mem_singleton x)
    have he : Tendsto (fun i => |‖F (σ i) x‖-‖x‖|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun i => hrad _ x hx) (by
        simpa only [mul_zero] using hd.const_mul 2)
    have hx' : |‖T x+t‖ - ‖x‖| = 0 := tendsto_nhds_unique ((hv'.norm.sub_const _).abs) he
    exact sub_eq_zero.mp (abs_eq_zero.mp hx')
  have hz := affine_offset_zero A (hpmark p hp) (hpmark (-p) hn)
  refine ⟨σ,A,hσ,fun K hK hKS => ?_⟩
  have h := hv K hK hKS
  rw [hz] at h
  exact ⟨h.1.congr_right (fun _ _ => add_zero _),h.2⟩

end DifferentialGeometry.FourManifold
