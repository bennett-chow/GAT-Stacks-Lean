/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.TimeJetSpatialBound
import RicciFlow.Analysis.Calculus.MixedJetLinearBounds
import RicciFlow.Analysis.Calculus.MixedJetSumBound

/-! # Mixed-jet estimates for the actual scalar evolution operator -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus DifferentialGeometry.Analysis
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The actual evolution operator admits its orthonormal coordinate drift
expansion, with the original vector drift and scalar field. -/
theorem coordinateEvolution_eq_basis_sum (e : OrthonormalBasis ι ℝ E)
    (A : E → Matrix ι ι ℝ) (drift : E → E) (c u : E → ℝ) (x : E) :
    coordinateEvolution e A drift c u x =
      (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) +
        (∑ i, inner ℝ (e i) (drift x) * fderiv ℝ u x (e i)) + c x * u x := by
  have hd : fderiv ℝ u x (drift x) =
      ∑ i, inner ℝ (e i) (drift x) * fderiv ℝ u x (e i) := by
    calc
      _ = fderiv ℝ u x (∑ i, inner ℝ (e i) (drift x) • e i) := by
        rw [e.sum_repr']
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  simp only [coordinateEvolution, hd]

private theorem apply_basis_norm_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : OrthonormalBasis ι ℝ E) (i : ι) :
    ‖ContinuousLinearMap.apply ℝ F (e i)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  change ‖T (e i)‖ ≤ 1 * ‖T‖
  simpa only [e.norm_eq_one, mul_one, one_mul] using T.le_opNorm (e i)

/-- Mixed jets of the actual PDE right-hand side are controlled by the
coefficient rectangle (time through k, space through m) and scalar rectangle
(time through k, space through m+2). No higher-time scalar bound is assumed. -/
theorem norm_mixed_jet_coordinateEvolution_le
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1 p.2 i j) (J ×ˢ U))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (J ×ˢ U))
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (J ×ˢ U))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k m : ℕ)
    {K S : ℝ} (hK : 0 ≤ K)
    (hAK : ∀ i ≤ k, ∀ j ≤ m, ∀ l q,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => A s y l q) J t) x‖ ≤ K)
    (hBK : ∀ i ≤ k, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => drift s y) J t) x‖ ≤ K)
    (hcK : ∀ i ≤ k, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => c s y) J t) x‖ ≤ K)
    (huS : ∀ i ≤ k, ∀ j ≤ m + 2,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => u s y) J t) x‖ ≤ S) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k
        (fun s => coordinateEvolution e (A s) (drift s) (c s) (u s) y) J t) x‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 + Fintype.card ι + 1) * 2 ^ (k + m) * K * S := by
  let N (i j : ℕ) (f : ℝ → E → ℝ) : ℝ :=
    ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i (fun s => f s y) J t) x‖
  let N₁ (i j : ℕ) (f : ℝ → E → E →L[ℝ] ℝ) : ℝ :=
    ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i (fun s => f s y) J t) x‖
  let N₂ (i j : ℕ) (f : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
    ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i (fun s => f s y) J t) x‖
  let df := fun s y => fderiv ℝ (u s) y
  let ddf := fun s y => fderiv ℝ (fderiv ℝ (u s)) y
  have hdf : ContDiffOn ℝ ∞ (Function.uncurry df) (J ×ˢ U) :=
    spatialFDeriv_contDiffOn hJ hU hu
  have hddf : ContDiffOn ℝ ∞ (Function.uncurry ddf) (J ×ˢ U) :=
    spatialFDeriv_contDiffOn hJ hU hdf
  have hinner (i : ι) : ‖innerSL ℝ (e i)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖inner ℝ (e i) y‖ ≤ 1 * ‖y‖
    simpa only [e.norm_eq_one, one_mul] using @norm_inner_le_norm ℝ E _ _ _ (e i) y
  let H (l q : ι) := fun s y => ddf s y (e l) (e q)
  have hH (l q : ι) : ContDiffOn ℝ ∞ (Function.uncurry (H l q)) (J ×ˢ U) :=
    (hddf.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hHN (i j : ℕ) (hi : i ≤ k) (hj : j ≤ m) (l q : ι) : N i j (H l q) ≤ S := by
    have h₁ := norm_mixed_jet_clm_le (f := fun s y => ddf s y (e l)) hJ hU
      (hddf.clm_apply (contDiffOn_const (c := e l)))
      (ContinuousLinearMap.apply ℝ ℝ (e q)) ht hx i j
    have h₂ := norm_mixed_jet_clm_le hJ hU hddf
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e l)) ht hx i j
    have h₁' : N i j (H l q) ≤ N₁ i j (fun s y => ddf s y (e l)) :=
      h₁.trans ((mul_le_mul_of_nonneg_right
        (apply_basis_norm_le (F := ℝ) e q) (norm_nonneg _)).trans_eq (one_mul _))
    have h₂' : N₁ i j (fun s y => ddf s y (e l)) ≤ N₂ i j ddf :=
      h₂.trans ((mul_le_mul_of_nonneg_right
        (apply_basis_norm_le e l) (norm_nonneg _)).trans_eq (one_mul _))
    have hd : N₂ i j ddf = N i (j + 1 + 1) u :=
      (norm_mixed_jet_fderiv hJ hacc hU hdf ht hx i j).trans
        (norm_mixed_jet_fderiv hJ hacc hU hu ht hx i (j + 1))
    exact (h₁'.trans h₂').trans (hd.le.trans (huS i hi (j + 1 + 1) (by omega)))
  let V (l : ι) := fun s y => df s y (e l)
  let B (l : ι) := fun s y => inner ℝ (e l) (drift s y)
  have hV (l : ι) : ContDiffOn ℝ ∞ (Function.uncurry (V l)) (J ×ˢ U) :=
    hdf.clm_apply contDiffOn_const
  have hBB (l : ι) : ContDiffOn ℝ ∞ (Function.uncurry (B l)) (J ×ˢ U) :=
    (innerSL ℝ (e l)).contDiff.comp_contDiffOn hB
  have hVN (i j : ℕ) (hi : i ≤ k) (hj : j ≤ m) (l : ι) : N i j (V l) ≤ S := by
    have h := norm_mixed_jet_clm_le hJ hU hdf
      (ContinuousLinearMap.apply ℝ ℝ (e l)) ht hx i j
    have h' : N i j (V l) ≤ N₁ i j df :=
      h.trans ((mul_le_mul_of_nonneg_right
        (apply_basis_norm_le e l) (norm_nonneg _)).trans_eq (one_mul _))
    exact h'.trans ((norm_mixed_jet_fderiv hJ hacc hU hu ht hx i j).le.trans
      (huS i hi (j + 1) (by omega)))
  have hBN (i j : ℕ) (hi : i ≤ k) (hj : j ≤ m) (l : ι) : N i j (B l) ≤ K := by
    have h := norm_mixed_jet_clm_le hJ hU hB (innerSL ℝ (e l)) ht hx i j
    exact (h.trans ((mul_le_mul_of_nonneg_right (hinner l) (norm_nonneg _)).trans_eq
      (one_mul _))).trans (hBK i hi j hj)
  let Q (l q : ι) := fun s y => A s y l q * H l q s y
  let D (l : ι) := fun s y => B l s y * V l s y
  let P := fun s y => c s y * u s y
  have hQ (l q : ι) : ContDiffOn ℝ ∞ (Function.uncurry (Q l q)) (J ×ˢ U) :=
    (hA l q).mul (hH l q)
  have hD (l : ι) : ContDiffOn ℝ ∞ (Function.uncurry (D l)) (J ×ˢ U) :=
    (hBB l).mul (hV l)
  have hP : ContDiffOn ℝ ∞ (Function.uncurry P) (J ×ˢ U) := hc.mul hu
  have hQN (l q : ι) : N k m (Q l q) ≤ 2 ^ (k + m) * K * S :=
    norm_mixed_jet_mul_le (f := fun s y => A s y l q) hJ hU (hA l q) (hH l q) ht hx k m hK
      (fun i hi j hj => hAK i hi j hj l q) (fun i hi j hj => hHN i j hi hj l q)
  have hDN (l : ι) : N k m (D l) ≤ 2 ^ (k + m) * K * S :=
    norm_mixed_jet_mul_le hJ hU (hBB l) (hV l) ht hx k m hK
      (fun i hi j hj => hBN i j hi hj l) (fun i hi j hj => hVN i j hi hj l)
  have hPN : N k m P ≤ 2 ^ (k + m) * K * S :=
    norm_mixed_jet_mul_le hJ hU hc hu ht hx k m hK hcK
      (fun i hi j hj => huS i hi j (by omega))
  let Qsum := fun s y => ∑ l, ∑ q, Q l q s y
  let Dsum := fun s y => ∑ l, D l s y
  have hQs : ContDiffOn ℝ ∞ (Function.uncurry Qsum) (J ×ˢ U) :=
    ContDiffOn.sum (fun l _ => ContDiffOn.sum (fun q _ => hQ l q))
  have hDs : ContDiffOn ℝ ∞ (Function.uncurry Dsum) (J ×ˢ U) :=
    ContDiffOn.sum (fun l _ => hD l)
  have hQsN : N k m Qsum ≤ (Fintype.card ι : ℝ) ^ 2 * (2 ^ (k + m) * K * S) := by
    have h := norm_mixed_jet_sum_le hJ hU Finset.univ
      (fun l s y => ∑ q, Q l q s y)
      (fun l _ => ContDiffOn.sum (fun q _ => hQ l q)) ht hx k m
    apply h.trans
    calc
      _ ≤ ∑ l : ι, ∑ q : ι, N k m (Q l q) := Finset.sum_le_sum (fun l _ =>
        norm_mixed_jet_sum_le hJ hU Finset.univ (Q l) (fun q _ => hQ l q) ht hx k m)
      _ ≤ ∑ l : ι, ∑ q : ι, (2 ^ (k + m) * K * S) :=
        Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun q _ => hQN l q))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hDsN : N k m Dsum ≤ (Fintype.card ι : ℝ) * (2 ^ (k + m) * K * S) := by
    have h := norm_mixed_jet_sum_le hJ hU Finset.univ D (fun l _ => hD l) ht hx k m
    exact (h.trans (Finset.sum_le_sum (fun l _ => hDN l))).trans_eq (by simp)
  have he : (fun s y => coordinateEvolution e (A s) (drift s) (c s) (u s) y) =
      (fun s y => Qsum s y + Dsum s y + P s y) := by
    funext s y
    exact coordinateEvolution_eq_basis_sum e (A s) (drift s) (c s) (u s) y
  change N k m (fun s y => coordinateEvolution e (A s) (drift s) (c s) (u s) y) ≤ _
  rw [he]
  have h := norm_mixed_jet_add_le (f := fun s y => Qsum s y + Dsum s y)
    hJ hU (hQs.add hDs) hP ht hx k m
  have h' := norm_mixed_jet_add_le hJ hU hQs hDs ht hx k m
  exact (h.trans (add_le_add
    (h'.trans (add_le_add hQsN hDsN)) hPN)).trans_eq (by ring)

/-- The original PDE gains one actual time derivative from a rectangle of
lower-time scalar jets and coefficient jets. This is the quantitative
induction step, valid at the available top time. -/
theorem norm_mixed_jet_time_successor_le
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1 p.2 i j) (Icc a b ×ˢ U))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc a b ×ˢ U))
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Icc a b ×ˢ U))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hPDE : ∀ s ∈ Icc a b, ∀ y ∈ U,
      cylinderOperator a b e A drift u s y = c s y * u s y)
    {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) (k m : ℕ)
    {K S : ℝ} (hK : 0 ≤ K)
    (hAK : ∀ i ≤ k, ∀ j ≤ m, ∀ l q,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => A s y l q) (Icc a b) t) x‖ ≤ K)
    (hBK : ∀ i ≤ k, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => drift s y) (Icc a b) t) x‖ ≤ K)
    (hcK : ∀ i ≤ k, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => c s y) (Icc a b) t) x‖ ≤ K)
    (huS : ∀ i ≤ k, ∀ j ≤ m + 2,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => u s y) (Icc a b) t) x‖ ≤ S) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin (k + 1) (fun s => u s y) (Icc a b) t) x‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 + Fintype.card ι + 1) * 2 ^ (k + m) * K * S := by
  have he : (fun y => iteratedDerivWithin (k + 1) (fun s => u s y) (Icc a b) t) =ᶠ[𝓝 x]
      (fun y => iteratedDerivWithin k
        (fun s => coordinateEvolution e (A s) (drift s) (c s) (u s) y) (Icc a b) t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [iteratedDerivWithin_succ']
    apply iteratedDerivWithin_congr _ ht
    intro s hs
    have h := hPDE s hs y hy
    unfold cylinderOperator at h
    unfold coordinateEvolution
    linarith
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  have hacc : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [interior_Icc, closure_Ioo hab.ne]
  exact norm_mixed_jet_coordinateEvolution_le (uniqueDiffOn_Icc hab) hacc hU
    e A drift c u hA hB hc hu ht hx k m hK hAK hBK hcK huS

end RicciFlow.Analysis.Parabolic.LocalCylinder
