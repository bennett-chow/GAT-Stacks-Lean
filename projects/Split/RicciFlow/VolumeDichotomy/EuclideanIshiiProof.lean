/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.IshiiApproximation
import RicciFlow.VolumeDichotomy.IshiiAdjointLimit

/-! # Ishii's viscosity-to-distribution implication

Theorem 1 of H. Ishii, *On the equivalence of two notions of weak solutions*,
Funkcialaj Ekvacioj 38 (1995), 101–120, applies to the full space-time operator:
the diffusion has a zero time block, the time drift is one, and the zeroth-order
coefficient vanishes. On compact interior sets the twice continuously
differentiable entries and the continuously differentiable drift give the local
coefficient bounds on p. 101. Negating the function and the forcing converts
lower contacts to the upper contacts of Theorem 1. The change of coordinates
is used only to regularize functions. All adjoint integrals are on the
original space with `volume.prod modelHaar`. The spatial Haar measure is
normalized by the parallelepiped of `chartModelBasis`.
-/
noncomputable section
open Set Filter MeasureTheory Function
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem regularization_lipschitz {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {s : Set F} (hs : s.Nonempty) {u : F → ℝ} (hu : BddAbove (u '' s))
    {ε : ℝ} (hε : 0 < ε) : LocallyLipschitzOn univ (supConvolutionOn s u ε) := by
  have hconv := convexOn_supConvolutionOn_add_norm_sq hs hu hε
  have hq : ContDiff ℝ 1 (fun z : F => ‖z‖ ^ 2 / (2 * ε)) :=
    (contDiff_norm_sq ℝ).div_const _
  simpa only [add_sub_cancel_right] using (hconv.locallyLipschitzOn isOpen_univ).sub
    hq.locallyLipschitz.locallyLipschitzOn

set_option maxHeartbeats 1600000 in
-- This proof transports the jets across the chart basis and takes two integral limits.
private theorem ishii_subsolution_integral_le
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (β : ℝ × E → Fin (Module.finrank ℝ E) → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun p => A p i j) Ω)
    (hp : ∀ p ∈ Ω, (A p).PosSemidef) (hβ : ∀ i, ContDiffOn ℝ 1 (fun p => β p i) Ω)
    (u r : ℝ × E → ℝ) (hu : ContinuousOn u Ω) (hr : ContinuousOn r Ω)
    (htest : ∀ p ∈ Ω, ∀ ψ : ℝ × E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (fun q => u q - ψ q) p →
      positiveSourceIshiiEuclideanOperator A β ψ p ≤ r p)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) (h0 : ∀ p, 0 ≤ φ p) :
    (∫ p, u p * positiveSourceIshiiEuclideanAdjoint A β φ p - r p * φ p
      ∂((volume : Measure ℝ).prod (modelHaar (E := E)))) ≤ 0 := by
  classical
  let ι := Fin (Module.finrank ℝ E)
  let F := EuclideanSpace ℝ (Unit ⊕ ι)
  let e := chartModelBasis E
  let eP := (Module.Basis.singleton Unit ℝ).prod e
  let o := EuclideanSpace.basisFun (Unit ⊕ ι) ℝ
  let J : (ℝ × E) ≃L[ℝ] F := eP.equivFunL.trans o.toBasis.equivFunL.symm
  let d (i : ι) : ℝ × E := (0, e i)
  let V (i : ι) := J (d i)
  have hV (i : ι) : ‖V i‖ = 1 := by
    have hd : d i = eP (Sum.inr i) := by simp [eP, d, Module.Basis.prod_apply]
    have hsame : V i = o (Sum.inr i) := by
      apply o.toBasis.equivFunL.injective
      change o.toBasis.equivFunL (o.toBasis.equivFunL.symm (eP.equivFunL (d i))) = _
      rw [o.toBasis.equivFunL.apply_symm_apply, hd]
      funext j
      exact (eP.equivFun_self _ _).trans (o.toBasis.equivFun_self _ _).symm
    rw [hsame, o.norm_eq_one]
  let b (p : ℝ × E) := e.equivFunL.symm (β p)
  let w (p : ℝ × E) : ℝ × E := (1, b p)
  have hw : ContDiffOn ℝ 1 w Ω := contDiffOn_const.prodMk
    (e.equivFunL.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hβ))
  have hsplit (p : ℝ × E) : w p = (1, 0) + ∑ i, β p i • d i := by
    have hb : b p = ∑ k, β p k • e k := e.equivFun_symm_apply _
    change (1, b p) = _
    rw [hb]
    apply Prod.ext <;> simp [d, Prod.fst_sum, Prod.snd_sum]
  have hoperator (ψ : ℝ × E → ℝ) (p : ℝ × E) :
      positiveSourceIshiiEuclideanOperator A β ψ p =
      -(∑ i, ∑ j, A p i j * fderiv ℝ (fderiv ℝ ψ) p (d i) (d j)) + fderiv ℝ ψ p (w p) := by
    rw [hsplit, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, positiveSourceIshiiEuclideanOperator, d, e]
    ring
  let O := J.symm ⁻¹' Ω
  let K := J '' tsupport φ
  have hK : IsCompact K := hc.image J.continuous
  have hO : IsOpen O := hΩ.preimage J.symm.continuous
  have hKO : K ⊆ O := by rintro _ ⟨p, h, rfl⟩; simpa [O] using hsupp h
  by_cases hne : K.Nonempty
  swap
  · have hz : φ = 0 := funext fun p => image_eq_zero_of_notMem_tsupport
          (fun h => hne ⟨_, p, h, rfl⟩)
    simp [hz, positiveSourceIshiiEuclideanAdjoint]
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open hO hKO
  let s := Metric.cthickening δ K
  have hs : IsCompact s := hK.cthickening
  have hKs : K ⊆ interior s := (Metric.self_subset_thickening hδ K).trans
    (Metric.thickening_subset_interior_cthickening _ _)
  have hsne : s.Nonempty := hne.mono (hKs.trans interior_subset)
  obtain ⟨ρ, hρ, hρs⟩ := hK.exists_cthickening_subset_open isOpen_interior hKs
  let U := Metric.thickening (ρ / 2) K
  have hKU : K ⊆ U := Metric.self_subset_thickening (half_pos hρ) _
  have hball (x : F) (hx : x ∈ U) : Metric.closedBall x (ρ / 2) ⊆ interior s := by
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
    intro y hy
    have hyx : dist y x ≤ ρ / 2 := hy
    apply hρs
    apply Metric.thickening_subset_cthickening ρ K
    refine Metric.mem_thickening_iff.mpr ⟨z, hz, ?_⟩
    linarith only [hyx, hxz, dist_triangle y x z]
  have hUs : U ⊆ s := fun x hx => interior_subset
    (hball x hx (Metric.mem_closedBall_self (half_pos hρ).le))
  let P := J ⁻¹' U
  have hP : IsOpen P := Metric.isOpen_thickening.preimage J.continuous
  have hPΩ : P ⊆ Ω := fun p hp => by
    have hh := hδs (hUs hp); change J.symm (J p) ∈ Ω at hh; simpa using hh
  have hφP : tsupport φ ⊆ P := fun p h => hKU (mem_image_of_mem J h)
  let reg (g : ℝ × E → ℝ) (ε : ℝ) (p : ℝ × E) :=
    supConvolutionOn s (g ∘ J.symm) ε (J p)
  have hcs (g : ℝ × E → ℝ) (hg : ContinuousOn g Ω) : ContinuousOn (g ∘ J.symm) s :=
    hg.comp J.symm.continuous.continuousOn hδs
  have hreg (g : ℝ × E → ℝ) (hg : ContinuousOn g Ω) {ε : ℝ} (hε : 0 < ε) :
      LocallyLipschitzOn P (reg g ε) :=
    (regularization_lipschitz hsne (hs.bddAbove_image (hcs g hg)) hε).comp
      J.toContinuousLinearMap.lipschitzWith.locallyLipschitz.locallyLipschitzOn (mapsTo_univ _ _)
  have hunif (g : ℝ × E → ℝ) (hg : ContinuousOn g Ω) :
      TendstoUniformlyOn (reg g) g (𝓝[>] 0) (tsupport φ) := by
    have h := (tendstoUniformlyOn_supConvolutionOn_of_continuousOn hs (hcs g hg)).comp J
    simpa only [reg, Function.comp_def, J.symm_apply_apply] using
      h.mono (show tsupport φ ⊆ J ⁻¹' s from hφP.trans (preimage_mono hUs))
  let μ := (volume : Measure ℝ).prod (modelHaar (E := E))
  let adj := positiveSourceIshiiEuclideanAdjoint A β φ
  have hadj := continuous_ishiiEuclideanAdjoint_test hΩ hA hβ hφ hsupp
  have hsa := ishiiEuclideanAdjoint_test_support A β φ
  have hprod (g W : ℝ × E → ℝ) (hg : ContinuousOn g P) (hW : Continuous W)
      (hsW : tsupport W ⊆ tsupport φ) : Integrable (fun p => g p * W p) μ :=
    ((hg.mul hW.continuousOn).continuous_of_tsupport_subset hP
      (tsupport_mul_subset_right.trans (hsW.trans hφP))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := g) (f' := W)
        (hc.of_isClosed_subset (isClosed_tsupport _) hsW))
  have hlim (g W : ℝ × E → ℝ) (hg : ContinuousOn g Ω) (hW : Continuous W)
      (hsW : tsupport W ⊆ tsupport φ) :
      Tendsto (fun ε => ∫ p, reg g ε p * W p ∂μ) (𝓝[>] 0) (𝓝 (∫ p, g p * W p ∂μ)) := by
    have hcW : HasCompactSupport W := hc.of_isClosed_subset (isClosed_tsupport _) hsW
    have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun p => W p • reg g ε p) μ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa only [smul_eq_mul, mul_comm] using hprod _ _ (hreg g hg hε).continuousOn hW hsW
    have hi' := hprod g W (hg.mono hPΩ) hW hsW
    have h := ((hunif g hg).mono ((subset_tsupport W).trans hsW)).integral_smul
      (hW.integrable_of_hasCompactSupport hcW (μ := μ)) hi
      (by simpa only [smul_eq_mul, mul_comm] using hi')
    simpa only [smul_eq_mul, mul_comm] using h
  have hJ (g : F → ℝ) (p v : ℝ × E) : fderiv ℝ (g ∘ J) p v = fderiv ℝ g (J p) (J v) := by
    rw [J.comp_right_fderiv]; rfl
  have hJs (g : ℝ × E → ℝ) (p v : F) :
      fderiv ℝ (g ∘ J.symm) p v = fderiv ℝ g (J.symm p) (J.symm v) := by
    rw [J.symm.comp_right_fderiv]; rfl
  have hsubF (y : F) (hy : y ∈ interior s) (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hm : IsLocalMax (fun z => (u ∘ J.symm) z - ψ z) y) :
      -(∑ i, ∑ j, A (J.symm y) i j * fderiv ℝ (fderiv ℝ ψ) y (V i) (V j)) +
        fderiv ℝ ψ y (J (w (J.symm y))) ≤ r (J.symm y) := by
    have hm' : IsLocalMax (fun z => (u ∘ J.symm) z - ψ z) (J (J.symm y)) := by simpa using hm
    have h := htest _ (hδs (interior_subset hy)) (ψ ∘ J) (hψ.comp J.contDiff)
      (by simpa only [Function.comp_def, J.symm_apply_apply] using
        hm'.comp_continuous J.continuousAt)
    rw [hoperator] at h
    simpa only [J.comp_right_fderiv_fderiv, hJ, J.apply_symm_apply, V] using h
  have hη (η : ℝ) (hη : 0 < η) :
      (∫ p, u p * adj p ∂μ) - (∫ p, r p * φ p ∂μ) ≤ η * ∫ p, φ p ∂μ := by
    have htestε := eventually_ishii_upper_tests_supConvolutionOn hO hs hδs (half_pos hρ) hball V
      (fun i => (hV i).le) (A ∘ J.symm)
      (fun i j => (hA i j).comp J.symm.contDiff.contDiffOn (fun _ h => h))
      (fun _ h => hp _ h) (fun y => J (w (J.symm y)))
      (J.contDiff.comp_contDiffOn (hw.comp J.symm.contDiff.contDiffOn (fun _ h => h)))
      _ _ (hcs u hu) (hcs r hr) hsubF hη
    apply le_of_tendsto ((hlim u adj hu hadj hsa).sub (hlim r φ hr hφ.continuous Subset.rfl))
    filter_upwards [self_mem_nhdsWithin, htestε] with ε hε htest'
    have he : 0 < ε := hε
    have hwk := ishii_integral_le_of_upper_tests_with_trace_bound hP
      (fun i j => (hA i j).mono hPΩ) (fun p h => hp p (hPΩ h)) (fun i => (hβ i).mono hPΩ)
      (hreg u hu he)
      ((hreg r hr he).add (LipschitzWith.const η).locallyLipschitz.locallyLipschitzOn)
      ((Module.finrank ℝ E : ℝ) * ε⁻¹) (fun p hp' ψ hψ hm => by
        have hmm : IsLocalMax (fun z => reg u ε z - ψ z) (J.symm (J p)) := by simpa using hm
        have hmF : IsLocalMax (fun z => supConvolutionOn s (u ∘ J.symm) ε z - (ψ ∘ J.symm) z)
            (J p) := by simpa only [reg, Function.comp_def, J.apply_symm_apply] using
              hmm.comp_continuous J.symm.continuousAt
        have hψF := hψ.comp J.symm.contDiff
        have hle := htest' (J p) hp' (ψ ∘ J.symm) hψF hmF
        rw [hoperator]
        simp only [Function.comp_apply, J.symm.comp_right_fderiv_fderiv,
          hJs, V, J.symm_apply_apply] at hle
        have hxs := hUs hp'
        have hlo := le_supConvolutionOn_of_mem hs (hcs r hr) he hxs
        constructor
        · change _ ≤ reg r ε p + η
          have hrle : r p ≤ reg r ε p := by simpa [reg] using hlo
          linarith only [hle, hrle]
        · obtain ⟨y, hy, hmax⟩ := exists_supConvolutionOn_eq_of_isCompact hs hsne
            (hcs u hu).upperSemicontinuousOn ε (J p)
          have htr := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
            supConvolutionOn_upper_test_hessian_lower (hs.bddAbove_image (hcs u hu)) he hy hmax
              (hψF.of_le (by simp)) hmF (V i)
          simpa only [hV, one_pow, mul_one, Finset.sum_const, Finset.card_univ, ι, Fintype.card_fin,
            nsmul_eq_mul, mul_neg, V, J.symm.comp_right_fderiv_fderiv, J.symm_apply_apply]
            using htr) hφ hc hφP h0
    have h1 := hprod _ adj (hreg u hu he).continuousOn hadj hsa
    have h2 := hprod _ φ (hreg r hr he).continuousOn hφ.continuous Subset.rfl
    have h3 := (hφ.continuous.integrable_of_hasCompactSupport hc (μ := μ)).const_mul η
    change (∫ p, reg u ε p * adj p - (reg r ε p + η) * φ p ∂μ) ≤ 0 at hwk
    simp only [add_mul] at hwk
    have hdint := integral_sub h1 (h2.add h3)
    simp only [Pi.add_apply] at hdint
    rw [hdint, integral_add h2 h3, integral_const_mul] at hwk
    change (∫ p, reg u ε p * adj p ∂μ) - (∫ p, reg r ε p * φ p ∂μ) ≤ _
    linarith only [hwk]
  have hz : Tendsto (fun η : ℝ => η * ∫ p, φ p ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using
      (continuous_id.mul_const (∫ p, φ p ∂μ)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  change (∫ p, u p * adj p - r p * φ p ∂μ) ≤ 0
  rw [integral_sub (hprod _ _ (hu.mono hPΩ) hadj hsa)
    (hprod _ _ (hr.mono hPΩ) hφ.continuous Subset.rfl)]
  apply ge_of_tendsto hz
  filter_upwards [self_mem_nhdsWithin] with η hηpos using hη η hηpos

/-- Ishii's Theorem 1 in the lower-contact convention for the product Haar
measure and the prescribed coordinate adjoint. -/
theorem euclideanIshiiSupersolution : EuclideanIshiiSupersolutionStatement (E := E) := by
  intro Ω hΩ A β hA hp hβ v f hv hf hvis φ hφ hc hs h0
  have H := ishii_subsolution_integral_le hΩ A β hA hp hβ (-v) (-f) hv.neg hf.neg
    (fun p h ψ hψ hm => by
      have hm' : IsLocalMin (fun q => v q - (-ψ) q) p := by
        convert hm.neg using 1
        funext q
        simp only [Pi.neg_apply]
        ring
      have h := hvis p h (-ψ) ((hψ.neg.of_le (by simp)).contDiffAt) hm'
      have hd : fderiv ℝ (-ψ) = -fderiv ℝ ψ := funext fun _ => fderiv_neg
      have hdd : fderiv ℝ (-fderiv ℝ ψ) p = -fderiv ℝ (fderiv ℝ ψ) p := by
        exact fderiv_neg (𝕜 := ℝ) (f := fderiv ℝ ψ) (x := p)
      simp only [positiveSourceIshiiEuclideanOperator, hd, hdd, Pi.neg_apply, neg_apply,
        mul_neg, Finset.sum_neg_distrib] at h ⊢
      linarith only [h]) (hφ.of_le (by simp)) hc hs h0
  have heq : (fun p => (-v) p * positiveSourceIshiiEuclideanAdjoint A β φ p - (-f) p * φ p) =
      fun p => -(v p * positiveSourceIshiiEuclideanAdjoint A β φ p - f p * φ p) := by
    funext p
    simp only [Pi.neg_apply]
    ring
  rw [heq, integral_neg] at H
  exact neg_nonpos.mp H

end RicciFlow.VolumeDichotomy
