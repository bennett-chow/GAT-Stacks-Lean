/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostConeSliceDefectTransfer
import RicciFlow.Bamler.Structure.HamiltonChartAssembly
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! # Time equicontinuity of the local defect integrals

Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`), proof of `Thm_limit_from_almost_cone`
(line 5785). We reduce `AlmostConeSliceDefectSliceEquicontinuityStatement E k` (the child of
`AlmostConeSliceDefectTransfer.lean`) to a pointwise statement on the chart images.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## Generic analysis on space-time cylinders -/

section Generic

open RicciFlow.Analysis.Heat.ParabolicInterior

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed smooth function on an open set is uniformly smooth. -/
theorem EventuallyUniformlySmoothOn.of_contDiffOn' {W : Set V} (hW : IsOpen W) {f : V → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) : EventuallyUniformlySmoothOn W (fun _ => f) := by
  refine ⟨Eventually.of_forall fun _ => hf, fun Q hQ hQW m => ?_⟩
  have h1 : ContinuousOn (iteratedFDeriv ℝ m f) W :=
    (hf.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
      hW.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen m hW hx).symm
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (h1.mono hQW)
  exact ⟨C, Eventually.of_forall fun _ x hx => hC x hx⟩

/-- **Uniform Lipschitz bound in time.** A uniformly smooth family on an open `W ⊇ [-b, b] × Q`
(`Q` compact) is eventually bounded there and Lipschitz in time from the slice `σ = 0`. -/
theorem EventuallyUniformlySmoothOn.exists_time_lipschitz {W : Set (ℝ × V)} (hW : IsOpen W)
    {H : ℕ → ℝ × V → ℝ} (h : EventuallyUniformlySmoothOn W H) {b : ℝ} {Q : Set V}
    (hQ : IsCompact Q) (hbQ : Icc (-b) b ×ˢ Q ⊆ W) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-b) b, ∀ w ∈ Q,
      |H n (σ, w)| ≤ C ∧ |H n (σ, w) - H n (0, w)| ≤ C * |σ| := by
  have hS : IsCompact (Icc (-b) b ×ˢ Q) := isCompact_Icc.prod hQ
  obtain ⟨C₀, hC₀⟩ := h.2 _ hS hbQ 0
  obtain ⟨C₁, hC₁⟩ := h.2 _ hS hbQ 1
  refine ⟨max C₀ C₁, ?_⟩
  filter_upwards [hC₀, hC₁, h.1] with n h0 h1 hsm σ hσ w hw
  constructor
  · have := h0 (σ, w) ⟨hσ, hw⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hb : 0 ≤ b := by linarith [hσ.1, hσ.2]
    have h0m : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, hb⟩
    have hs : Convex ℝ (Icc (-b) b ×ˢ ({w} : Set V)) :=
      (convex_Icc _ _).prod (convex_singleton w)
    have hsW : Icc (-b) b ×ˢ ({w} : Set V) ⊆ W := fun p hp =>
      hbQ ⟨hp.1, by rw [mem_singleton_iff.mp hp.2]; exact hw⟩
    have hd : ∀ p ∈ Icc (-b) b ×ˢ ({w} : Set V),
        HasFDerivWithinAt (H n) (fderiv ℝ (H n) p) (Icc (-b) b ×ˢ ({w} : Set V)) p :=
      fun p hp => ((hsm.contDiffAt (hW.mem_nhds (hsW hp))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ p ∈ Icc (-b) b ×ˢ ({w} : Set V), ‖fderiv ℝ (H n) p‖ ≤ max C₀ C₁ :=
      fun p hp => by
        have := h1 p ⟨hp.1, by rw [mem_singleton_iff.mp hp.2]; exact hw⟩
        rw [norm_iteratedFDeriv_one] at this
        exact this.trans (le_max_right _ _)
    have key := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd
      (x := ((0 : ℝ), w)) (y := (σ, w)) ⟨h0m, mem_singleton w⟩ ⟨hσ, mem_singleton w⟩
    have hn : ‖((σ, w) : ℝ × V) - ((0 : ℝ), w)‖ = |σ| := by
      rw [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg _), Real.norm_eq_abs]
    rw [hn, Real.norm_eq_abs] at key
    exact key

/-- A spatial derivative of a slice is a partial derivative. -/
theorem fderiv_slice_apply {f : ℝ × V → ℝ} {p : ℝ × V} (hf : DifferentiableAt ℝ f p)
    (e : V) : fderiv ℝ (fun v => f (p.1, v)) p.2 e = fderiv ℝ f p (0, e) := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  rw [show (fun v => f (p.1, v)) = f ∘ fun x => (p.1, id x) from rfl,
    (hf.hasFDerivAt.comp p.2 hi).fderiv]
  simp

/-- A second spatial derivative of a slice is an iterated partial derivative. -/
theorem iteratedFDeriv_two_slice_apply {W : Set (ℝ × V)} (hW : IsOpen W) {f : ℝ × V → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) {p : ℝ × V} (hp : p ∈ W) (e₁ e₂ : V) :
    iteratedFDeriv ℝ 2 (fun v => f (p.1, v)) p.2 ![e₁, e₂] =
      fderiv ℝ (fun q => fderiv ℝ f q (0, e₂)) p (0, e₁) := by
  have hsl : ContDiffAt ℝ ∞ (fun v => f (p.1, v)) p.2 :=
    (hf.contDiffAt (hW.mem_nhds hp)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun v => f (p.1, v))) p.2 :=
    (hsl.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hnear : ∀ᶠ v in 𝓝 p.2, (p.1, v) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hp)
  have heq : (fun v => fderiv ℝ (fun v' => f (p.1, v')) v e₂) =ᶠ[𝓝 p.2]
      fun v => (fun q => fderiv ℝ f q (0, e₂)) (p.1, v) := by
    filter_upwards [hnear] with v hv
    exact fderiv_slice_apply (p := (p.1, v))
      ((hf.contDiffAt (hW.mem_nhds hv)).differentiableAt (by simp)) e₂
  have hF2 : DifferentiableAt ℝ (fun q => fderiv ℝ f q (0, e₂)) p :=
    ((((hf.contDiffAt (hW.mem_nhds hp)).fderiv_right (m := 1) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp))
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : fderiv ℝ (fderiv ℝ (fun v => f (p.1, v))) p.2 e₁ e₂ =
      fderiv ℝ (fun v => fderiv ℝ (fun v' => f (p.1, v')) v e₂) p.2 e₁ := by
    rw [((hd1.hasFDerivAt.clm_apply (hasFDerivAt_const e₂ p.2))).fderiv]
    simp
  rw [h1, heq.fderiv_eq]
  exact fderiv_slice_apply (p := p) hF2 e₁

/-- The first spatial derivatives of the slices of a uniformly smooth family are uniformly
smooth. -/
theorem EventuallyUniformlySmoothOn.slice_fderiv {W : Set (ℝ × V)} (hW : IsOpen W)
    {Y : ℕ → ℝ × V → ℝ} (h : EventuallyUniformlySmoothOn W Y) (e : V) :
    EventuallyUniformlySmoothOn W (fun n p => fderiv ℝ (fun v => Y n (p.1, v)) p.2 e) := by
  refine (h.fderiv_apply hW (0, e)).congr_eventually hW ?_
  filter_upwards [h.1] with n hn p hp
  exact (fderiv_slice_apply ((hn.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) e).symm

/-- The second spatial derivatives of the slices of a uniformly smooth family are uniformly
smooth. -/
theorem EventuallyUniformlySmoothOn.slice_iteratedFDeriv_two {W : Set (ℝ × V)}
    (hW : IsOpen W) {Y : ℕ → ℝ × V → ℝ} (h : EventuallyUniformlySmoothOn W Y) (e₁ e₂ : V) :
    EventuallyUniformlySmoothOn W
      (fun n p => iteratedFDeriv ℝ 2 (fun v => Y n (p.1, v)) p.2 ![e₁, e₂]) := by
  refine ((h.fderiv_apply hW (0, e₂)).fderiv_apply hW (0, e₁)).congr_eventually hW ?_
  filter_upwards [h.1] with n hn p hp
  exact (iteratedFDeriv_two_slice_apply hW hn hp e₁ e₂).symm

end Generic

/-! ## The defects as functions of coordinate jets -/

section JetAlgebra

open RicciFlow.Analysis.Heat.ParabolicInterior

/-- The squared gradient norm `G^{ab} ∂_a Y ∂_b Y` of a coordinate jet. -/
def jetGradSq {d : ℕ} (D : CoordJet d) : ℝ :=
  ∑ a, ∑ b, D.2.2.1 a * D.1⁻¹ a b * D.2.2.1 b

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {W : Set P} {d : ℕ}

/-- The Christoffel symbols of uniformly smooth jets are uniformly smooth. -/
theorem jetChristoffel_uniformlySmooth (hW : IsOpen W) (Dq : ℕ → P → CoordJet d)
    (hinv : ∀ a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).1⁻¹ a b))
    (hdG : ∀ l a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.1 l a b))
    (k a b : Fin d) :
    EventuallyUniformlySmoothOn W (fun n p => jetChristoffel (Dq n p) k a b) := by
  refine (EventuallyUniformlySmoothOn.sum hW Finset.univ fun l _ => (hinv k l).mul hW
    ((((hdG a b l).add hW (hdG b a l)).sub hW (hdG l a b)).const_mul hW (1 / 2))).congr
    fun n p => ?_
  simp only [jetChristoffel]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The coordinate Hessian of uniformly smooth jets is uniformly smooth. -/
theorem jetHess_uniformlySmooth (hW : IsOpen W) (Dq : ℕ → P → CoordJet d)
    (hinv : ∀ a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).1⁻¹ a b))
    (hdG : ∀ l a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.1 l a b))
    (hdq : ∀ a, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.2.1 a))
    (hd2q : ∀ a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.2.2 a b))
    (a b : Fin d) :
    EventuallyUniformlySmoothOn W (fun n p => jetHess (Dq n p) a b) :=
  ((hd2q a b).sub hW (EventuallyUniformlySmoothOn.sum hW Finset.univ fun k _ =>
    (hdq k).mul hW (jetChristoffel_uniformlySmooth hW Dq hinv hdG k a b))).congr
    fun _ _ => rfl

/-- **The Hessian defect of uniformly smooth jets is uniformly smooth.** -/
theorem jetDefectNormSq_uniformlySmooth (hW : IsOpen W) {k : ℕ} (Dq : ℕ → P → CoordJet d)
    (Dy : ℕ → P → Fin k → CoordJet d)
    (hinv : ∀ a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).1⁻¹ a b))
    (hG : ∀ a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).1 a b))
    (hdG : ∀ l a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.1 l a b))
    (hdq : ∀ a, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.2.1 a))
    (hd2q : ∀ a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.2.2 a b))
    (hdy : ∀ j a, EventuallyUniformlySmoothOn W (fun n p => (Dy n p j).2.2.1 a)) :
    EventuallyUniformlySmoothOn W (fun n p => jetDefectNormSq (Dq n p) (Dy n p)) := by
  have hE : ∀ a b, EventuallyUniformlySmoothOn W
      (fun n p => jetDefectEntry (Dq n p) (Dy n p) a b) := fun a b =>
    ((jetHess_uniformlySmooth hW Dq hinv hdG hdq hd2q a b).sub hW (((hG a b).sub hW
      (EventuallyUniformlySmoothOn.sum hW Finset.univ fun j _ =>
        (hdy j a).mul hW (hdy j b))).const_mul hW 2)).congr fun _ _ => rfl
  refine (EventuallyUniformlySmoothOn.sum hW Finset.univ fun a _ =>
    EventuallyUniformlySmoothOn.sum hW Finset.univ fun b _ =>
    EventuallyUniformlySmoothOn.sum hW Finset.univ fun a' _ =>
    EventuallyUniformlySmoothOn.sum hW Finset.univ fun b' _ =>
      ((((hinv a a').mul hW (hinv b b')).mul hW (hE a b)).mul hW (hE a' b'))).congr
    fun _ _ => rfl

/-- The squared gradient norm of uniformly smooth jets is uniformly smooth. -/
theorem jetGradSq_uniformlySmooth (hW : IsOpen W) (Dq : ℕ → P → CoordJet d)
    (hinv : ∀ a b, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).1⁻¹ a b))
    (hdq : ∀ a, EventuallyUniformlySmoothOn W (fun n p => (Dq n p).2.2.1 a)) :
    EventuallyUniformlySmoothOn W (fun n p => jetGradSq (Dq n p)) :=
  (EventuallyUniformlySmoothOn.sum hW Finset.univ fun a _ =>
    EventuallyUniformlySmoothOn.sum hW Finset.univ fun b _ =>
      ((hdq a).mul hW (hinv a b)).mul hW (hdq b)).congr fun _ _ => rfl

end JetAlgebra

section GradFormula

open ChartFormula DifferentialGeometry.Geometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The squared gradient norm through a local diffeomorphism.** At a point `w` where
`Ψ : ℝ^d → M` is smooth with invertible pulled back metric matrix `G` (`d = dim M`),
`|∇f|²(Ψ w) = G^{ab} ∂_a(f ∘ Ψ) ∂_b(f ∘ Ψ)`. -/
theorem chartGradSqFormula (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → M} {f : M → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hd : d = Module.finrank ℝ E) (hΨ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ w)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hdet : (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w).1.det ≠ 0) :
    h.inner (Ψ w) (gradientFun h f (Ψ w)) (gradientFun h f (Ψ w)) =
      jetGradSq (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w) := by
  set D := coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w with hD
  set g₀ : E →L[ℝ] E →L[ℝ] ℝ := h.inner (Ψ w) with hg₀
  obtain ⟨b, hb⟩ := exists_basis_of_det (E := E)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E) g₀ hd hdet
  have hgram : gram g₀ b = D.1 := by
    ext i j
    simp only [gram, Matrix.of_apply, hb]
    rfl
  have hdf : ∀ i, mvfderiv (I := 𝓘(ℝ, E)) f (Ψ w)
      (b i : TangentSpace 𝓘(ℝ, E) (Ψ w)) = D.2.2.1 i := by
    intro i
    have hc := congrArg (fun T => T (basisVec i)) (mvfderiv_comp (f := Ψ) (g := f) w
      (hf.contMDiffAt.mdifferentiableAt (by simp)) (hΨ.mdifferentiableAt (by simp)))
    rw [mvfderiv_eq_fderiv] at hc
    simp only [hD, coordJet]
    change _ = (fderiv ℝ (f ∘ Ψ) w) (basisVec i)
    rw [hb i]
    exact hc.symm
  have hdet' : (gram g₀ b).det ≠ 0 := by
    rw [hgram]
    exact hdet
  have key := sum_gram_inv_self g₀ (h.symm (Ψ w)) (h.pos (Ψ w)) b hdet'
    (mvfderiv (I := 𝓘(ℝ, E)) f (Ψ w) : E →L[ℝ] ℝ) (gradientFun h f (Ψ w))
  have e1 : ∀ l, g₀ (gradientFun h f (Ψ w)) (b l) = D.2.2.1 l := fun l =>
    (inner_gradientFun h f (Ψ w) (b l)).trans (hdf l)
  have e2 : g₀ (gradientFun h f (Ψ w)) (gradientFun h f (Ψ w)) =
      mvfderiv (I := 𝓘(ℝ, E)) f (Ψ w) (gradientFun h f (Ψ w)) :=
    inner_gradientFun h f (Ψ w) _
  calc h.inner (Ψ w) (gradientFun h f (Ψ w)) (gradientFun h f (Ψ w))
      = mvfderiv (I := 𝓘(ℝ, E)) f (Ψ w) (gradientFun h f (Ψ w)) := e2
    _ = _ := key.symm
    _ = ∑ k, ∑ l, D.2.2.1 k * D.1⁻¹ k l * D.2.2.1 l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          congrArg₂ (· * ·) (congrArg₂ (· * ·) (hdf k) (by rw [hgram])) (e1 l)
    _ = jetGradSq D := rfl

end GradFormula

namespace LimitRow

variable {Y : ℝ}

/-- **Volume comparison under a curvature bound.** If `|Rm| ≤ B` on `A` between the times
`s₀` and `s`, then `dg_{s₀} ≤ √(exp(2 n² B |s - s₀|)ⁿ) dg_s` on `A`. -/
theorem sliceVolume_restrict_le (Z : LimitRow.{u} E Y) {A : Set Z.M} (hA : MeasurableSet A)
    {s₀ s B : ℝ} (hJ : Icc (min s₀ s) (max s₀ s) ⊆ Z.D.carrier)
    (hRm : ∀ τ ∈ Icc (min s₀ s) (max s₀ s), ∀ x ∈ A,
      CheegerGromovCompactness.curvDerivNorm 0 (Z.S.base.metric τ) x ≤ B) :
    (sliceVolume Z.S.base.metric s₀).restrict A ≤
      ENNReal.ofReal (Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * B) *
        |s - s₀|) ^ Module.finrank ℝ E)) • (sliceVolume Z.S.base.metric s).restrict A := by
  rcases eq_or_ne s₀ s with rfl | hne
  · simp
  have h12 : min s₀ s < max s₀ s := min_lt_max.mpr hne
  have hflow : RicciFlow.Geometry.IsRicciFlowOn Z.S.base.metric (Icc (min s₀ s) (max s₀ s)) :=
    ⟨fun c hc d hd _ => metricFamilyLocallySmoothOn_of_locallySmoothOn
        Z.flow.metric_local_extension ((Icc_subset_Icc hc.1 hd.2).trans hJ),
      fun τ hτ x v w => (Z.flow.equation τ (hJ hτ) x v w).mono hJ⟩
  set Q := Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * B) * |s - s₀|) with hQ
  have hlen : max s₀ s - min s₀ s = |s - s₀| := max_sub_min_eq_abs _ _
  have hdens : ∀ x ∈ A, riemannianVolumeDensity (Z.S.base.metric s) (Z.S.base.metric s₀) x ≤
      Real.sqrt (Q ^ Module.finrank ℝ E) := by
    intro x hx
    refine riemannianVolumeDensity_le_of_inner_le _ _ (Real.exp_pos _) x fun v => ?_
    have h := RicciFlow.Geometry.ChartCutoff.metric_inner_le_of_curvDerivNorm_le
      Z.S.base.metric hflow h12 subset_rfl (fun τ hτ => hRm τ hτ x hx)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ v
    rwa [hlen] at h
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
  have hvol : sliceVolume Z.S.base.metric s₀ = (sliceVolume Z.S.base.metric s).withDensity
      (fun x => ENNReal.ofReal
        (riemannianVolumeDensity (Z.S.base.metric s) (Z.S.base.metric s₀) x)) :=
    riemannianVolumeMeasure_eq_withDensity _ _
  rw [hvol, withDensity_apply _ (hS.inter hA)]
  calc ∫⁻ x in S ∩ A, ENNReal.ofReal
          (riemannianVolumeDensity (Z.S.base.metric s) (Z.S.base.metric s₀) x)
          ∂sliceVolume Z.S.base.metric s
      ≤ ∫⁻ _ in S ∩ A, ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))
          ∂sliceVolume Z.S.base.metric s :=
        setLIntegral_mono' (hS.inter hA) fun x hx => ENNReal.ofReal_le_ofReal (hdens x hx.2)
    _ = _ := setLIntegral_const _ _

/-- The kernel density is continuous in space at earlier times. -/
theorem kernel_continuous (Z : LimitRow.{u} E Y) {s : ℝ}
    (hs : s ∈ Ico (splittingStart Z.T Z.tolerance 1) Z.T) :
    Continuous fun x => Z.K Z.p Z.T x s := by
  have h := (Z.heatKernel.smooth.contMDiffOn_fixed_pole le_rfl Z.p).continuousOn
  exact h.comp_continuous (Continuous.prodMk_right s) fun x => ⟨hs, mem_univ x⟩

/-- A local conjugate integral as a Riemannian integral of the weighted integrand. -/
theorem setLIntegral_conjugate_eq (Z : LimitRow.{u} E Y) {s : ℝ}
    (hs : s ∈ Ico (splittingStart Z.T Z.tolerance 1) Z.T) {A : Set Z.M} (hA : MeasurableSet A)
    (D : Z.M → ℝ) (hD : ∀ x, 0 ≤ D x) :
    ∫⁻ x in A, ENNReal.ofReal (D x) ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s =
      ∫⁻ x in A, ENNReal.ofReal (D x * Z.K Z.p Z.T x s) ∂sliceVolume Z.S.base.metric s := by
  have hmeas : Measurable fun x => ENNReal.ofReal (Z.K Z.p Z.T x s) :=
    ENNReal.measurable_ofReal.comp (Z.kernel_continuous hs).measurable
  rw [conjugateKernelMeasure_of_lt _ _ hs.2, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hD x), mul_comm]

/-- Under a density floor `c₀` the Riemannian volume of a set is at most `c₀⁻¹`. -/
theorem sliceVolume_le_of_kernel_ge (Z : LimitRow.{u} E Y) {s : ℝ}
    (hs : s ∈ Ico (splittingStart Z.T Z.tolerance 1) Z.T) {A : Set Z.M} (hA : MeasurableSet A)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hK : ∀ x ∈ A, c₀ ≤ Z.K Z.p Z.T x s) :
    sliceVolume Z.S.base.metric s A ≤ ENNReal.ofReal c₀⁻¹ := by
  have hpr := Z.heatKernel.isProbabilityMeasure_conjugate hs.1 hs.2.le le_rfl Z.p
  have h1 : ENNReal.ofReal c₀ * sliceVolume Z.S.base.metric s A ≤ 1 := by
    calc ENNReal.ofReal c₀ * sliceVolume Z.S.base.metric s A
        = ∫⁻ _ in A, ENNReal.ofReal c₀ ∂sliceVolume Z.S.base.metric s := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (Z.K Z.p Z.T x s) ∂sliceVolume Z.S.base.metric s :=
          setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hK x hx)
      _ = conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s A := by
          rw [conjugateKernelMeasure_of_lt _ _ hs.2, withDensity_apply _ hA]
      _ ≤ 1 := prob_le_one
  calc sliceVolume Z.S.base.metric s A
      = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * sliceVolume Z.S.base.metric s A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le),
          inv_mul_cancel₀ hc₀.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c₀⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

end LimitRow

/-! ## Space-time chart data from the cores -/

section ChartData

open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Heat.Evolving.Pseudolocality

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- **Space-time chart data.** Over the two parabolic interior cores and the Shi-type core, on
a window `(-ρ, ρ) × U` the coordinate metric family, the kernel density and the coordinates,
read through `chartᵢ ∘ c.symm`, are uniformly smooth, the metric family is uniformly
elliptic, and the density has a positive floor. This is the space-time content of the proofs
of `SliceConvergence.kernel_chart_uniformlySmooth` and
`strongSplittingSliceCoordinateBound_of_children` before restriction to `σ = 0`. -/
theorem SliceConvergence.chart_spacetime_data {k : ℕ}
    (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E)
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) (hφ : StrictMono φ) (ht : t < 0)
    (hd : d = Module.finrank ℝ E) (L : SliceConvergence X φ t g)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUo : IsOpen U) (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ -t / 2 ∧
      (∀ᶠ i in atTop, Icc ((X (φ i)).T + t - ρ) ((X (φ i)).T + t + ρ) ⊆
        Ioo (splittingStart (X (φ i)).T (X (φ i)).tolerance 1)
          (splittingEnd (X (φ i)).T (X (φ i)).tolerance 1)) ∧
      EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ (U ×ˢ univ))
        (fun i => chartMetricFamily (X (φ i)).S.base.metric ((X (φ i)).T + t)
          (fun w => L.chart i (c.symm w))) ∧
      (∀ Q, IsCompact Q → Q ⊆ Ioo (-ρ) ρ ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
        ∀ p ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ chartMetricFamily (X (φ i)).S.base.metric
          ((X (φ i)).T + t) (fun w => L.chart i (c.symm w)) (p.1, p.2, v, v)) ∧
      EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ U) (fun i p =>
        (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i (c.symm p.2))
          ((X (φ i)).T + t + p.1)) ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, ∀ p ∈ Ioo (-ρ) ρ ×ˢ U,
        c₀ ≤ (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i (c.symm p.2))
          ((X (φ i)).T + t + p.1)) ∧
      ∀ a, EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ U) (fun i p =>
        y (φ i) a ((X (φ i)).T + t + p.1) (L.chart i (c.symm p.2))) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  have hlimφ : Tendsto (fun i => (X (φ i)).tolerance) atTop (𝓝 0) :=
    hlim.comp hφ.tendsto_atTop
  set S : Set N := c.symm '' closure U with hSdef
  have hSc : IsCompact S := hUc.image_of_continuousOn (c.continuousOn_symm.mono hUt)
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower S hSc
  obtain ⟨ηd, hηd, c₀, hc₀, hdens⟩ := L.density_lower S hSc
  set ρ : ℝ := min (min (r₀ / 2) ηd) (min 1 (-t / 2)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min (half_pos hr₀) hηd) (lt_min one_pos (by linarith))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρt : ρ ≤ -t / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ ηd := (min_le_left _ _).trans (min_le_right _ _)
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρsqt : ρ ^ 2 ≤ -t / 2 := hsq.trans hρt
  have hρsqη : ρ ^ 2 ≤ ηd := hsq.trans hρη
  -- the auxiliary band parameter of Prop 12.21
  set e : ℝ := min (1 / 2) (min (-t / 2) (-(2 * t))⁻¹) with hedef
  have h2t : 0 < -(2 * t) := by linarith
  have he0 : 0 < e := lt_min (by norm_num) (lt_min (by linarith) (inv_pos.mpr h2t))
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have he2 : (2 : ℝ) ≤ e⁻¹ :=
    (le_inv_comm₀ he0 (by norm_num)).mp ((min_le_left _ _).trans (by norm_num))
  have he3 : e ≤ -t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he4 : -(2 * t) ≤ e⁻¹ :=
    (le_inv_comm₀ he0 h2t).mp ((min_le_right _ _).trans (min_le_right _ _))
  set Φ : ∀ i, EuclideanSpace ℝ (Fin d) → (X (φ i)).M := fun i w => L.chart i (c.symm w)
    with hΦ
  have hsm : ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z :=
    L.eventually_chart_contMDiffAt hc hUt hUc
  have hinj : ∀ᶠ i in atTop, InjOn (Φ i) (closure U) := L.eventually_chart_injOn hUt hUc
  have hwin := LimitRow.eventually_window_subset_band hlimφ ht hρsqt
  have hD : ∀ᶠ i in atTop, Icc ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ⊆
      (X (φ i)).D.carrier :=
    hwin.mono fun i hi => (hi.trans Ioo_subset_Icc_self).trans
      (X (φ i)).band_subset_carrier
  have hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ∀ σ ∈ Icc ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2),
        Real.sqrt (normSq0S ((X (φ i)).S.base.metric σ) (Φ i z) 4
          ((X (φ i)).S.base.rm04 σ (Φ i z))) ≤ A := by
    refine ⟨(r₀ / 2)⁻¹ ^ 2, ?_⟩
    filter_upwards [hrad, hD] with i hi hiD z hz σ hσ
    have hz' : c.symm z ∈ S := ⟨z, hz, rfl⟩
    have hcr : IsCurvatureRadius (X (φ i)).S (L.chart i (c.symm z)) ((X (φ i)).T + t)
        (r₀ / 2) :=
      isCurvatureRadius_of_lt _ (half_pos hr₀)
        (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le (hi _ hz'))
    have hρsqr : ρ ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ hρ.le hρr 2
    have hσ2 : |σ - ((X (φ i)).T + t)| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    exact hcr.2 σ (hiD hσ) hσ2 _ ((le_of_eq (riemannianEDistOf_self _ _)).trans_lt
      (ENNReal.ofReal_pos.mpr (half_pos hr₀)))
  obtain ⟨hmet, hell⟩ := hshi Y (fun i => X (φ i)) (fun i => (X (φ i)).T + t) ρ d Φ U
    c.target (sliceMetricCoord g c) hd hρ hUo hUc c.open_target hUt hD hsm hinj
    (sliceMetricCoord_contDiffOn g hc) (fun z hz v hv => sliceMetricCoord_pos g hc hz hv)
    (fun p => L.metric_converges c hc _ hUt hUc p) hcurv
  -- the kernel
  have hconj : ∀ᶠ i in atTop,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry fun τ x => (X (φ i)).K (X (φ i)).p (X (φ i)).T x τ)
        (Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ×ˢ univ) ∧
      ∀ σ ∈ Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2), ∀ x,
        HasDerivAt (fun τ => (X (φ i)).K (X (φ i)).p (X (φ i)).T x τ)
          (-sliceLaplacian (X (φ i)).S.base.metric σ
              (fun z => (X (φ i)).K (X (φ i)).p (X (φ i)).T z σ) x +
            metricScalarAt ((X (φ i)).S.base.metric σ) x *
              (X (φ i)).K (X (φ i)).p (X (φ i)).T x σ) σ := by
    filter_upwards [hwin] with i hi
    set Z := X (φ i) with hZ
    have ho := splitting_time_order (T := Z.T) Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos
    have hsub : Ioo (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) ⊆
        Ico (splittingStart Z.T Z.tolerance 1) Z.T := fun σ hσ =>
      ⟨(hi (Ioo_subset_Icc_self hσ)).1.le, (hi (Ioo_subset_Icc_self hσ)).2.trans ho.2⟩
    refine ⟨(Z.heatKernel.smooth.contMDiffOn_fixed_pole le_rfl Z.p).mono
      (prod_mono hsub subset_rfl), fun σ hσ x => ?_⟩
    have hσ' := hsub hσ
    have hσa : splittingStart Z.T Z.tolerance 1 < σ := (hi (Ioo_subset_Icc_self hσ)).1
    have h := ricci_kernel_adjoint Z.S Z.isSolutionOn Z.start_lt Z.window Z.regularSlab
      Z.locallySmooth Z.heatKernel ⟨Z.start_lt, le_rfl⟩ hσ' Z.p x
    exact h.hasDerivAt (Icc_mem_nhds hσa hσ'.2)
  have hL1 : ∀ K' ⊆ U, IsCompact K' → ∃ B : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Ioo (-ρ ^ 2) (ρ ^ 2),
      ∫⁻ x in Φ i '' K', ENNReal.ofReal
          |(X (φ i)).K (X (φ i)).p (X (φ i)).T x ((X (φ i)).T + t + σ)|
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).M
          ((X (φ i)).S.base.metric ((X (φ i)).T + t + σ)) ≤ ENNReal.ofReal B := by
    intro K' _ _
    refine ⟨1, ?_⟩
    filter_upwards [hwin] with i hi σ hσ
    set Z := X (φ i) with hZ
    have ho := splitting_time_order (T := Z.T) Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos
    have hτw : Z.T + t + σ ∈ Icc (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    exact Z.kernel_setLIntegral_abs_le ⟨(hi hτw).1.le, (hi hτw).2.trans ho.2⟩ _
  have hK := hcore (fun i => (X (φ i)).M) (fun i => (X (φ i)).S.base.metric)
    (fun i => (X (φ i)).T + t) (ρ ^ 2)
    (fun i τ x => (X (φ i)).K (X (φ i)).p (X (φ i)).T x τ) d Φ U hd hUo hρ2
    (hsm.mono fun i hi z hz => (hi z (subset_closure hz)).contMDiffWithinAt)
    (fun K' hK'U _ => hinj.mono fun i hi => hi.mono (hK'U.trans subset_closure))
    hmet hell hconj hL1
  -- the coordinates
  have hY : ∀ a, EventuallyUniformlySmoothOn (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) (fun i p =>
      y (φ i) a ((X (φ i)).T + t + p.1) (Φ i p.2)) := by
    intro a
    have hheq : ∀ᶠ i in atTop,
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y (φ i) a))
          (Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ×ˢ univ) ∧
        ∀ σ ∈ Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2), ∀ x,
          HasDerivAt (fun τ => y (φ i) a τ x)
            (sliceLaplacian (X (φ i)).S.base.metric σ (y (φ i) a σ) x) σ := by
      filter_upwards [hwin] with i hi
      refine ⟨((hy (φ i)).smooth a).mono (prod_mono
        (Ioo_subset_Icc_self.trans (hi.trans Ioo_subset_Icc_self)) subset_rfl),
        fun σ hσ x => ?_⟩
      have hσb := hi (Ioo_subset_Icc_self hσ)
      exact ((hy (φ i)).heat a σ (Ioo_subset_Icc_self hσb) x).hasDerivAt
        (Icc_mem_nhds hσb.1 hσb.2)
    have hL2 : ∀ K' ⊆ U, IsCompact K' → ∃ B : ℝ, ∀ᶠ i in atTop,
        ∀ σ ∈ Ioo (-ρ ^ 2) (ρ ^ 2),
        ∫⁻ x in Φ i '' K', ENNReal.ofReal (y (φ i) a ((X (φ i)).T + t + σ) x ^ 2)
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).M
            ((X (φ i)).S.base.metric ((X (φ i)).T + t + σ)) ≤ ENNReal.ofReal B := by
      intro K' hK'U hK'
      refine ⟨c₀⁻¹ * (4 * (1 - t)), ?_⟩
      filter_upwards [hwin, hdens, hsm, hlimφ.eventually (ge_mem_nhds
        (show (0 : ℝ) < e ^ 2 / 2 by positivity))] with i hi hid his hie σ hσ
      set Z := X (φ i) with hZ
      have hτw : Z.T + t + σ ∈ Icc (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) :=
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hτb := hi hτw
      have hτe : Z.T + t + σ ∈ Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) := by
        simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
        constructor <;> linarith [hσ.1, hσ.2]
      have hcont : ContinuousOn (Φ i) K' := fun z hz =>
        (his z (subset_closure (hK'U hz))).continuousAt.continuousWithinAt
      have hA : MeasurableSet (Φ i '' K') :=
        (hK'.image_of_continuousOn hcont).isClosed.measurableSet
      have hKd : ∀ x ∈ Φ i '' K', c₀ ≤ Z.K Z.p Z.T x (Z.T + t + σ) := by
        rintro _ ⟨z, hz, rfl⟩
        exact hid σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (c.symm z)
          ⟨z, subset_closure (hK'U hz), rfl⟩
      have h := Z.setLIntegral_sq_le (hy (φ i)) a ⟨he0, he1⟩ hie he2 hτe
        (Ioo_subset_Icc_self hτb) hA hc₀ hKd
      refine h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc₀.le)))
      have htol := Z.tolerance_mem
      have h1 : Z.T - (Z.T + t + σ) ≤ 1 - t := by linarith [hσ.1]
      have h2 : 0 ≤ Z.T - (Z.T + t + σ) := by linarith [hσ.2]
      have h3 : 1 + Z.tolerance ≤ 2 := by linarith [htol.2]
      nlinarith [mul_le_mul h1 h3 (by linarith [htol.1]) (by linarith)]
    exact hheat (fun i => (X (φ i)).M) (fun i => (X (φ i)).S.base.metric)
      (fun i => (X (φ i)).T + t) (ρ ^ 2) (fun i => y (φ i) a) d Φ U hd hUo hρ2
      (hsm.mono fun i hi z hz => (hi z (subset_closure hz)).contMDiffWithinAt)
      (fun K' hK'U _ => hinj.mono fun i hi => hi.mono (hK'U.trans subset_closure))
      hmet hell hheq hL2
  refine ⟨ρ ^ 2, hρ2, hρsqt, hwin, hmet, hell, hK, ⟨c₀, hc₀, ?_⟩, hY⟩
  filter_upwards [hdens] with i hi p hp
  exact hi p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ (c.symm p.2)
    ⟨p.2, subset_closure hp.2, rfl⟩

end ChartData

/-! ## The pointwise child and the glue -/

variable (E) in
/-- **Child (uniform time equicontinuity of the weighted defect at chart points).** In the
setting of `AlmostConeSliceDefectSliceEquicontinuityStatement`, write
`hᵢ(σ, x) = Dᵢ(T + t + σ, x) K(p, T; x, T + t + σ)`. For every compact `K ⊆ N`, the values
`hᵢ(0, Φᵢ z)`, `z ∈ K`, are eventually bounded, and for every `ε > 0` there is `η > 0` with
`hᵢ(0, Φᵢ z) ≤ hᵢ(σ, Φᵢ z) + ε` for `|σ| ≤ η`, `z ∈ K`, eventually in `i`.

Source: Bamler III (arXiv:2009.03243v2), proof of `Thm_limit_from_almost_cone` (line 5785),
"standard local derivative estimates". Why true: cover `K` by finitely many chart
neighbourhoods. In a chart the two-sided curvature-radius floor of `SliceConvergence`, the
Shi-type core `RicciFlowChartMetricFamilyBoundStatement` and the two parabolic interior cores
(with the density floor on the time window and the Gaussian `L²` bound of Prop 12.21) bound
every space-time derivative of the coordinate metrics, of the kernel density, of its
logarithm and of the coordinates, uniformly in `i`, on compacta of `(-ρ², ρ²) × U`. The
defect at `Φᵢ w` is a fixed continuous function of the coordinate `2`-jets at an invertible
metric matrix (`chartRadialHessDefectFormula` and its gradient analogue), the jets stay in a
compact set of jets with metric part `≥ λ`, and they are uniformly Lipschitz in `σ`; uniform
continuity on that compact set gives the claim. -/
def AlmostConeSliceWeightedDefectEquicontinuityStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ D : ∀ i, ℝ → (X i).M → ℝ,
      (D = (fun i => (X i).radialHessDefect (y i)) ∨
        D = (fun i => (X i).radialEnergyDefect (y i))) →
      ∀ K : Set N, IsCompact K →
        (∃ M₀ : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
          D (φ i) ((X (φ i)).T + t) (L.chart i z) *
            (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i z) ((X (φ i)).T + t) ≤ M₀) ∧
        ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ K,
          D (φ i) ((X (φ i)).T + t) (L.chart i z) *
              (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i z) ((X (φ i)).T + t) ≤
            D (φ i) ((X (φ i)).T + t + σ) (L.chart i z) *
              (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i z) ((X (φ i)).T + t + σ) + ε

/-- **`AlmostConeSliceDefectSliceEquicontinuityStatement`, over the pointwise child.** With
`A = Φᵢ(K)`, `Fᵢ(σ) = ∫_A hᵢ(σ) dg_{T+t+σ}`; the curvature-radius floor gives
`dg_{T+t} ≤ (1 + δ) dg_{T+t+σ}` on `A` (`LimitRow.sliceVolume_restrict_le`) and the density
floor gives `|A|_{g_{T+t+σ}} ≤ c₀⁻¹`, so
`Fᵢ(0) ≤ (1 + δ) ∫_A hᵢ(0) dg_{T+t+σ} ≤ Fᵢ(σ) + ε' c₀⁻¹ + δ M₀ c₀⁻¹`. -/
theorem almostConeSliceDefectSliceEquicontinuity_of_weighted (k : ℕ)
    (hW : AlmostConeSliceWeightedDefectEquicontinuityStatement.{u} E k) :
    AlmostConeSliceDefectSliceEquicontinuityStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L D hD K hK ε hε
  obtain ⟨⟨M₀, hM₀⟩, hEq⟩ := hW Y X y hlim hy φ hφ t ht d N g hd L D hD K hK
  obtain ⟨ηd, hηd, c₀, hc₀, hdens⟩ := L.density_lower K hK
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower K hK
  set M : ℝ := max M₀ 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  set Bc : ℝ := (r₀ / 2)⁻¹ ^ 2 with hBc
  set f : ℝ → ℝ := fun σ => Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Bc) *
    |σ|) ^ Module.finrank ℝ E) with hfdef
  have hfc : Continuous f := by
    simp only [hfdef]
    fun_prop
  have hf0 : f 0 = 1 := by simp [hfdef]
  set δ : ℝ := ε * c₀ / (2 * (M + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨ηf, hηf, hfη⟩ : ∃ ηf > 0, ∀ σ : ℝ, |σ| < ηf → f σ < 1 + δ := by
    obtain ⟨e, he, h⟩ := Metric.continuousAt_iff.mp (hfc.continuousAt (x := 0)) δ hδ
    refine ⟨e, he, fun σ hσ => ?_⟩
    have h1 := @h σ (by rw [Real.dist_eq, sub_zero]; exact hσ)
    rw [hf0, Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  obtain ⟨ηA, hηA, hA⟩ := hEq (ε * c₀ / 2) (by positivity)
  have hnt : 0 < -t := neg_pos.mpr ht
  set ρ : ℝ := min 1 (-t / 2) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (half_pos hnt)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρsq : ρ ^ 2 ≤ -t / 2 := (by nlinarith : ρ ^ 2 ≤ ρ).trans (min_le_right _ _)
  set η₀ : ℝ := min (min ηA ηd) (min (ηf / 2) (min ((r₀ / 2) ^ 2) (ρ ^ 2))) with hη₀def
  have hη₀ : 0 < η₀ := lt_min (lt_min hηA hηd)
    (lt_min (half_pos hηf) (lt_min (by positivity) (by positivity)))
  have hη₀A : η₀ ≤ ηA := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀d : η₀ ≤ ηd := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀f : η₀ ≤ ηf / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀r : η₀ ≤ (r₀ / 2) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀ρ : η₀ ≤ ρ ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η₀, hη₀, ?_⟩
  have hlimφ : Tendsto (fun i => (X (φ i)).tolerance) atTop (𝓝 0) :=
    hlim.comp hφ.tendsto_atTop
  filter_upwards [hM₀, hA, hdens, hrad, LimitRow.eventually_window_subset_band hlimφ ht hρsq,
    L.exhausts K hK] with i hiM hiA hid hir hiw hiK σ hσ
  set Z := X (φ i) with hZ
  have ho := splitting_time_order (T := Z.T) Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos
  have hwin : ∀ τ, Z.T + t - η₀ ≤ τ → τ ≤ Z.T + t + η₀ →
      τ ∈ Ioo (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) :=
    fun τ h1 h2 => hiw ⟨by linarith, by linarith⟩
  have hs₀ : Z.T + t ∈ Ico (splittingStart Z.T Z.tolerance 1) Z.T :=
    ⟨(hwin _ (by linarith) (by linarith)).1.le, (hwin _ (by linarith) (by linarith)).2.trans ho.2⟩
  have hs : Z.T + t + σ ∈ Ico (splittingStart Z.T Z.tolerance 1) Z.T :=
    ⟨(hwin _ (by linarith [hσ.1]) (by linarith [hσ.2])).1.le,
      (hwin _ (by linarith [hσ.1]) (by linarith [hσ.2])).2.trans ho.2⟩
  have hDZ : D (φ i) = Z.radialHessDefect (y (φ i)) ∨
      D (φ i) = Z.radialEnergyDefect (y (φ i)) := by
    rcases hD with h | h <;> [left; right] <;> rw [h]
  have hnn := Z.radialDefect_nonneg (D (φ i)) hDZ
  have hKc : ContinuousOn (L.chart i) K := (L.chart_smooth i).continuousOn.mono hiK
  have hAm : MeasurableSet (L.chart i '' K) :=
    (hK.image_of_continuousOn hKc).isClosed.measurableSet
  rw [Z.setLIntegral_conjugate_eq hs₀ hAm _ (hnn _), Z.setLIntegral_conjugate_eq hs hAm _ (hnn _)]
  set A := L.chart i '' K with hAdef
  set h₀ : Z.M → ℝ := fun x => D (φ i) (Z.T + t) x * Z.K Z.p Z.T x (Z.T + t) with hh₀
  set hσf : Z.M → ℝ := fun x => D (φ i) (Z.T + t + σ) x * Z.K Z.p Z.T x (Z.T + t + σ)
    with hhσ
  set vs := sliceVolume Z.S.base.metric (Z.T + t + σ) with hvs
  -- the time interval between the two slices
  have hmin : Z.T + t - η₀ ≤ min (Z.T + t) (Z.T + t + σ) :=
    le_min (by linarith) (by linarith [hσ.1])
  have hmax : max (Z.T + t) (Z.T + t + σ) ≤ Z.T + t + η₀ :=
    max_le (by linarith) (by linarith [hσ.2])
  have hJ : Icc (min (Z.T + t) (Z.T + t + σ)) (max (Z.T + t) (Z.T + t + σ)) ⊆ Z.D.carrier :=
    fun τ hτ => Z.band_subset_carrier
      (Ioo_subset_Icc_self (hwin τ (hmin.trans hτ.1) (hτ.2.trans hmax)))
  have hRm : ∀ τ ∈ Icc (min (Z.T + t) (Z.T + t + σ)) (max (Z.T + t) (Z.T + t + σ)),
      ∀ x ∈ A, CheegerGromovCompactness.curvDerivNorm 0 (Z.S.base.metric τ) x ≤ Bc := by
    rintro τ hτ _ ⟨z, hz, rfl⟩
    have hcr : IsCurvatureRadius Z.S (L.chart i z) (Z.T + t) (r₀ / 2) :=
      isCurvatureRadius_of_lt _ (half_pos hr₀)
        (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le (hir z hz))
    have hτ2 : |τ - (Z.T + t)| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hmin.trans hτ.1, hτ.2.trans hmax]
    have h := hcr.2 τ (hJ hτ) hτ2 _ ((le_of_eq (riemannianEDistOf_self _ _)).trans_lt
      (ENNReal.ofReal_pos.mpr (half_pos hr₀)))
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
    rw [← metricRm04_apply]
    exact h
  have hVc := Z.sliceVolume_restrict_le hAm hJ hRm
  rw [show Z.T + t + σ - (Z.T + t) = σ by ring] at hVc
  have hσabs : |σ| < ηf := by
    have : |σ| ≤ η₀ := abs_le.mpr ⟨hσ.1, hσ.2⟩
    linarith
  have hfσ : f σ ≤ 1 + δ := (hfη σ hσabs).le
  have hVA : vs A ≤ ENNReal.ofReal c₀⁻¹ := by
    refine Z.sliceVolume_le_of_kernel_ge hs hAm hc₀ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hid σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ z hz
  have hX1 : ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂vs ≤
      (∫⁻ x in A, ENNReal.ofReal (hσf x) ∂vs) + ENNReal.ofReal (ε * c₀ / 2) * vs A := by
    calc ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂vs
        ≤ ∫⁻ x in A, (ENNReal.ofReal (hσf x) + ENNReal.ofReal (ε * c₀ / 2)) ∂vs := by
          refine setLIntegral_mono' hAm fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := hx
          have hp : 0 ≤ hσf (L.chart i z) :=
            mul_nonneg (hnn _ _) (Z.heatKernel.positive _ _ hs.1 hs.2 le_rfl _ _).le
          rw [← ENNReal.ofReal_add hp (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (hiA σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ z hz)
      _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hX2 : ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂vs ≤ ENNReal.ofReal M * vs A := by
    calc ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂vs ≤ ∫⁻ _ in A, ENNReal.ofReal M ∂vs := by
          refine setLIntegral_mono' hAm fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := hx
          exact ENNReal.ofReal_le_ofReal ((hiM z hz).trans (le_max_left _ _))
      _ = _ := setLIntegral_const _ _
  have hV : ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂sliceVolume Z.S.base.metric (Z.T + t) ≤
      ENNReal.ofReal (f σ) * ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂vs := by
    calc ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂sliceVolume Z.S.base.metric (Z.T + t)
        ≤ ∫⁻ x, ENNReal.ofReal (h₀ x) ∂(ENNReal.ofReal (f σ) • vs.restrict A) :=
          lintegral_mono' hVc le_rfl
      _ = _ := lintegral_smul_measure _ _
  have e1 : ε * c₀ / 2 * c₀⁻¹ = ε / 2 := by field_simp
  have e2 : δ * (M * c₀⁻¹) = ε / 2 * (M / (M + 1)) := by
    rw [hδdef]
    field_simp
  have e3 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hkey : ε * c₀ / 2 * c₀⁻¹ + δ * (M * c₀⁻¹) ≤ ε := by
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left e3 (half_pos hε).le]
  set X0 := ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂vs with hX0
  set I := ∫⁻ x in A, ENNReal.ofReal (hσf x) ∂vs with hI
  calc ∫⁻ x in A, ENNReal.ofReal (h₀ x) ∂sliceVolume Z.S.base.metric (Z.T + t)
      ≤ ENNReal.ofReal (f σ) * X0 := hV
    _ ≤ ENNReal.ofReal (1 + δ) * X0 := by gcongr
    _ = X0 + ENNReal.ofReal δ * X0 := by
        rw [ENNReal.ofReal_add zero_le_one hδ.le, ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ (I + ENNReal.ofReal (ε * c₀ / 2) * ENNReal.ofReal c₀⁻¹) +
          ENNReal.ofReal δ * (ENNReal.ofReal M * ENNReal.ofReal c₀⁻¹) :=
        add_le_add (hX1.trans (by gcongr))
          (by gcongr; exact hX2.trans (by gcongr))
    _ = I + ENNReal.ofReal (ε * c₀ / 2 * c₀⁻¹ + δ * (M * c₀⁻¹)) := by
        rw [← ENNReal.ofReal_mul (show 0 ≤ ε * c₀ / 2 by positivity), ← ENNReal.ofReal_mul hM,
          ← ENNReal.ofReal_mul hδ.le, add_assoc,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ I + ENNReal.ofReal ε := by gcongr

/-! ## The pointwise child near one point -/

section Local

open RicciFlow.Analysis.Heat.ParabolicInterior DifferentialGeometry.Geometry

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- **The weighted defect near one point.** In the chart of `N` at `z₀`, the defect at
`chartᵢ (c.symm w)` and time `T + t + σ` is `|Hᵢ(σ, w)|` for a uniformly smooth family `Hᵢ`
(the Hessian defect and the energy defect as functions of the coordinate jets of the radial
function, the coordinates and the metric family), and the kernel density is uniformly
smooth; both are then bounded and uniformly Lipschitz in `σ` near `z₀`. -/
theorem SliceConvergence.weighted_defect_local [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E)
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) (hφ : StrictMono φ) (ht : t < 0)
    (hd : d = Module.finrank ℝ E) (L : SliceConvergence X φ t g)
    {D : ∀ i, ℝ → (X i).M → ℝ}
    (hD : D = (fun i => (X i).radialHessDefect (y i)) ∨
      D = (fun i => (X i).radialEnergyDefect (y i))) (z₀ : N) :
    ∃ V ∈ 𝓝 z₀,
      (∃ M₀ : ℝ, ∀ᶠ i in atTop, ∀ z ∈ V,
        D (φ i) ((X (φ i)).T + t) (L.chart i z) *
          (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i z) ((X (φ i)).T + t) ≤ M₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ V,
        D (φ i) ((X (φ i)).T + t) (L.chart i z) *
            (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i z) ((X (φ i)).T + t) ≤
          D (φ i) ((X (φ i)).T + t + σ) (L.chart i z) *
            (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i z) ((X (φ i)).T + t + σ) + ε := by
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hcdef
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z₀
  have hz₀ : z₀ ∈ c.source := mem_chart_source _ z₀
  set w₀ : EuclideanSpace ℝ (Fin d) := c z₀ with hw₀def
  have hw₀ : w₀ ∈ c.target := c.map_source hz₀
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp c.open_target w₀ hw₀
  set U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball w₀ (r / 2) with hUdef
  have hUo : IsOpen U := Metric.isOpen_ball
  have hUcl : closure U ⊆ Metric.closedBall w₀ (r / 2) := Metric.closure_ball_subset_closedBall
  have hUc : IsCompact (closure U) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hUcl
  have hUt : closure U ⊆ c.target :=
    hUcl.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrt)
  obtain ⟨ρ, hρ, hρt, hwin, hmet, hell, hK, ⟨c₀, hc₀, hKlow⟩, hYc⟩ :=
    L.chart_spacetime_data hheat hcore hshi hlim hy hφ ht hd hcA hUo hUc hUt
  have hr2 : 0 < r / 2 := half_pos hr
  -- the sets
  set W' : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Ioo (-(ρ / 2)) (ρ / 2) ×ˢ Metric.ball w₀ (r / 4) with hW'def
  set Qc : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Icc (-(ρ / 2)) (ρ / 2) ×ˢ Metric.closedBall w₀ (r / 4) with hQcdef
  have hW'o : IsOpen W' := isOpen_Ioo.prod Metric.isOpen_ball
  have hW'Q : W' ⊆ Qc := prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hQc : IsCompact Qc := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQcW : Qc ⊆ Ioo (-ρ) ρ ×ˢ U :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (Metric.closedBall_subset_ball (by linarith))
  have hW'W : W' ⊆ Ioo (-ρ) ρ ×ˢ U := hW'Q.trans hQcW
  set Q' : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall w₀ (r / 8) with hQ'def
  have hQ' : IsCompact Q' := isCompact_closedBall _ _
  have hbQ : Icc (-(ρ / 4)) (ρ / 4) ×ˢ Q' ⊆ W' :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (Metric.closedBall_subset_ball (by linarith))
  have hWo : IsOpen (Ioo (-ρ) ρ ×ˢ U) := isOpen_Ioo.prod hUo
  -- the metric family as bilinear forms
  set Φ : ∀ i, EuclideanSpace ℝ (Fin d) → (X (φ i)).M := fun i w => L.chart i (c.symm w)
    with hΦ
  set B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun n σ z =>
    pullbackMetricCoefficients ((X (φ n)).S.base.metric ((X (φ n)).T + t + σ)) (Φ n) z
    with hBdef
  have hB : EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ (U ×ˢ univ))
      (fun n (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B n q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    hmet.congr fun _ _ => rfl
  have hsymm : ∀ᶠ n in atTop, ∀ σ z v v', B n σ z v v' = B n σ z v' v :=
    Eventually.of_forall fun n σ z v v' => by
      simp only [hBdef, pullbackMetricCoefficients_apply]
      exact ((X (φ n)).S.base.metric _).symm _ _ _
  have hinv := euclideanInverseMetricSmooth B ρ U W' Qc hUo hW'o hQc hW'Q hQcW hB hsymm hell
  have hdG := euclideanMetricDerivSmooth B ρ U W' hUo hW'o hW'W hB
  have hO : IsOpen (Ioo (-ρ) ρ ×ˢ (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))))) := isOpen_Ioo.prod (hUo.prod isOpen_univ)
  have hG : ∀ a b, EventuallyUniformlySmoothOn W'
      (fun n q => (coordJet (B n q.1) (fun _ => 0) q.2).1 a b) := fun a b =>
    (hB.comp_slice hO hW'o (basisVec a) (basisVec b)
      (fun q hq => ⟨(hW'W hq).1, (hW'W hq).2, mem_univ _⟩)).congr
      fun n q => by simp [coordJet]
  obtain ⟨lam, hlam, hlamev⟩ := hell Qc hQc hQcW
  -- the radial function on the window
  set Yq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n p =>
    (X (φ n)).radial (y (φ n)) ((X (φ n)).T + t + p.1) (Φ n p.2) with hYqdef
  have hYq : EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ U) Yq := by
    have hf0 := EventuallySmoothBoundedOn.neg_log hWo ⟨hK.1, hK.2⟩ hc₀ hKlow
    have hf : EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ U) (fun n p => -Real.log
        ((X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n (c.symm p.2))
          ((X (φ n)).T + t + p.1))) := ⟨hf0.1, hf0.2⟩
    have hpos : ∀ p ∈ Ioo (-ρ) ρ ×ˢ U, 0 < -t - p.1 := fun p hp => by
      linarith [hp.1.2]
    have ha1 : EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ U)
        (fun n (p : ℝ × EuclideanSpace ℝ (Fin d)) =>
          4 * ((X (φ n)).T - ((X (φ n)).T + t + p.1))) :=
      (EventuallyUniformlySmoothOn.of_contDiffOn' hWo
        (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) => 4 * (-t - p.1))
        (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          4 * (-t - p.1)).contDiffOn).congr fun n p => by ring
    have hlog : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (-t - p.1)))
        (Ioo (-ρ) ρ ×ˢ U) :=
      contDiffOn_const.mul ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        4 * Real.pi * (-t - p.1)).contDiffOn.log fun p hp =>
          (mul_pos (by positivity) (hpos p hp)).ne')
    have ha2 : EventuallyUniformlySmoothOn (Ioo (-ρ) ρ ×ˢ U)
        (fun n (p : ℝ × EuclideanSpace ℝ (Fin d)) => (Module.finrank ℝ E : ℝ) / 2 *
          Real.log (4 * Real.pi * ((X (φ n)).T - ((X (φ n)).T + t + p.1)))) :=
      (EventuallyUniformlySmoothOn.of_contDiffOn' hWo hlog).congr fun n p => by
        rw [show (X (φ n)).T - ((X (φ n)).T + t + p.1) = -t - p.1 by ring]
    have hW := eventuallyUniformlySmoothOn_seq_const (Ioo (-ρ) ρ ×ˢ U)
      (fun n => pointedNashEntropy (X (φ n)).S.base.metric (X (φ n)).K ((X (φ n)).T - 1)
        (X (φ n)).T (X (φ n)).p) (A := |Y|)
      (Eventually.of_forall fun n => by
        have h1 := (X (φ n)).entropy
        have h2 := limitRowNashNonpos Y (X (φ n))
        rw [abs_le]
        constructor <;> linarith [neg_abs_le Y, le_abs_self Y])
    have hGq := EventuallyUniformlySmoothOn.sub hWo
      (EventuallyUniformlySmoothOn.mul hWo ha1 (EventuallyUniformlySmoothOn.sub hWo
        (EventuallyUniformlySmoothOn.sub hWo hf ha2) hW))
      (EventuallyUniformlySmoothOn.sum hWo Finset.univ fun j _ =>
        EventuallyUniformlySmoothOn.mul hWo (hYc j) (hYc j))
    refine hGq.congr fun n p => ?_
    simp only [hYqdef, LimitRow.radial, kernelPotential, sq, hΦ]
  have hYq' := hYq.mono_set hW'W
  -- the jets
  set Dq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → CoordJet d := fun n p =>
    coordJet (B n p.1) (fun v => Yq n (p.1, v)) p.2 with hDqdef
  set Dy : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → Fin k → CoordJet d := fun n p j =>
    coordJet (B n p.1) (fun v => y (φ n) j ((X (φ n)).T + t + p.1) (Φ n v)) p.2 with hDydef
  have hinvq : ∀ a b, EventuallyUniformlySmoothOn W' (fun n p => (Dq n p).1⁻¹ a b) :=
    fun a b => (hinv a b).congr fun _ _ => rfl
  have hGq : ∀ a b, EventuallyUniformlySmoothOn W' (fun n p => (Dq n p).1 a b) :=
    fun a b => (hG a b).congr fun _ _ => rfl
  have hdGq : ∀ l a b, EventuallyUniformlySmoothOn W' (fun n p => (Dq n p).2.1 l a b) :=
    fun l a b => (hdG l a b).congr fun _ _ => rfl
  have hdq : ∀ a, EventuallyUniformlySmoothOn W' (fun n p => (Dq n p).2.2.1 a) :=
    fun a => (EventuallyUniformlySmoothOn.slice_fderiv hW'o hYq' (basisVec a)).congr
      fun _ _ => rfl
  have hd2q : ∀ a b, EventuallyUniformlySmoothOn W' (fun n p => (Dq n p).2.2.2 a b) :=
    fun a b => (EventuallyUniformlySmoothOn.slice_iteratedFDeriv_two hW'o hYq' (basisVec a)
      (basisVec b)).congr
      fun _ _ => rfl
  have hdy : ∀ j a, EventuallyUniformlySmoothOn W' (fun n p => (Dy n p j).2.2.1 a) :=
    fun j a => (EventuallyUniformlySmoothOn.slice_fderiv hW'o ((hYc j).mono_set hW'W)
      (basisVec a)).congr
      fun _ _ => rfl
  -- the row facts on the window
  have hsm := L.eventually_chart_contMDiffAt hcA hUt hUc
  have hrow : ∀ᶠ n in atTop, ∀ p ∈ W',
      (X (φ n)).T + t + p.1 ∈ Icc (splittingStart (X (φ n)).T (X (φ n)).tolerance 1)
        (splittingEnd (X (φ n)).T (X (φ n)).tolerance 1) ∧
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ n) p.2 ∧
      (coordJet (B n p.1) (fun v => Yq n (p.1, v)) p.2).1.det ≠ 0 := by
    filter_upwards [hwin, hsm, hlamev] with n hn hsn hln p hp
    refine ⟨Ioo_subset_Icc_self (hn ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩),
      hsn p.2 (subset_closure ((hW'W hp).2)), coordJet_det_ne_zero fun v hv => ?_⟩
    have h1 := hln p (hW'Q hp) v
    have h2 : 0 < lam * ‖v‖ ^ 2 := mul_pos hlam (by positivity)
    exact h2.trans_le h1
  -- the inner defect
  obtain ⟨H, hHs, hHeq⟩ : ∃ H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      EventuallyUniformlySmoothOn W' H ∧ ∀ᶠ n in atTop, ∀ p ∈ W',
        D (φ n) ((X (φ n)).T + t + p.1) (Φ n p.2) = |H n p| := by
    rcases hD with rfl | rfl
    · refine ⟨fun n p => jetDefectNormSq (Dq n p) (Dy n p),
        jetDefectNormSq_uniformlySmooth hW'o Dq Dy hinvq hGq hdGq hdq hd2q hdy, ?_⟩
      filter_upwards [hrow] with n hn p hp
      obtain ⟨hs, hΨ, hdet⟩ := hn p hp
      have hF := chartRadialHessDefectFormula
        ((X (φ n)).S.base.metric ((X (φ n)).T + t + p.1)) (Ψ := Φ n)
        (f := (X (φ n)).radial (y (φ n)) ((X (φ n)).T + t + p.1))
        (y := fun j => y (φ n) j ((X (φ n)).T + t + p.1)) (w := p.2) hd hΨ
        ((X (φ n)).radial_contMDiff (hy (φ n)) hs)
        (fun j => splitting_component_contMDiff ((hy (φ n)).smooth j) hs) hdet
      have hval : (X (φ n)).radialHessDefect (y (φ n)) ((X (φ n)).T + t + p.1) (Φ n p.2) =
          jetDefectNormSq (Dq n p) (Dy n p) := hF
      exact hval.trans (abs_of_nonneg (hval ▸ (X (φ n)).radialDefect_nonneg _ (Or.inl rfl)
        ((X (φ n)).T + t + p.1) (Φ n p.2))).symm
    · refine ⟨fun n p => jetGradSq (Dq n p) - 4 * Yq n p,
        (jetGradSq_uniformlySmooth hW'o Dq hinvq hdq).sub hW'o (hYq'.const_mul hW'o 4), ?_⟩
      filter_upwards [hrow] with n hn p hp
      obtain ⟨hs, hΨ, hdet⟩ := hn p hp
      have hF := chartGradSqFormula
        ((X (φ n)).S.base.metric ((X (φ n)).T + t + p.1)) (Ψ := Φ n)
        (f := (X (φ n)).radial (y (φ n)) ((X (φ n)).T + t + p.1)) (w := p.2) hd hΨ
        ((X (φ n)).radial_contMDiff (hy (φ n)) hs) hdet
      exact congrArg (fun x : ℝ => |x - 4 * Yq n p|) hF
  -- the Lipschitz bounds
  obtain ⟨CH, hCH⟩ := EventuallyUniformlySmoothOn.exists_time_lipschitz hW'o hHs hQ' hbQ
  obtain ⟨Ck, hCk⟩ :=
    EventuallyUniformlySmoothOn.exists_time_lipschitz hW'o (hK.mono_set hW'W) hQ' hbQ
  set A := max CH 0 with hA
  set A' := max Ck 0 with hA'
  have hA0 : 0 ≤ A := le_max_right _ _
  have hA'0 : 0 ≤ A' := le_max_right _ _
  set V : Set N := c.source ∩ c ⁻¹' Metric.ball w₀ (r / 8) with hVdef
  have hV : V ∈ 𝓝 z₀ := inter_mem (c.open_source.mem_nhds hz₀)
    ((c.continuousAt hz₀).preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith)))
  -- the pointwise estimate
  have key : ∀ᶠ n in atTop, ∀ σ ∈ Icc (-(ρ / 4)) (ρ / 4), ∀ z ∈ V,
      D (φ n) ((X (φ n)).T + t) (L.chart n z) *
          (X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n z) ((X (φ n)).T + t) ≤ A * A' ∧
      D (φ n) ((X (φ n)).T + t) (L.chart n z) *
          (X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n z) ((X (φ n)).T + t) ≤
        D (φ n) ((X (φ n)).T + t + σ) (L.chart n z) *
          (X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n z) ((X (φ n)).T + t + σ) +
        2 * A * A' * |σ| := by
    filter_upwards [hCH, hCk, hHeq, hKlow] with n h1 h2 h3 h4 σ hσ z hz
    have hw : c z ∈ Q' := Metric.ball_subset_closedBall hz.2
    have hzz : c.symm (c z) = z := c.left_inv hz.1
    have hcz : Φ n (c z) = L.chart n z := by simp only [hΦ, hzz]
    have hp0 : ((0 : ℝ), c z) ∈ W' := hbQ ⟨⟨by linarith, by linarith⟩, hw⟩
    have hpσ : (σ, c z) ∈ W' := hbQ ⟨hσ, hw⟩
    have hσ0 : (0 : ℝ) ∈ Icc (-(ρ / 4)) (ρ / 4) := ⟨by linarith, by linarith⟩
    obtain ⟨hH0, -⟩ := h1 0 hσ0 (c z) hw
    obtain ⟨hHσ, hHd⟩ := h1 σ hσ (c z) hw
    obtain ⟨hk0, -⟩ := h2 0 hσ0 (c z) hw
    obtain ⟨hkσ, hkd⟩ := h2 σ hσ (c z) hw
    have e0 := h3 (0, c z) hp0
    have eσ := h3 (σ, c z) hpσ
    simp only [add_zero, hcz, hzz] at e0 eσ hk0 hkσ hkd
    have hk0p : 0 ≤ (X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n z) ((X (φ n)).T + t) := by
      have := h4 (0, c z) (hW'W hp0)
      simp only [add_zero, hzz] at this
      linarith
    have hkσp : 0 ≤ (X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n z)
        ((X (φ n)).T + t + σ) := by
      have := h4 (σ, c z) (hW'W hpσ)
      simp only [hzz] at this
      linarith
    rw [e0, eσ]
    set a0 := |H n (0, c z)|
    set aσ := |H n (σ, c z)|
    set k0 := (X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n z) ((X (φ n)).T + t)
    set kσ := (X (φ n)).K (X (φ n)).p (X (φ n)).T (L.chart n z) ((X (φ n)).T + t + σ)
    have ha0 : a0 ≤ A := hH0.trans (le_max_left _ _)
    have hk0A : k0 ≤ A' := (le_abs_self _).trans (hk0.trans (le_max_left _ _))
    have hkσA : kσ ≤ A' := (le_abs_self _).trans (hkσ.trans (le_max_left _ _))
    have hdiffH : a0 - aσ ≤ A * |σ| :=
      ((abs_sub_abs_le_abs_sub _ _).trans (by rw [abs_sub_comm]; exact hHd)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hdiffk : k0 - kσ ≤ A' * |σ| :=
      ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hkd)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    refine ⟨mul_le_mul ha0 hk0A hk0p hA0, ?_⟩
    have ha0p : 0 ≤ a0 := abs_nonneg _
    have e : a0 * k0 = aσ * kσ + a0 * (k0 - kσ) + (a0 - aσ) * kσ := by ring
    have t1 : a0 * (k0 - kσ) ≤ A * (A' * |σ|) :=
      (mul_le_mul_of_nonneg_left hdiffk ha0p).trans
        (mul_le_mul_of_nonneg_right ha0 (by positivity))
    have t2 : (a0 - aσ) * kσ ≤ A * |σ| * A' :=
      (mul_le_mul_of_nonneg_right hdiffH hkσp).trans
        (mul_le_mul_of_nonneg_left hkσA (by positivity))
    nlinarith [e, t1, t2]
  refine ⟨V, hV, ⟨A * A', ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [key] with n hn z hz
    exact (hn 0 ⟨by linarith, by linarith⟩ z hz).1
  · set η : ℝ := min (ρ / 4) (ε / (2 * A * A' + 1)) with hηdef
    have hden : 0 < 2 * A * A' + 1 := by positivity
    have hη : 0 < η := lt_min (by linarith) (div_pos hε hden)
    refine ⟨η, hη, ?_⟩
    filter_upwards [key] with n hn σ hσ z hz
    have hσ' : σ ∈ Icc (-(ρ / 4)) (ρ / 4) :=
      ⟨by linarith [hσ.1, min_le_left (ρ / 4) (ε / (2 * A * A' + 1))],
        by linarith [hσ.2, min_le_left (ρ / 4) (ε / (2 * A * A' + 1))]⟩
    have h := (hn σ hσ' z hz).2
    have hση : |σ| ≤ ε / (2 * A * A' + 1) :=
      (abs_le.mpr ⟨hσ.1, hσ.2⟩).trans (min_le_right _ _)
    have hb : 2 * A * A' * |σ| ≤ ε := by
      calc 2 * A * A' * |σ| ≤ 2 * A * A' * (ε / (2 * A * A' + 1)) :=
            mul_le_mul_of_nonneg_left hση (by positivity)
        _ ≤ (2 * A * A' + 1) * (ε / (2 * A * A' + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := by field_simp
    linarith

end Local

/-! ## From points to compact sets -/

/-- A neighbourhood version of the bound and of the one-sided equicontinuity at every point
gives them on every compact set. -/
theorem bound_equicontinuous_of_local {N : Type*} [TopologicalSpace N] {K : Set N}
    (hK : IsCompact K) (F₀ : ℕ → N → ℝ) (F : ℕ → ℝ → N → ℝ)
    (h : ∀ z₀ : N, ∃ V ∈ 𝓝 z₀, (∃ M₀ : ℝ, ∀ᶠ i in atTop, ∀ z ∈ V, F₀ i z ≤ M₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ V,
        F₀ i z ≤ F i σ z + ε) :
    (∃ M₀ : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, F₀ i z ≤ M₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ K,
        F₀ i z ≤ F i σ z + ε := by
  refine hK.induction_on (p := fun S => (∃ M₀ : ℝ, ∀ᶠ i in atTop, ∀ z ∈ S, F₀ i z ≤ M₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ S,
        F₀ i z ≤ F i σ z + ε) ?_ ?_ ?_ ?_
  · exact ⟨⟨0, by simp⟩, fun ε _ => ⟨1, one_pos, by simp⟩⟩
  · intro s t hst ht
    refine ⟨?_, fun ε hε => ?_⟩
    · obtain ⟨M, hM⟩ := ht.1
      exact ⟨M, hM.mono fun i hi z hz => hi z (hst hz)⟩
    · obtain ⟨η, hη, hev⟩ := ht.2 ε hε
      exact ⟨η, hη, hev.mono fun i hi σ hσ z hz => hi σ hσ z (hst hz)⟩
  · intro s t hs ht
    refine ⟨?_, fun ε hε => ?_⟩
    · obtain ⟨M₁, h₁⟩ := hs.1
      obtain ⟨M₂, h₂⟩ := ht.1
      refine ⟨max M₁ M₂, ?_⟩
      filter_upwards [h₁, h₂] with i hi₁ hi₂ z hz
      rcases hz with hz | hz
      exacts [(hi₁ z hz).trans (le_max_left _ _), (hi₂ z hz).trans (le_max_right _ _)]
    · obtain ⟨η₁, hη₁, h₁⟩ := hs.2 ε hε
      obtain ⟨η₂, hη₂, h₂⟩ := ht.2 ε hε
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
      filter_upwards [h₁, h₂] with i hi₁ hi₂ σ hσ z hz
      rcases hz with hz | hz
      · exact hi₁ σ ⟨le_trans (neg_le_neg (min_le_left _ _)) hσ.1,
          hσ.2.trans (min_le_left _ _)⟩ z hz
      · exact hi₂ σ ⟨le_trans (neg_le_neg (min_le_right _ _)) hσ.1,
          hσ.2.trans (min_le_right _ _)⟩ z hz
  · intro z _
    obtain ⟨V, hV, hb⟩ := h z
    exact ⟨V, nhdsWithin_le_nhds hV, hb⟩

open RicciFlow.Analysis.Heat.ParabolicInterior in
/-- **`AlmostConeSliceWeightedDefectEquicontinuityStatement` in positive dimension**, over
the two parabolic interior cores and the Shi-type core. -/
theorem almostConeSliceWeightedDefectEquicontinuity_of_cores [NeZero (Module.finrank ℝ E)]
    (k : ℕ) (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E) :
    AlmostConeSliceWeightedDefectEquicontinuityStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L D hD K hK
  exact bound_equicontinuous_of_local hK _ _ fun z₀ =>
    L.weighted_defect_local hheat hcore hshi hlim hy hφ ht hd hD z₀

/-- **`AlmostConeSliceDefectSliceEquicontinuityStatement` in positive dimension, proved.** -/
theorem almostConeSliceDefectSliceEquicontinuity [NeZero (Module.finrank ℝ E)] (k : ℕ) :
    AlmostConeSliceDefectSliceEquicontinuityStatement.{u} E k :=
  almostConeSliceDefectSliceEquicontinuity_of_weighted k
    (almostConeSliceWeightedDefectEquicontinuity_of_cores k (parabolicInteriorChartBound E)
      (parabolicInteriorChartBoundConjugate E) (ricciFlowChartMetricFamilyBound E))


end RicciFlow.Bamler.Structure
