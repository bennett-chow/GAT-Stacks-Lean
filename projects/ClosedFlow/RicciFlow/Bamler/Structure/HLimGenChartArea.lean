/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartPoleMassProof
import RicciFlow.Bamler.Structure.CentredChartKernelHarnackProof

/-! # hLim general-`n` port, row 9: chart area inequalities and chart curves in `ℝⁿ`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7104–7121). Plan `the project notes`, §2 row 9.

General-`n` siblings of the three chart tools of the n=4 proofs
(`CentredChartPoleMassProof.lean`, `CentredChartKernelHarnackProof.lean`):

* `setLIntegral_image_le_of_pullback_leGen`: if `χ^* g ≤ λ δ` on `B ⊆ ℝⁿ`, then
  `∫_{χ(B)} φ dvol_g ≤ λ^{n/2} ∫_B φ ∘ χ dz` (the n=4 form has `λ² = λ^{4/2}`);
* `lintegral_le_image_of_le_pullbackGen`: if `χ` is injective and `λ δ ≤ χ^* g` on `B`, then
  `λ^{n/2} ∫_B φ ∘ χ dz ≤ ∫_{χ(B)} φ dvol_g`;
* `exists_chart_sinSq_curveGen`: the smooth chart curve `u ↦ χ(sin²(a (u - τ₀)) x)`.

The only dimension inputs are the reindexing `finCongr (finrank E = n)` of the standard
orthonormal basis and the density exponent `finrank E / 2 = n / 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology

set_option hygiene false in
/-- The model space `ℝⁿ` (local notation; `n` is the ambient variable). -/
local notation "En" => EuclideanSpace ℝ (Fin n)

namespace RicciFlow.Bamler.Structure

/-! ## The chart area inequalities -/

section Area

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Chart area inequality.** If the pulled-back metric `χ^* g` is at most `λ δ` on a
measurable set `B ⊆ ℝⁿ` inside the open domain of the `C¹` map `χ`, then
`∫_{χ(B)} φ dvol_g ≤ λ^{n/2} ∫_B φ ∘ χ dz` for every `φ ≥ 0`. -/
theorem setLIntegral_image_le_of_pullback_leGen (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {χ : En → M} {U B : Set En} (hU : IsOpen U)
    (hB : MeasurableSet B) (hBU : B ⊆ U) (hχ : ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) 1 χ U)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hup : ∀ z ∈ B, ∀ v : En, g.inner (χ z) (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ z v)
      (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ z v) ≤ lam * ‖v‖ ^ 2)
    (φ : M → ℝ≥0∞) :
    ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g ≤
      ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) * ∫⁻ z in B, φ (χ z) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b : OrthonormalBasis (Fin n) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  set e : E ≃ₗᵢ[ℝ] En := b.repr
  set e' : E ≃L[ℝ] En := e.toContinuousLinearEquiv
  set B' : Set E := e' ⁻¹' B with hB'def
  have hU' : IsOpen (e' ⁻¹' U) := hU.preimage e'.continuous
  have hB' : MeasurableSet B' := hB.preimage e'.continuous.measurable
  have hBU' : B' ⊆ e' ⁻¹' U := preimage_mono hBU
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (χ ∘ e') (e' ⁻¹' U) :=
    hχ.comp e'.contDiff.contMDiff.contMDiffOn (fun x hx => hx)
  have himg : (χ ∘ e') '' B' = χ '' B := by
    rw [image_comp, hB'def, e'.surjective.image_preimage]
  have h1 := lintegral_image_le_lintegral_paramDensity_mul (I := 𝓘(ℝ, E)) g hU' hB' hBU' hF φ
  rw [himg] at h1
  -- the density bound
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = Real.sqrt (LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E)).det :=
    ⟨_, rfl⟩
  have hpd : ∀ x ∈ B',
      paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x ≤ lam ^ ((n : ℝ) / 2) * D := by
    intro x hx
    refine (paramDensity_le_rpow_mul_sqrt_det (I := 𝓘(ℝ, E)) g (χ ∘ e') x
      (B := innerₗ E) (fun u v => real_inner_comm v u) hlam (fun v => ?_)).trans_eq ?_
    · have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (χ ∘ e') x v =
          mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ (e' x) (e' v) :=
        RicciFlow.Analysis.Manifold.PulledBackTests.mfderiv_comp_comp_equiv χ id e' x v
      have hnorm : innerₗ E v v = ‖e' v‖ ^ 2 := by
        rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
        exact (congrArg (· ^ 2) (e.norm_map v)).symm
      rw [hd, hnorm]
      exact hup (e' x) hx (e' v)
    · have hexp : (Module.finrank ℝ E : ℝ) / 2 = (n : ℝ) / 2 := by rw [hdim]
      rw [hD, hexp]
  -- the normalization of the model Haar measure
  have hvol : (volume : Measure E) = ENNReal.ofReal D • modelHaar (E := E) := by
    have h := addHaar_withDensity_sqrt_det_gramMatrix_eq_volume (chartModelBasis E)
    have hm : LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E) =
        Matrix.of fun i j => inner ℝ (chartModelBasis E i) (chartModelBasis E j) := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, Matrix.of_apply]
    rw [hD, hm, ← h, modelHaar, withDensity_const]
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hmp : MeasurePreserving e (volume : Measure E) (volume : Measure En) :=
    e.measurePreserving
  calc ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g
      ≤ ∫⁻ x in B', ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x) *
          φ ((χ ∘ e') x) ∂modelHaar (E := E) := h1
    _ ≤ ∫⁻ x in B', ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) *
          (ENNReal.ofReal D * φ (χ (e x)))
          ∂modelHaar (E := E) := by
        refine setLIntegral_mono' hB' fun x hx => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpd x hx)) (by positivity)
    _ = ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) *
          ∫⁻ x in B', φ (χ (e x)) ∂(volume : Measure E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hvol, Measure.restrict_smul,
          lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) * ∫⁻ z in B, φ (χ z) := by
        congr 1
        exact hmp.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
          (fun z => φ (χ z)) B


/-- **Reverse chart area inequality.** If the `C¹` map `χ` is injective on a measurable set
`B ⊆ ℝⁿ` inside its open domain and `λ δ ≤ χ^* g` on `B`, then
`λ^{n/2} ∫_B φ ∘ χ dz ≤ ∫_{χ(B)} φ dvol_g` for every measurable `φ ≥ 0`. -/
theorem lintegral_le_image_of_le_pullbackGen (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {χ : En → M} {U B : Set En} (hU : IsOpen U)
    (hB : MeasurableSet B) (hBU : B ⊆ U) (hχ : ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) 1 χ U)
    (hinj : InjOn χ B) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlow : ∀ z ∈ B, ∀ v : En, lam * ‖v‖ ^ 2 ≤ g.inner (χ z)
      (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ z v) (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ z v))
    {φ : M → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) * ∫⁻ z in B, φ (χ z) ≤
      ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b : OrthonormalBasis (Fin n) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  set e : E ≃ₗᵢ[ℝ] En := b.repr
  set e' : E ≃L[ℝ] En := e.toContinuousLinearEquiv
  set B' : Set E := e' ⁻¹' B with hB'def
  have hU' : IsOpen (e' ⁻¹' U) := hU.preimage e'.continuous
  have hB' : MeasurableSet B' := hB.preimage e'.continuous.measurable
  have hBU' : B' ⊆ e' ⁻¹' U := preimage_mono hBU
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (χ ∘ e') (e' ⁻¹' U) :=
    hχ.comp e'.contDiff.contMDiff.contMDiffOn (fun x hx => hx)
  have himg : (χ ∘ e') '' B' = χ '' B := by
    rw [image_comp, hB'def, e'.surjective.image_preimage]
  have hinj' : InjOn (χ ∘ e') B' := hinj.comp e'.injective.injOn (fun x hx => hx)
  have h1 := lintegral_image_eq_lintegral_paramDensity_mul (I := 𝓘(ℝ, E)) g hU' hB' hBU' hF
    hinj' φ hφ.aemeasurable
  rw [himg] at h1
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = Real.sqrt (LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E)).det :=
    ⟨_, rfl⟩
  have hpd : ∀ x ∈ B',
      lam ^ ((n : ℝ) / 2) * D ≤ paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x := by
    intro x hx
    have hd := rpow_mul_sqrt_det_le_paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x
      (B := innerₗ E) (fun u v => real_inner_comm v u)
      (fun v => by rw [innerₗ_apply_apply]; exact real_inner_self_nonneg) hlam (fun v => by
        have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (χ ∘ e') x v =
            mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ (e' x) (e' v) :=
          RicciFlow.Analysis.Manifold.PulledBackTests.mfderiv_comp_comp_equiv χ id e' x v
        have hnorm : innerₗ E v v = ‖e' v‖ ^ 2 := by
          rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
          exact (congrArg (· ^ 2) (e.norm_map v)).symm
        rw [hd, hnorm]
        exact hlow (e' x) hx (e' v))
    have hexp : (Module.finrank ℝ E : ℝ) / 2 = (n : ℝ) / 2 := by rw [hdim]
    rw [hexp, ← hD] at hd
    exact hd
  have hvol : (volume : Measure E) = ENNReal.ofReal D • modelHaar (E := E) := by
    have h := addHaar_withDensity_sqrt_det_gramMatrix_eq_volume (chartModelBasis E)
    have hm : LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E) =
        Matrix.of fun i j => inner ℝ (chartModelBasis E i) (chartModelBasis E j) := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, Matrix.of_apply]
    rw [hD, hm, ← h, modelHaar, withDensity_const]
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hmp : MeasurePreserving e (volume : Measure E) (volume : Measure En) :=
    e.measurePreserving
  calc ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) * ∫⁻ z in B, φ (χ z)
      = ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) *
          ∫⁻ x in B', φ (χ (e x)) ∂(volume : Measure E) := by
        congr 1
        exact (hmp.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
          (fun z => φ (χ z)) B).symm
    _ = ∫⁻ x in B', ENNReal.ofReal (lam ^ ((n : ℝ) / 2)) *
          (ENNReal.ofReal D * φ (χ (e x))) ∂modelHaar (E := E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hvol, Measure.restrict_smul,
          lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ x in B', ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x) *
          φ ((χ ∘ e') x) ∂modelHaar (E := E) := by
        refine setLIntegral_mono' hB' fun x hx => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpd x hx)) (by positivity)
    _ = ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := h1.symm

end Area

/-! ## A smooth chart curve -/

section Curve

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **A smooth chart curve from `χ 0` to `χ x`.** The curve `u ↦ χ(sin²(a (u - τ₀)) x)`,
`a = π / (2 (τ₁ - τ₀))`, is smooth on `ℝ`, stays in `χ(B̄(0, R))`, joins `χ 0` at `τ₀` to `χ x`
at `τ₁`, and has velocity `dχ(c x)` with `|c| ≤ a`. -/
theorem exists_chart_sinSq_curveGen {χ : En → M} {U : Set En} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) ∞ χ U) {R : ℝ} (hRU : closedBall (0 : En) R ⊆ U)
    {x : En} (hx : x ∈ closedBall (0 : En) R) {τ₀ τ₁ : ℝ} (h01 : τ₀ < τ₁) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧ γ τ₀ = χ 0 ∧ γ τ₁ = χ x ∧
      ∀ u, ∃ z ∈ closedBall (0 : En) R, ∃ c : ℝ, |c| ≤ Real.pi / (2 * (τ₁ - τ₀)) ∧
        γ u = χ z ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1 = mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ z (c • x) := by
  set a : ℝ := Real.pi / (2 * (τ₁ - τ₀)) with ha
  have hgap : 0 < τ₁ - τ₀ := sub_pos.mpr h01
  have ha0 : 0 ≤ a := by have := Real.pi_pos; positivity
  let f : ℝ → ℝ := fun u => a * (u - τ₀)
  let ψ : ℝ → ℝ := fun u => Real.sin (f u) * Real.sin (f u)
  let ψ' : ℝ → ℝ := fun u => Real.cos (f u) * a * Real.sin (f u) +
    Real.sin (f u) * (Real.cos (f u) * a)
  have hf : ∀ u, HasDerivAt f a u := by
    intro u
    have h := ((hasDerivAt_id' u).sub_const τ₀).const_mul a
    rw [mul_one] at h
    exact h
  have hψd : ∀ u, HasDerivAt ψ (ψ' u) u := fun u => (hf u).sin.mul (hf u).sin
  have habs : ∀ u, |ψ' u| ≤ a := by
    intro u
    have hsc := Real.sin_sq_add_cos_sq (f u)
    have k1 : a - ψ' u = a * (Real.sin (f u) - Real.cos (f u)) ^ 2 := by
      simp only [ψ']
      linear_combination (-a) * hsc
    have k2 : ψ' u + a = a * (Real.sin (f u) + Real.cos (f u)) ^ 2 := by
      simp only [ψ']
      linear_combination (-a) * hsc
    have p1 := mul_nonneg ha0 (sq_nonneg (Real.sin (f u) - Real.cos (f u)))
    have p2 := mul_nonneg ha0 (sq_nonneg (Real.sin (f u) + Real.cos (f u)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let γ0 : ℝ → En := fun u => ψ u • x
  have hγ0d : ∀ u, HasDerivAt γ0 (ψ' u • x) u := fun u => (hψd u).smul_const x
  have hψc : ContDiff ℝ ∞ ψ := by
    have hfc : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact (Real.contDiff_sin.comp hfc).mul (Real.contDiff_sin.comp hfc)
  have hγ0c : ContDiff ℝ ∞ γ0 := hψc.smul contDiff_const
  have hγ0R : ∀ u, γ0 u ∈ closedBall (0 : En) R := by
    intro u
    have hs1 : ψ u ≤ 1 := by
      have := Real.sin_sq_le_one (f u)
      simp only [ψ]
      nlinarith
    have hs0 : 0 ≤ ψ u := mul_self_nonneg _
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg x) hs1).trans (mem_closedBall_zero_iff.mp hx)
  have hγ0U : ∀ u, γ0 u ∈ U := fun u => hRU (hγ0R u)
  have hχat : ∀ u, ContMDiffAt 𝓘(ℝ, En) 𝓘(ℝ, E) ∞ χ (γ0 u) := fun u =>
    (hχ (γ0 u) (hγ0U u)).contMDiffAt (hU.mem_nhds (hγ0U u))
  have hγc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (χ ∘ γ0) := fun u =>
    (hχat u).comp u (hγ0c.contMDiff u)
  refine ⟨χ ∘ γ0, hγc, ?_, ?_, fun u => ⟨γ0 u, hγ0R u, ψ' u, habs u, rfl, ?_⟩⟩
  · simp [γ0, ψ, f]
  · have h2 : f τ₁ = Real.pi / 2 := by
      simp only [f, ha]
      field_simp
    simp [γ0, ψ, h2]
  · have hχd : MDifferentiableAt 𝓘(ℝ, En) 𝓘(ℝ, E) χ (γ0 u) :=
      (hχat u).mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, En) γ0 u :=
      (hγ0d u).differentiableAt.mdifferentiableAt
    have hη1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, En) γ0 u 1 = ψ' u • x := by
      rw [mfderiv_eq_fderiv]
      exact (show ψ' u • x = fderiv ℝ γ0 u 1 by rw [(hγ0d u).hasFDerivAt.fderiv]; simp).symm
    rw [mfderiv_comp u hχd hγd, ContinuousLinearMap.comp_apply, hη1]

end Curve

end RicciFlow.Bamler.Structure
