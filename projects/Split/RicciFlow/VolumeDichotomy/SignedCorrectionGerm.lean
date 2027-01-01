/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrumRegularity
import RicciFlow.VolumeDichotomy.SignedGlobalCorrection

/-! # Local metric Lipschitz estimates for the true signed correction -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
private abbrev Data := (ℝ × ℝ) × (Fin 3 → ℝ)

private def signedCorrectionJet (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (y : M) : Data :=
  ((metricScalarAt g y,f y),signedPrincipalSpectrum g y (potentialUnitNormal g f y))

private theorem signedCorrectionJet_continuousAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x : M} (hdim : Module.finrank ℝ E = 4)
    (hp : 0 < normGradSqFun g f x) : ContinuousAt (signedCorrectionJet g f) x :=
  ((metricScalar_smooth g).continuous.continuousAt.prodMk f.contMDiff.continuous.continuousAt
    ).prodMk (continuousAt_pi.mpr (signedPrincipalSpectrum_continuousAt g f hdim hp))

private theorem signedCorrectionJet_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x : M} (hdim : Module.finrank ℝ E = 4)
    (hp : 0 < normGradSqFun g f x) :
    ∃ (K : ℝ≥0) (U : Set M), U ∈ 𝓝 x ∧ ∀ y ∈ U, ∀ z ∈ U,
      edist (signedCorrectionJet g f y) (signedCorrectionJet g f z) ≤
        (K : ℝ≥0∞)*riemannianEDistOf g y z := by
  obtain ⟨A,U,hU,ha⟩ := exists_local_riemannian_lipschitz_to_model g
    (((metricScalar_smooth g).contMDiffAt (x := x)).of_le (by simp))
  obtain ⟨B,V,hV,hb⟩ := exists_local_riemannian_lipschitz_to_model g
    ((f.contMDiff.contMDiffAt (x := x)).of_le (by simp))
  obtain ⟨C,W,hW,hc⟩ := signedPrincipalSpectrum_riemannian_lipschitz_at g f hdim hp
  let K := max (max A B) C
  have hA : (A : ℝ≥0∞) ≤ K := ENNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_left _ _))
  have hB : (B : ℝ≥0∞) ≤ K := ENNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_left _ _))
  have hC : (C : ℝ≥0∞) ≤ K := ENNReal.coe_le_coe.mpr (le_max_right _ _)
  refine ⟨K,U ∩ V ∩ W,inter_mem (inter_mem hU hV) hW,?_⟩
  intro y hy z hz
  simp only [signedCorrectionJet,Prod.edist_eq, sup_le_iff,edist_pi_def, Finset.sup_le_iff]
  exact ⟨⟨(ha y hy.1.1 z hz.1.1).trans (mul_left_mono hA),
    (hb y hy.1.2 z hz.1.2).trans (mul_left_mono hB)⟩,
    fun i _ => (hc y hy.2 z hz.2 i).trans (mul_left_mono hC)⟩

private def signedTrueInnerFormula (h J : ℝ → ℝ) (P A α ρ F : ℝ) (v : Data) : ℝ :=
  let S := v.1.1
  let w := v.2 0
  let b := v.2 1+v.2 2
  let c := v.2 2-v.2 1
  (h S*Real.smoothTransition (4-S)*Real.smoothTransition (v.1.2-F)) *
    ((S/2)*J ((w-(P+2*w)*b+A*b^2/w+α*c)/(S/2)-(1-ρ)))

/-- Wherever the inner branch is active, the zero-regularization correction is
locally Lipschitz for the shrinker distance, including at a repeated lower eigenvalue. -/
theorem signedGlobalCorrection_inner_lipschitz_at (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    {h J : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hJ : ContDiff ℝ ∞ J)
    (P A α ρ δ F : ℝ) {x : M} (hp : 0 < normGradSqFun g f x)
    (hS : metricScalarAt g x ≠ 0)
    (hw : signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0 ≠ 0)
    (hbranch : let v := signedPrincipalSpectrum g x (potentialUnitNormal g f x);
        (v 1 + v 2) / v 0 < 4 * δ) :
    ∃ (K : ℝ≥0) (U : Set M), U ∈ 𝓝 x ∧ ∀ y ∈ U, ∀ z ∈ U,
      edist (signedGlobalCorrection g f h J P A α ρ δ F 0 y)
        (signedGlobalCorrection g f h J P A α ρ δ F 0 z) ≤
          (K : ℝ≥0∞)*riemannianEDistOf g y z := by
  let F₀ := signedCorrectionJet g f
  let W := signedTrueInnerFormula h J P A α ρ F
  have hjet := signedCorrectionJet_continuousAt g f hdim hp
  have hdiff : ContDiffAt ℝ 1 W (F₀ x) := by
    have hW : (F₀ x).2 0 ≠ 0 := hw
    have hSc : (F₀ x).1.1 / 2 ≠ 0 := div_ne_zero hS (by norm_num)
    have hh₁ : ContDiff ℝ 1 h := hh.of_le (by simp)
    have hJ₁ : ContDiff ℝ 1 J := hJ.of_le (by simp)
    have hχ₁ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    unfold W signedTrueInnerFormula
    dsimp only
    fun_prop (disch := assumption)
  obtain ⟨K,U,hU,hL⟩ := hdiff.exists_lipschitzOnWith
  obtain ⟨L,V,hV,hLL⟩ := signedCorrectionJet_lipschitz g f hdim hp
  have heμ := signedPrincipalSpectrum_continuousAt g f hdim hp
  have hd := ((heμ 1).add (heμ 2)).div (heμ 0) hw
  have hreg := (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually (lt_mem_nhds hp)
  have he : ∀ᶠ y in 𝓝 x, signedGlobalCorrection g f h J P A α ρ δ F 0 y = W (F₀ y) := by
    filter_upwards [hreg,hd.eventually (gt_mem_nhds hbranch)] with y hpy hby
    obtain ⟨_,_,_,_,ho,_⟩ := exists_frame_for_signedPrincipalSpectrum g hdim y _
      (potentialUnitNormal_unit g f y hpy)
    change (signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1 +
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2) /
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0 < 4*δ at hby
    simp only [signedGlobalCorrection,signedJoinedExcess,hby,ite_true,zero_pow (by decide : 2 ≠ 0),
      add_zero,Real.sqrt_sq (sub_nonneg.mpr ho),W,signedTrueInnerFormula,F₀,signedCorrectionJet]
  let V' := V ∩ F₀ ⁻¹' U ∩ {y | signedGlobalCorrection g f h J P A α ρ δ F 0 y = W (F₀ y)}
  refine ⟨K*L,V',inter_mem (inter_mem hV (hjet hU)) he,?_⟩
  intro y hy z hz
  rw [hy.2,hz.2]
  exact (hL hy.1.2 hz.1.2).trans (by simpa only [ENNReal.coe_mul,mul_assoc] using
    (show (K:ℝ≥0∞)*edist (F₀ y) (F₀ z) ≤ K*(L*riemannianEDistOf g y z) from
      mul_right_mono (hLL y hy.1.1 z hz.1.1)))

end RicciFlow.VolumeDichotomy
