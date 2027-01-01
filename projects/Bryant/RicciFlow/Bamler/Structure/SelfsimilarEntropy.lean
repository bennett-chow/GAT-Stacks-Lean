/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket
import RicciFlow.Bamler.Entropy.Signs

/-!
# Entropy consequences of the actual almost-soliton scalar defect

The integral in Bamler III `eq_almost_self_similar_2` controls the difference
between the actual pointed W entropy and the specified entropy anchor.
The identity uses the canonical kernel potential and conjugate measure.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual conjugate expectation of the differential bracket is precisely
the pointed W entropy, including the earliest reference and terminal pole. -/
theorem integral_kernel_perelmanDifferentialBracket
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    (∫ y, perelmanDifferentialBracket (g s) (t - s) (kernelPotential g K s t x) y
      ∂conjugateKernelMeasure g K t x s) =
        densityWEntropy (g s) (t - s) (fun y ↦ K x t y s) := by
  have hk : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp (contMDiff_const.prodMk contMDiff_id)
  rw [← perelmanPotential_eq_kernelPotential hK has hst htb x,
    conjugateKernelMeasure_of_lt g K hst,
    integral_withDensity_eq_integral_toReal_smul hk.continuous.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb x _).le, smul_eq_mul]
  exact integral_density_perelmanDifferentialBracket (g s) (sub_pos.mpr hst) hk
    (hK.positive s t has hst htb x)

/-- The source's scalar L1 defect bounds the pointed W entropy error. All
integrability and probability normalization come from the actual kernel. -/
theorem abs_pointedWEntropy_sub_le_integral_defect
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (W : ℝ) :
    |densityWEntropy (g s) (t - s) (fun y ↦ K x t y s) - W| ≤
      ∫ y, |perelmanDifferentialBracket (g s) (t - s) (kernelPotential g K s t x) y - W|
        ∂conjugateKernelMeasure g K t x s := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hf := perelmanDifferentialBracket_contMDiff (g s) (t - s)
    (kernelPotential_contMDiff hK has hst htb x)
  have hi : Integrable (perelmanDifferentialBracket (g s) (t - s)
      (kernelPotential g K s t x)) μ :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_kernel_perelmanDifferentialBracket hK has hst htb x]
  have he : (∫ y, perelmanDifferentialBracket (g s) (t - s) (kernelPotential g K s t x) y - W ∂μ) =
      (∫ y, perelmanDifferentialBracket (g s) (t - s) (kernelPotential g K s t x) y ∂μ) - W := by
    rw [integral_sub hi (integrable_const W), integral_const]
    simp
  rw [← he]
  exact abs_integral_le_integral_abs

variable [NeZero (Module.finrank ℝ E)]

/-- An upper W bound on a positive scale interval bounds the scaled Nash
entropy at its upper end. The initial Nash sign and the derivative identity
are supplied by the actual Ricci-flow kernel. -/
theorem scale_pointedNashEntropy_le_of_W_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T σ τ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hσ : 0 < σ) (hστ : σ ≤ τ) (hτ : τ ≤ T - a) (x : M) (C : ℝ)
    (hW : ∀ v ∈ Icc σ τ,
      densityWEntropy (S.family.metric (T - v)) v (fun y ↦ K x T y (T - v)) ≤ C) :
    τ * pointedNashEntropy S.family.metric K (T - τ) T x ≤ (τ - σ) * C := by
  let F := fun v ↦ v * pointedNashEntropy S.family.metric K (T - v) T x - (v - σ) * C
  have hsub : Icc σ τ ⊆ Ioc 0 (T - a) := fun _ hv ↦ ⟨hσ.trans_le hv.1, hv.2.trans hτ⟩
  have hd (v : ℝ) (hv : v ∈ Icc σ τ) : HasDerivWithinAt F
      (densityWEntropy (S.family.metric (T - v)) v (fun y ↦ K x T y (T - v)) - C)
        (Icc σ τ) v := by
    have h := (scale_pointedNashEntropy_hasDerivWithinAt S hS hK hg hTb hflow hcarrier
      (hsub hv) x).mono hsub
    convert h.sub (((hasDerivWithinAt_id v (Icc σ τ)).sub_const σ).mul_const C) using 1 <;>
      first | rfl | simp only [one_mul]
  have hm : AntitoneOn F (Icc σ τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun v hv ↦ (hd v hv).continuousWithinAt)
      (fun v hv ↦ (hd v (interior_subset hv)).mono interior_subset)
      (fun v hv ↦ sub_nonpos.mpr (hW v (interior_subset hv)))
  have hb := hm ⟨le_rfl, hστ⟩ ⟨hστ, le_rfl⟩ hστ
  have hN := pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier
    (hsub ⟨le_rfl, hστ⟩) x
  have hn := mul_nonpos_of_nonneg_of_nonpos hσ.le hN
  dsimp only [F] at hb
  nlinarith only [hb, hn]

/-- A W entropy almost equal to an anchor on `[σ, τ]` forces Nash entropy
at `τ` close to that anchor. The explicit loss records the uncontrolled
short initial scale and tends to zero as `σ / τ` does. -/
theorem abs_pointedNashEntropy_sub_le_of_W_near
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T σ τ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hσ : 0 < σ) (hστ : σ ≤ τ) (hτ : τ ≤ T - a) (x : M)
    {W Y η : ℝ} (hY : 0 ≤ Y) (hη : 0 ≤ η) (hanchor : -Y ≤ W)
    (hW : ∀ v ∈ Icc σ τ,
      |densityWEntropy (S.family.metric (T - v)) v (fun y ↦ K x T y (T - v)) - W| ≤ η) :
    |pointedNashEntropy S.family.metric K (T - τ) T x - W| ≤ η + Y * σ / τ := by
  have hτp : 0 < τ := hσ.trans_le hστ
  have hu := scale_pointedNashEntropy_le_of_W_le S hS hK hg hTb hflow hcarrier
    hσ hστ hτ x (W + η) (fun v hv ↦ by
      have hh := (abs_le.mp (hW v hv)).2
      linarith only [hh])
  have hl := pointedWEntropy_le_nashEntropy S hS hK hg hTb hflow hcarrier ⟨hτp, hτ⟩ x
  have hl' := (abs_le.mp (hW τ ⟨hστ, le_rfl⟩)).1
  have hc : 0 ≤ Y * σ / τ := div_nonneg (mul_nonneg hY hσ.le) hτp.le
  have ha := mul_le_mul_of_nonneg_left hanchor hσ.le
  have he : (Y * σ / τ) * τ = Y * σ := div_mul_cancel₀ _ hτp.ne'
  have hh : 0 ≤ σ * η := mul_nonneg hσ.le hη
  apply abs_le.mpr
  constructor
  · linarith only [hl, hl', hc]
  · nlinarith only [hu, ha, he, hh, hτp]

/-- The actual scalar L1 almost-soliton defect directly controls Nash entropy.
No separate W estimate, sign, derivative, or integrability hypothesis is added. -/
theorem abs_pointedNashEntropy_sub_le_of_integral_defect
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T σ τ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hσ : 0 < σ) (hστ : σ ≤ τ) (hτ : τ ≤ T - a) (x : M)
    {W Y η : ℝ} (hY : 0 ≤ Y) (hη : 0 ≤ η) (hanchor : -Y ≤ W)
    (hdef : ∀ v ∈ Icc σ τ,
      (∫ y, |perelmanDifferentialBracket (S.family.metric (T - v)) v
        (kernelPotential S.family.metric K (T - v) T x) y - W|
          ∂conjugateKernelMeasure S.family.metric K T x (T - v)) ≤ η) :
    |pointedNashEntropy S.family.metric K (T - τ) T x - W| ≤ η + Y * σ / τ := by
  apply abs_pointedNashEntropy_sub_le_of_W_near S hS hK hg hTb hflow hcarrier
    hσ hστ hτ x hY hη hanchor
  intro v hv
  have hh := abs_pointedWEntropy_sub_le_integral_defect hK
    (show a ≤ T - v by linarith only [hv.2, hτ])
    (show T - v < T by linarith only [hσ, hv.1]) hTb x W
  simp only [sub_sub_cancel] at hh
  exact hh.trans (hdef v hv)

/-- A scalar L1 defect controlled throughout a scale band gives a uniform
Nash oscillation bound on every inner band. This is the quantitative entropy
consequence used in the converse direction of almost self-similarity. -/
theorem pointedNashEntropy_oscillation_le_of_integral_defect
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T σ κ Λ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hσ : 0 < σ) (hσκ : σ ≤ κ) (hΛ : Λ ≤ T - a) (x : M)
    {W Y η : ℝ} (hY : 0 ≤ Y) (hη : 0 ≤ η) (hanchor : -Y ≤ W)
    (hdef : ∀ v ∈ Icc σ Λ,
      (∫ y, |perelmanDifferentialBracket (S.family.metric (T - v)) v
        (kernelPotential S.family.metric K (T - v) T x) y - W|
          ∂conjugateKernelMeasure S.family.metric K T x (T - v)) ≤ η)
    {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc κ Λ) (hτ₁ : τ₁ ∈ Icc κ Λ) :
    |pointedNashEntropy S.family.metric K (T - τ₀) T x -
      pointedNashEntropy S.family.metric K (T - τ₁) T x| ≤ 2 * (η + Y * σ / κ) := by
  have hb (τ : ℝ) (hτ : τ ∈ Icc κ Λ) :
      |pointedNashEntropy S.family.metric K (T - τ) T x - W| ≤ η + Y * σ / κ := by
    have hh := abs_pointedNashEntropy_sub_le_of_integral_defect S hS hK hg hTb hflow hcarrier
      hσ (hσκ.trans hτ.1) (hτ.2.trans hΛ) x hY hη hanchor
      (fun v hv ↦ hdef v ⟨hv.1, hv.2.trans hτ.2⟩)
    exact hh.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left (mul_nonneg hY hσ.le) (hσ.trans_le hσκ) hτ.1))
  have ht := abs_sub_le
    (pointedNashEntropy S.family.metric K (T - τ₀) T x) W
    (pointedNashEntropy S.family.metric K (T - τ₁) T x)
  rw [abs_sub_comm W] at ht
  linarith only [ht, hb τ₀ hτ₀, hb τ₁ hτ₁]

end RicciFlow.Bamler.Structure
