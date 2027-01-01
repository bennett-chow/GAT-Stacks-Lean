/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1WeightContinuity
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative

/-! # Time calculus of native H1 weight operators -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma derivative_of_ftc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {lo hi : ℝ} (hlt : lo < hi)
    (W V : Icc lo hi → Y) (hV : Continuous V)
    (hftc : ∀ s t : Icc lo hi,
      W t - W s = ∫ r in (s : ℝ)..(t : ℝ), V (projIcc lo hi hlt.le r)) :
    (∀ t (ht : t ∈ Icc lo hi),
      HasDerivWithinAt (fun r => W (projIcc lo hi hlt.le r)) (V ⟨t, ht⟩) (Icc lo hi) t) ∧
    ContDiffOn ℝ 1 (fun r => W (projIcc lo hi hlt.le r)) (Icc lo hi) := by
  have hc := hV.comp (continuous_projIcc (h := hlt.le))
  have hd (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivWithinAt (fun r => W (projIcc lo hi hlt.le r)) (V ⟨t, ht⟩) (Icc lo hi) t := by
    have hh := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable lo t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
        (W ⟨lo, left_mem_Icc.mpr hlt.le⟩)
    simp only [Function.comp_apply, projIcc_of_mem hlt.le ht] at hh
    apply hh.hasDerivWithinAt.congr_of_mem _ ht
    intro r hr
    rw [projIcc_of_mem hlt.le hr]
    have he := hftc ⟨lo, left_mem_Icc.mpr hlt.le⟩ ⟨r, hr⟩
    exact (eq_add_of_sub_eq he).trans (add_comm _ _)
  refine ⟨hd, (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).mpr ⟨?_, ?_⟩⟩
  · exact fun t ht => (hd t ht).differentiableWithinAt
  · apply hc.continuousOn.congr
    intro t ht
    simpa only [Function.comp_apply, projIcc_of_mem hlt.le ht] using
      (hd t ht).derivWithin (uniqueDiffOn_Icc hlt t ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma core_pair_derivative (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ θ : ℝ × M → ℝ}
    (hφ : ContinuousOn φ (J ×ˢ (univ : Set M)))
    (hθ : ContinuousOn θ (J ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun r => φ (r, x)) (θ (t, x)) t)
    (U Z : compactlySupportedSmoothTangentSections (I := I) (M := M))
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => ∫ x, φ (r, x) * g.inner x (U.val x) (Z.val x)
      ∂riemannianVolumeMeasure I M g)
      (∫ x, θ (t, x) * g.inner x (U.val x) (Z.val x)
        ∂riemannianVolumeMeasure I M g) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hm : Continuous (fun p : ℝ × M => g.inner p.2 (U.val p.2) (Z.val p.2)) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g U.val Z.val).comp continuous_snd
  apply DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    hJ (compactlySupportedSmoothTangentSections_support U) _
    (hφ.mul hm.continuousOn) (hθ.mul hm.continuousOn) _ ht
  · intro r x _ hx
    have hz : U.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hz, (g.inner x).map_zero₂, mul_zero]
  · intro r hr x
    exact (hd r hr x).mul_const _

private lemma integral_pair (g : SmoothRiemannianMetric I M)
    (V : ℝ → TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0) (hV : Continuous V)
    (u : TensorH1Compl g 1 0) (z : TensorL2 1 0 g) (s t : ℝ) :
    ⟪TensorH1ComplToTensorL2 g 1 0 ((∫ r in s..t, V r) u), z⟫_ℝ =
      ∫ r in s..t, ⟪TensorH1ComplToTensorL2 g 1 0 (V r u), z⟫_ℝ := by
  let L := ((innerSL ℝ).flip z).comp (TensorH1ComplToTensorL2 g 1 0)
  rw [ContinuousLinearMap.intervalIntegral_apply (hV.intervalIntegrable s t)]
  exact (L.intervalIntegral_comp_comm
    ((hV.clm_apply continuous_const).intervalIntegrable s t)).symm

private lemma lift_core_ftc (g : SmoothRiemannianMetric I M) {a b : ℝ} (hlt : a < b)
    (W V : Icc a b → TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0)
    (hV : Continuous V)
    (hcore : ∀ (s t : Icc a b)
      (U Z : compactlySupportedSmoothTangentSections (I := I) (M := M)),
      let u := smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩
      let z := (compactTangentTensorEquiv g Z : TensorL2 1 0 g)
      ⟪TensorH1ComplToTensorL2 g 1 0 (W t u), z⟫_ℝ -
        ⟪TensorH1ComplToTensorL2 g 1 0 (W s u), z⟫_ℝ =
          ∫ r in (s : ℝ)..(t : ℝ),
            ⟪TensorH1ComplToTensorL2 g 1 0 (V (projIcc a b hlt.le r) u), z⟫_ℝ) :
    ∀ s t : Icc a b, W t - W s = ∫ r in (s : ℝ)..(t : ℝ), V (projIcc a b hlt.le r) := by
  intro s t
  have hc := hV.comp (continuous_projIcc (h := hlt.le))
  apply ContinuousLinearMap.ext
  apply congrFun ((denseRange_compactTangentTensorH1 g).equalizer
    (W t - W s).continuous (∫ r in (s : ℝ)..(t : ℝ), V (projIcc a b hlt.le r)).continuous ?_)
  funext U
  apply vectorH1ToTensorL2_injective g
  apply ext_inner_right ℝ
  intro z
  apply congrFun ((denseRange_compactTangentTensorL2 g).equalizer
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) ?_) z
  funext Z
  simp only [Function.comp_apply, sub_apply, map_sub, inner_sub_left]
  exact (hcore s t U Z).trans
    (integral_pair g (fun r => V (projIcc a b hlt.le r)) hc
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)
      (compactTangentTensorEquiv g Z : TensorL2 1 0 g) s t).symm


private lemma h1_pair_core (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |f x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ B)
    (U Z : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ⟪TensorH1ComplToTensorL2 g 1 0
      (vectorH1Mul g f hf A B hA hB ha hb
        (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)),
      (compactTangentTensorEquiv g Z : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, f x * g.inner x (U.val x) (Z.val x) ∂riemannianVolumeMeasure I M g := by
  have he := DFunLike.congr_fun (vectorH1Mul_toL2 g f hf A B hA hB ha hb)
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)
  change TensorH1ComplToTensorL2 g 1 0 (vectorH1Mul g f hf A B hA hB ha hb _) =
    vectorL2Mul g f hf A hA ha (TensorH1ComplToTensorL2 g 1 0 _) at he
  rw [he, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  exact (vectorL2Mul_pairing_core g f hf A hA ha U Z).2

/-- The actual scalar derivative yields native H1 operator FTC and C1 time regularity. -/
theorem exists_vectorH1Weight_time_calculus (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    {a b : ℝ} (hlt : a < b) (hab : Icc a b ⊆ J) :
    let θ := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
    ∃ A B C D : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B, ∃ hC : 0 ≤ C, ∃ hD : 0 ≤ D,
    ∃ hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)),
    ∃ hd : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ (t, x)),
    ∃ ha : ∀ t : Icc a b, ∀ x, |φ (t, x)| ≤ A,
    ∃ hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y)) x)
        (gradFun g (fun y => φ (t, y)) x)) ≤ B,
    ∃ hc : ∀ t : Icc a b, ∀ x, |θ (t, x)| ≤ C,
    ∃ hdg : ∀ t : Icc a b, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => θ (t, y)) x)
        (gradFun g (fun y => θ (t, y)) x)) ≤ D,
    let W := fun t : Icc a b => vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB
      (ha t) (hb t)
    let V := fun t : Icc a b => vectorH1Mul g (fun x => θ (t, x)) (hd t) C D hC hD
      (hc t) (hdg t)
    let pt := projIcc a b hlt.le
    Continuous W ∧ Continuous V ∧
    (∀ t, ‖W t‖ ≤ Real.sqrt (2 * (A ^ 2 + B ^ 2))) ∧
    (∀ t, ‖V t‖ ≤ Real.sqrt (2 * (C ^ 2 + D ^ 2))) ∧
    (∀ s t : Icc a b, W t - W s = ∫ r in (s : ℝ)..(t : ℝ), V (pt r)) ∧
    (∀ t (ht : t ∈ Icc a b),
      HasDerivWithinAt (fun r => W (pt r)) (V ⟨t, ht⟩) (Icc a b) t) ∧
    ContDiffOn ℝ 1 (fun r => W (pt r)) (Icc a b) := by
  intro θ
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ θ (J ×ˢ (univ : Set M)) := by
    intro p hp
    exact (timeDeriv_smoothAt
      ((hφ p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))
      (by simp)).contMDiffWithinAt
  have hder : ∀ t ∈ J, ∀ x, HasDerivAt (fun r => φ (r, x)) (θ (t, x)) t := by
    intro t ht x
    have hh := ((hφ (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp) |>.hasDerivAt
  have hθsupp : ∀ t ∈ J, tsupport (fun x => θ (t, x)) ⊆ K := by
    intro t ht
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    have he : (fun r => φ (r, x)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [hJ.mem_nhds ht] with r hr
      exact image_eq_zero_of_notMem_tsupport (f := fun y => φ (r, y))
        (fun h => hxK (hsupp r hr h))
    exact hx ((hder t ht x).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he))
  obtain ⟨A, B, hA, hB, hs, ha, hb, hW, hWb, _, _⟩ :=
    exists_vectorH1Weight_continuous g hJ hφ hK hsupp hab
  obtain ⟨C, D, hC, hD, hd, hc, hdg, hV, hVb, _, _⟩ :=
    exists_vectorH1Weight_continuous g hJ hθ hK hθsupp hab
  let W := fun t : Icc a b => vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB
    (ha t) (hb t)
  let V := fun t : Icc a b => vectorH1Mul g (fun x => θ (t, x)) (hd t) C D hC hD
    (hc t) (hdg t)
  let pt := projIcc a b hlt.le
  have hpt : Continuous pt := continuous_projIcc (h := hlt.le)
  have hftc : ∀ s t : Icc a b, W t - W s = ∫ r in (s : ℝ)..(t : ℝ), V (pt r) := by
    apply lift_core_ftc g hlt W V hV
    intro s t U Z
    let u := smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩
    let z := (compactTangentTensorEquiv g Z : TensorL2 1 0 g)
    let F := fun r => ∫ x, φ (r, x) * g.inner x (U.val x) (Z.val x)
      ∂riemannianVolumeMeasure I M g
    have hF (r : ℝ) (hr : r ∈ uIcc (s : ℝ) (t : ℝ)) :
        HasDerivAt F ⟪TensorH1ComplToTensorL2 g 1 0 (V (pt r) u), z⟫_ℝ r := by
      have hr' := uIcc_subset_Icc s.property t.property hr
      have hh := core_pair_derivative g hJ hφ.continuousOn hθ.continuousOn hder U Z (hab hr')
      apply hh.congr_deriv
      rw [show pt r = ⟨r, hr'⟩ from projIcc_of_mem hlt.le hr']
      exact (h1_pair_core g _ _ C D hC hD (hc ⟨r, hr'⟩) (hdg ⟨r, hr'⟩) U Z).symm
    have hv : Continuous (fun r => ⟪TensorH1ComplToTensorL2 g 1 0 (V (pt r) u), z⟫_ℝ) :=
      ((TensorH1ComplToTensorL2 g 1 0).continuous.comp
        ((hV.comp hpt).clm_apply continuous_const)).inner continuous_const
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hv.intervalIntegrable s t)
    exact (congrArg₂ (fun x y : ℝ => x - y)
      (h1_pair_core g _ _ A B hA hB (ha t) (hb t) U Z)
      (h1_pair_core g _ _ A B hA hB (ha s) (hb s) U Z)).trans he.symm
  refine ⟨A, B, C, D, hA, hB, hC, hD, hs, hd, ha, hb, hc, hdg,
    hW, hV, hWb, hVb, hftc, ?_⟩
  exact derivative_of_ftc hlt W V hV hftc

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
