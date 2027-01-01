/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeWeightedTimeActions
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeOperatorH1
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Native weight time actions on precompact open domains -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private lemma time_action {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} (hT : 0 < T)
    (W V : Icc (0 : ℝ) T → X →L[ℝ] X)
    (hW : ContDiffOn ℝ 1 (fun r => W (projIcc 0 T hT.le r)) (Icc (0 : ℝ) T))
    (hd : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => W (projIcc 0 T hT.le r)) (V ⟨t, ht⟩) (Icc 0 T) t) :
    ∃ TW : timeH1 X T →L[ℝ] timeH1 X T,
    ∀ u, (TW u).initial = W ⟨0, le_rfl, hT.le⟩ u.initial ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T), (TW u).toFun t = W ⟨t, ht⟩ (u.toFun t)) ∧
      (TW u).deriv =ᵐ[timeMeasure T]
        (fun t => V (projIcc 0 T hT.le t) (u.toFun t) +
          W (projIcc 0 T hT.le t) (u.deriv t)) := by
  let A := fun r => W (projIcc 0 T hT.le r)
  have hda : deriv A =ᵐ[timeMeasure T] (fun t => V (projIcc 0 T hT.le t)) := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have hi : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    simpa only [projIcc_of_mem hT.le hi] using
      ((hd t hi).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  refine ⟨timeOpH1 A hW, ?_⟩
  intro u
  refine ⟨?_, ?_, ?_⟩
  · simpa only [A, projIcc_of_mem hT.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)] using
      timeOpH1_initial A hW u
  · intro t ht
    simpa only [A, projIcc_of_mem hT.le ht] using timeOpH1_toFun A hW u ht
  · filter_upwards [timeOpH1_deriv_ae A hW u, hda] with t ht hdt
    rw [ht, hdt]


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


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma slice_smooth {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    {t : ℝ} (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f (t, x)) := by
  intro x
  exact ((hf (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
private lemma metricPairing_continuousOn {P : Type*} [TopologicalSpace P]
    (g : SmoothRiemannianMetric I M) {b : P → M} (hb : Continuous b) {s : Set P}
    {v w : ∀ z, TangentSpace I (b z)}
    (hv : ContinuousOn (fun z => (⟨b z, v z⟩ : TangentBundle I M)) s)
    (hw : ContinuousOn (fun z => (⟨b z, w z⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun z => g.inner (b z) (v z) (w z)) s := by
  have hm := (g.contMDiff.continuous.comp hb).continuousOn (s := s)
  have ht := ContinuousOn.clm_bundle_apply₂
    (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (b := b) hm hv hw
  exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn ht

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gradNorm_continuousOn (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M))) :
    ContinuousOn (fun p : ℝ × M => Real.sqrt
      (g.inner p.2 (gradFun g (fun x => f (p.1, x)) p.2)
        (gradFun g (fun x => f (p.1, x)) p.2))) (J ×ˢ (univ : Set M)) := by
  have hg := (contMDiffOn_spatialGradient g hJ hf).continuousOn
  exact (metricPairing_continuousOn g continuous_snd hg hg).sqrt


private lemma difference_bound (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (fa : ∀ x, |f x| ≤ A) (ha : ∀ x, |h x| ≤ A)
    (fb : ∀ x, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ B)
    (da : ∀ x, |f x - h x| ≤ δ)
    (db : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => f y - h y) x)
      (gradFun g (fun y => f y - h y) x)) ≤ δ) :
    ‖vectorH1Mul g f hf A B hA hB fa fb - vectorH1Mul g h hh A B hA hB ha hb‖ ≤ 2 * δ := by
  let V := vectorH1Mul g (fun x => f x - h x) (hf.sub hh) δ δ hδ hδ da db
  have he : vectorH1Mul g f hf A B hA hB fa fb -
      vectorH1Mul g h hh A B hA hB ha hb = V := by
    apply vectorH1Mul_unique
    intro U
    simp only [sub_apply, vectorH1Mul_core]
    have hu : compactTangentMul (fun x => f x - h x) (hf.sub hh) U =
        compactTangentMul f hf U - compactTangentMul h hh U := by
      ext x
      exact sub_smul _ _ _
    rw [hu]
    change _ = smoothToTensorH1Compl g 1 0
      (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support
        (compactTangentMul f hf U - compactTangentMul h hh U))
    rw [map_sub, map_sub]
    rfl
  rw [he]
  refine (vectorH1Mul_opNorm g _ _ δ δ hδ hδ da db).trans ?_
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith



omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma uniform_small_difference (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) {t : ℝ} (ht : t ∈ J) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝 t, ∀ x ∈ K,
      |φ (r, x) - φ (t, x)| < δ ∧
      Real.sqrt (g.inner x (gradFun g (fun y => φ (r, y) - φ (t, y)) x)
        (gradFun g (fun y => φ (r, y) - φ (t, y)) x)) < δ := by
  have hs := slice_smooth hJ hφ ht
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => φ p - φ (t, p.2)) (J ×ˢ (univ : Set M)) :=
    hφ.sub (hs.comp contMDiff_snd).contMDiffOn
  have hg := gradNorm_continuousOn g hJ hd
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  have hn := (hJ.prod isOpen_univ).mem_nhds (show (t, x) ∈ J ×ˢ univ from ⟨ht, trivial⟩)
  have hv := (hd.continuousOn (t, x) ⟨ht, trivial⟩).continuousAt hn
  have hgc := (hg (t, x) ⟨ht, trivial⟩).continuousAt hn
  have hv0 : |φ (t, x) - φ (t, x)| < δ := by simpa using hδ
  have hg0 : Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y) - φ (t, y)) x)
      (gradFun g (fun y => φ (t, y) - φ (t, y)) x)) < δ := by
    simpa only [sub_self, gradFun_zero, map_zero, LinearMap.zero_apply, Real.sqrt_zero] using hδ
  exact (hv.abs.eventually (gt_mem_nhds hv0)).and (hgc.eventually (gt_mem_nhds hg0))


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

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma restricted_gradient (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : U) :
    gradFun (g.restrictOpen U) (fun y : U => f y) x = gradFun g f (x : M) := by
  have hh := gradFun_restrictOpen g U f x (hf.mdifferentiable (by simp)).mdifferentiableAt
  rw [mfderiv_subtype_val_apply] at hh
  exact hh

omit [SigmaCompactSpace M] in
private lemma open_weight_continuous (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {a b : ℝ} (hab : Icc a b ⊆ J) :
    let q := g.restrictOpen U
    let f := fun p : ℝ × U => φ (p.1, (p.2 : M))
    ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f (t, x)),
    ∃ ha : ∀ t : Icc a b, ∀ x, |f (t, x)| ≤ A,
    ∃ hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => f (t, y)) x)
        (gradFun q (fun y => f (t, y)) x)) ≤ B,
    let W := fun t : Icc a b => vectorH1Mul q (fun x => f (t, x)) (hs t) A B hA hB
      (ha t) (hb t)
    Continuous W ∧ ∀ t, ‖W t‖ ≤ Real.sqrt (2 * (A ^ 2 + B ^ 2)) := by
  intro q f
  have hsM (t : Icc a b) := slice_smooth hJ hφ (hab t.property)
  have hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f (t, x)) :=
    fun t => (hsM t).comp contMDiff_subtype_val
  have hsub : Icc a b ×ˢ K ⊆ J ×ˢ (univ : Set M) := prod_mono hab (subset_univ K)
  obtain ⟨A₀, ha₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hφ.continuousOn.mono hsub)
  obtain ⟨B₀, hb₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((gradNorm_continuousOn g hJ hφ).mono hsub)
  let A := max A₀ 0
  let B := max B₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have ha : ∀ t : Icc a b, ∀ x : U, |f (t, x)| ≤ A := by
    intro t x
    have hh : |φ (t, (x : M))| ≤ A₀ := by
      simpa only [Real.norm_eq_abs] using ha₀ (t, (x : M)) ⟨t.property, hUK x.property⟩
    exact hh.trans (le_max_left _ _)
  have hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => f (t, y)) x)
        (gradFun q (fun y => f (t, y)) x)) ≤ B := by
    intro t x
    have hh := hb₀ (t, (x : M)) ⟨t.property, hUK x.property⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    change Real.sqrt (g.inner (x : M) _ _) ≤ B
    rw [restricted_gradient g U _ (hsM t) x]
    exact hh.trans (le_max_left _ _)
  refine ⟨A, B, hA, hB, hs, ha, hb, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / 4 := by positivity
    have he := uniform_small_difference g hJ hφ hK (hab t.property) hδ
    have het := continuous_subtype_val.continuousAt.tendsto.eventually he
    filter_upwards [het] with r hr
    have hda : ∀ x : U, |f (r, x) - f (t, x)| ≤ ε / 4 :=
      fun x => (hr x (hUK x.property)).1.le
    have hdb : ∀ x, Real.sqrt
        (q.inner x (gradFun q (fun y => f (r, y) - f (t, y)) x)
          (gradFun q (fun y => f (r, y) - f (t, y)) x)) ≤ ε / 4 := by
      intro x
      change Real.sqrt (g.inner (x : M) _ _) ≤ ε / 4
      rw [restricted_gradient g U _ ((hsM r).sub (hsM t)) x]
      exact (hr x (hUK x.property)).2.le
    rw [dist_eq_norm]
    exact (difference_bound q _ _ (hs r) (hs t) hA hB hδ.le
      (ha r) (ha t) (hb r) (hb t) hda hdb).trans_lt (by linarith)
  · intro t
    exact vectorH1Mul_opNorm q _ _ A B hA hB (ha t) (hb t)

private lemma weight_operator_calculus (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ θ : ℝ × M → ℝ}
    (hφ : ContinuousOn φ (J ×ˢ (univ : Set M)))
    (hθ : ContinuousOn θ (J ×ˢ (univ : Set M)))
    (hder : ∀ t ∈ J, ∀ x, HasDerivAt (fun r => φ (r, x)) (θ (t, x)) t)
    {a b : ℝ} (hlt : a < b) (hab : Icc a b ⊆ J)
    (A B C D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)))
    (hd : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ (t, x)))
    (ha : ∀ t : Icc a b, ∀ x, |φ (t, x)| ≤ A)
    (hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y)) x)
        (gradFun g (fun y => φ (t, y)) x)) ≤ B)
    (hc : ∀ t : Icc a b, ∀ x, |θ (t, x)| ≤ C)
    (hdg : ∀ t : Icc a b, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => θ (t, y)) x)
        (gradFun g (fun y => θ (t, y)) x)) ≤ D)
    (hV : Continuous (fun t : Icc a b => vectorH1Mul g (fun x => θ (t, x)) (hd t)
      C D hC hD (hc t) (hdg t))) :
    let W := fun t : Icc a b => vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB
      (ha t) (hb t)
    let V := fun t : Icc a b => vectorH1Mul g (fun x => θ (t, x)) (hd t) C D hC hD
      (hc t) (hdg t)
    let pt := projIcc a b hlt.le
    (∀ s t : Icc a b, W t - W s = ∫ r in (s : ℝ)..(t : ℝ), V (pt r)) ∧
    (∀ t (ht : t ∈ Icc a b),
      HasDerivWithinAt (fun r => W (pt r)) (V ⟨t, ht⟩) (Icc a b) t) ∧
    ContDiffOn ℝ 1 (fun r => W (pt r)) (Icc a b) := by
  intro W V pt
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
      have hh := core_pair_derivative g hJ hφ hθ hder U Z (hab hr')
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
  exact ⟨hftc, derivative_of_ftc hlt W V hV hftc⟩

private lemma time_actions_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} (hT : 0 < T)
    (W V : Icc (0 : ℝ) T → X →L[ℝ] X)
    (hC1 : ContDiffOn ℝ 1 (fun r => W (projIcc 0 T hT.le r)) (Icc (0 : ℝ) T))
    (hdt : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => W (projIcc 0 T hT.le r)) (V ⟨t, ht⟩) (Icc 0 T) t) :
    let pt := projIcc 0 T hT.le
    ∃ TW : timeH1 X T →L[ℝ] timeH1 X T,
    ∃ TD : timeH1 (X →L[ℝ] ℝ) T →L[ℝ] timeH1 (X →L[ℝ] ℝ) T,
    (∀ u, (TW u).initial = W ⟨0, le_rfl, hT.le⟩ u.initial ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T), (TW u).toFun t = W ⟨t, ht⟩ (u.toFun t)) ∧
      (TW u).deriv =ᵐ[timeMeasure T]
        (fun t => V (pt t) (u.toFun t) + W (pt t) (u.deriv t))) ∧
    ∀ p, (TD p).initial = p.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T),
        (TD p).toFun t = (p.toFun t).comp (W ⟨t, ht⟩)) ∧
      (TD p).deriv =ᵐ[timeMeasure T]
        (fun t => (p.toFun t).comp (V (pt t)) + (p.deriv t).comp (W (pt t))) := by
  obtain ⟨TW, hTW⟩ := time_action hT W V hC1 hdt
  let DMap := (ContinuousLinearMap.compL ℝ X
    X ℝ).flip
  have hDC1 : ContDiffOn ℝ 1 (fun r => DMap (W (projIcc 0 T hT.le r)))
      (Icc (0 : ℝ) T) := DMap.contDiff.comp_contDiffOn hC1
  have hDder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun r => DMap (W (projIcc 0 T hT.le r))) (DMap (V ⟨t, ht⟩))
        (Icc 0 T) t := DMap.hasFDerivAt.comp_hasDerivWithinAt t (hdt t ht)
  obtain ⟨TD, hTD⟩ := time_action hT (fun t => DMap (W t)) (fun t => DMap (V t)) hDC1 hDder
  exact ⟨TW, TD, hTW, hTD⟩

omit [SigmaCompactSpace M] in
/-- Ambient smooth weights act on native time-H1 tests and duals on precompact open domains. -/
theorem exists_native_open_weight_time_actions (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {T : ℝ} (hT : 0 < T) (hab : Icc (0 : ℝ) T ⊆ J) :
    let q := g.restrictOpen U
    let f := fun p : ℝ × U => φ (p.1, (p.2 : M))
    let θ := fun p : ℝ × U => deriv (fun r => f (r, p.2)) p.1
    ∃ A B C D : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B, ∃ hC : 0 ≤ C, ∃ hD : 0 ≤ D,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |f (t, x)| ≤ A,
    ∃ hb : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => f (t, y)) x)
        (gradFun q (fun y => f (t, y)) x)) ≤ B,
    ∃ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |θ (t, x)| ≤ C,
    ∃ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => θ (t, y)) x)
        (gradFun q (fun y => θ (t, y)) x)) ≤ D,
    let W := fun t : Icc (0 : ℝ) T => vectorH1Mul q (fun x => f (t, x)) (hs t) A B hA hB
      (ha t) (hb t)
    let V := fun t : Icc (0 : ℝ) T => vectorH1Mul q (fun x => θ (t, x)) (hd t) C D hC hD
      (hc t) (hdg t)
    let pt := projIcc 0 T hT.le
    Continuous W ∧ Continuous V ∧
    (∀ t, ‖W t‖ ≤ Real.sqrt (2 * (A ^ 2 + B ^ 2))) ∧
    (∀ t, ‖V t‖ ≤ Real.sqrt (2 * (C ^ 2 + D ^ 2))) ∧
    (∀ s t : Icc (0 : ℝ) T, W t - W s = ∫ r in (s : ℝ)..(t : ℝ), V (pt r)) ∧
    (∀ t (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => W (pt r)) (V ⟨t, ht⟩) (Icc 0 T) t) ∧
    ContDiffOn ℝ 1 (fun r => W (pt r)) (Icc (0 : ℝ) T) ∧
    ∃ TW : timeH1 (TensorH1Compl q 1 0) T →L[ℝ] timeH1 (TensorH1Compl q 1 0) T,
    ∃ TD : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T →L[ℝ]
      timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
    (∀ u, (TW u).initial = W ⟨0, le_rfl, hT.le⟩ u.initial ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T), (TW u).toFun t = W ⟨t, ht⟩ (u.toFun t)) ∧
      (TW u).deriv =ᵐ[timeMeasure T]
        (fun t => V (pt t) (u.toFun t) + W (pt t) (u.deriv t))) ∧
    ∀ p, (TD p).initial = p.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T),
        (TD p).toFun t = (p.toFun t).comp (W ⟨t, ht⟩)) ∧
      (TD p).deriv =ᵐ[timeMeasure T]
        (fun t => (p.toFun t).comp (V (pt t)) + (p.deriv t).comp (W (pt t))) := by
  intro q f θ
  let θM := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
  have hθM : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ θM
      (J ×ˢ (univ : Set M)) := by
    intro p hp
    exact (timeDeriv_smoothAt
      ((hφ p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))
      (by simp)).contMDiffWithinAt
  have hder : ∀ t ∈ J, ∀ x : U, HasDerivAt (fun r => f (r, x)) (θ (t, x)) t := by
    intro t ht x
    have hh := ((hφ (t, (x : M)) ⟨ht, mem_univ x⟩).contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := (x : M))))
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp) |>.hasDerivAt
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × U => (p.1, (p.2 : M))) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have hf : ContinuousOn f (J ×ˢ (univ : Set U)) :=
    hφ.continuousOn.comp hm.continuous.continuousOn (fun _ hp => ⟨hp.1, trivial⟩)
  have hθ : ContinuousOn θ (J ×ˢ (univ : Set U)) :=
    hθM.continuousOn.comp hm.continuous.continuousOn (fun _ hp => ⟨hp.1, trivial⟩)
  obtain ⟨A, B, hA, hB, hs, ha, hb, hW, hWb⟩ :=
    open_weight_continuous g hJ hφ hK U hUK hab
  obtain ⟨C, D, hC, hD, hd, hc, hdg, hV, hVb⟩ :=
    open_weight_continuous g hJ hθM hK U hUK hab
  let W := fun t : Icc (0 : ℝ) T => vectorH1Mul q (fun x => f (t, x)) (hs t) A B hA hB
    (ha t) (hb t)
  let V := fun t : Icc (0 : ℝ) T => vectorH1Mul q (fun x => θ (t, x)) (hd t) C D hC hD
    (hc t) (hdg t)
  obtain ⟨hftc, hdt, hC1⟩ := weight_operator_calculus q hJ hf hθ hder hT hab
    A B C D hA hB hC hD hs hd ha hb hc hdg hV
  exact ⟨A, B, C, D, hA, hB, hC, hD, hs, hd, ha, hb, hc, hdg,
    hW, hV, hWb, hVb, hftc, hdt, hC1, time_actions_pair hT W V hC1 hdt⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
