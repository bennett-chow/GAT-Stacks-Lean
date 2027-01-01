/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.WeightSpatialRegularity

/-! # Operator continuity of native compactly supported H1 weights -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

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

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma outside_support_zero (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {K : Set M} (hs : tsupport f ⊆ K) {x : M} (hx : x ∉ K) :
    f x = 0 ∧ gradFun g f x = 0 := by
  constructor
  · exact image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  · by_contra hn
    exact hx (hs (support_gradFun_subset g f hn))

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

/-- Jointly smooth weights with common compact support give the native H1 operator family. -/
theorem exists_vectorH1Weight_continuous (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    {a b : ℝ} (hab : Icc a b ⊆ J) :
    ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)),
    ∃ ha : ∀ t : Icc a b, ∀ x, |φ (t, x)| ≤ A,
    ∃ hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y)) x)
        (gradFun g (fun y => φ (t, y)) x)) ≤ B,
    let W := fun t : Icc a b => vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB
      (ha t) (hb t)
    Continuous W ∧
    (∀ t, ‖W t‖ ≤ Real.sqrt (2 * (A ^ 2 + B ^ 2))) ∧
    (∀ t (U : compactlySupportedSmoothTangentSections (I := I) (M := M)),
      W t (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) =
        smoothToTensorH1Compl g 1 0
          ⟨compactTangentTensorEquiv g (compactTangentMul (fun x => φ (t, x)) (hs t) U)⟩) ∧
    ∀ t (u : TensorH1Compl g 1 0),
      TensorH1ComplToTensorL2 g 1 0 (W t u) =
        vectorL2Mul g (fun x => φ (t, x)) (hs t) A hA (ha t)
          (TensorH1ComplToTensorL2 g 1 0 u) := by
  have hs : ∀ t : Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)) :=
    fun t => slice_smooth hJ hφ (hab t.property)
  have hsub : Icc a b ×ˢ K ⊆ J ×ˢ (univ : Set M) := prod_mono hab (subset_univ K)
  obtain ⟨A₀, ha₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hφ.continuousOn.mono hsub)
  obtain ⟨B₀, hb₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((gradNorm_continuousOn g hJ hφ).mono hsub)
  let A := max A₀ 0
  let B := max B₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have ha : ∀ t : Icc a b, ∀ x, |φ (t, x)| ≤ A := by
    intro t x
    by_cases hx : x ∈ K
    · have hh : |φ (t, x)| ≤ A₀ := by
        simpa only [Real.norm_eq_abs] using ha₀ (t, x) ⟨t.property, hx⟩
      exact hh.trans (le_max_left _ _)
    · rw [(outside_support_zero g (hsupp t (hab t.property)) hx).1, abs_zero]
      exact hA
  have hb : ∀ t : Icc a b, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y)) x)
        (gradFun g (fun y => φ (t, y)) x)) ≤ B := by
    intro t x
    by_cases hx : x ∈ K
    · have hh := hb₀ (t, x) ⟨t.property, hx⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
      exact hh.trans (le_max_left _ _)
    · rw [(outside_support_zero g (hsupp t (hab t.property)) hx).2]
      simpa using hB
  refine ⟨A, B, hA, hB, hs, ha, hb, ?_, ?_, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / 4 := by positivity
    have he := uniform_small_difference g hJ hφ hK (hab t.property) hδ
    have het := continuous_subtype_val.continuousAt.tendsto.eventually he
    filter_upwards [het] with r hr
    have hda : ∀ x, |φ (r, x) - φ (t, x)| ≤ ε / 4 := by
      intro x
      by_cases hx : x ∈ K
      · exact (hr x hx).1.le
      · rw [(outside_support_zero g (hsupp r (hab r.property)) hx).1,
          (outside_support_zero g (hsupp t (hab t.property)) hx).1]
        simpa using hδ.le
    have hdb : ∀ x, Real.sqrt
        (g.inner x (gradFun g (fun y => φ (r, y) - φ (t, y)) x)
          (gradFun g (fun y => φ (r, y) - φ (t, y)) x)) ≤ ε / 4 := by
      intro x
      by_cases hx : x ∈ K
      · exact (hr x hx).2.le
      · have hz : gradFun g (fun y => φ (r, y) - φ (t, y)) x = 0 := by
          rw [gradFun_sub g ((hs r).mdifferentiable (by simp) x)
            ((hs t).mdifferentiable (by simp) x),
            (outside_support_zero g (hsupp r (hab r.property)) hx).2,
            (outside_support_zero g (hsupp t (hab t.property)) hx).2, sub_self]
        rw [hz]
        simpa using hδ.le
    rw [dist_eq_norm]
    exact (difference_bound g _ _ (hs r) (hs t) hA hB hδ.le
      (ha r) (ha t) (hb r) (hb t) hda hdb).trans_lt (by linarith)
  · intro t
    exact vectorH1Mul_opNorm g _ _ A B hA hB (ha t) (hb t)
  · intro t U
    exact vectorH1Mul_core g _ _ A B hA hB (ha t) (hb t) U
  · intro t u
    exact DFunLike.congr_fun (vectorH1Mul_toL2 g _ _ A B hA hB (ha t) (hb t)) u

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
