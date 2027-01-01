/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingExcessTimeSecant
import RicciFlow.Analysis.Sobolev.SameExcessTestAdmission
import RicciFlow.Analysis.Sobolev.VectorRelativeExcessTest
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion

/-! # Relative admission of the same moving positive-excess profiles -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {D : RealTimeInterval}

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)
open ScalarComparison in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

open ScalarComparison in
private theorem flat_norm_ae (g : SmoothRiemannianMetric I M)
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g) (X : Core (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (hF : F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    physicalNorm g (F (compactTangentTensorEquiv g X)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
  rw [hF, physicalNorm_oneL2]
  apply (coreNormL2_ae g α).trans
  filter_upwards with x
  change Real.sqrt (covectorPair g x (asCovector α.val x) (asCovector α.val x)) = _
  rw [hα]
  change Real.sqrt (g.inner x (X.val x) (metricSharp g x (g.inner x (X.val x)).toLinearMap)) = _
  rw [sharp_flat]


open ScalarComparison in
private lemma physical_duality (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → ScalarL2 g) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g)
    (hF : ∀ X : Core (I := I) (M := M),
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    ∀ u, N u = physicalNorm g (F u) := by
  have he : N = (physicalNorm g) ∘ F := by
    apply (denseRange_compactTangentTensorL2 g).equalizer hN.continuous
      ((physicalNorm_lipschitz g).continuous.comp F.continuous)
    funext X
    obtain ⟨α, hα, hc⟩ := hF X
    have hn := hNc (compactTangentTensorEquiv g X)
    simp only [compactTangentTensorEquiv_apply] at hn
    erw [reconstructVectorField_vectorCoreToTensor] at hn
    exact Lp.ext (hn.trans (flat_norm_ae g F X α hα hc).symm)
  exact fun u => congrFun he u

omit [I.Boundaryless] in
private lemma physical_properties (q : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor q 1 0,
      N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
        (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
          (reconstructVectorField q S x)))) :
    ∀ u, ‖N u‖ = ‖u‖ ∧ ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ N u x := by
  obtain ⟨N₀, h₀, _⟩ := VectorPhysicalNorm.exists_unique_physical_vector_norm q
  have he : N = N₀ := by
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous h₀.1.continuous
    funext S
    exact Lp.ext ((hNc S).trans (h₀.2.1 S).symm)
  rw [he]
  exact h₀.2.2.1


open ScalarComparison in
private lemma native_aligned_unique (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → ScalarL2 g) (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (u v w : TensorL2 1 0 g) (b : ScalarL2 g)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ N u x)
    (hv : N v = b ∧ ⟪u, v⟫_ℝ = ⟪N u, b⟫_ℝ)
    (hw : N w = b ∧ ⟪u, w⟫_ℝ = ⟪N u, b⟫_ℝ) : v = w := by
  obtain ⟨F, _, hFcore, _, _⟩ := exists_vector_covector_metric_duality g
  have hF := physical_duality g N hN hcore F (fun X => by
    obtain ⟨α, hα, h0, _⟩ := hFcore X
    exact ⟨α, hα, h0⟩)
  apply F.injective
  apply aligned_unique g (F u) (F v) (F w) b
  · simpa only [← hF] using hb
  · simpa only [Aligned, ← hF, F.inner_map_map] using hv
  · simpa only [Aligned, ← hF, F.inner_map_map] using hw

private lemma scalar_pos_self (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g a x) :
    scalarH1PosPart g a = a := by
  apply scalarH1ToL2_injective g
  apply Lp.ext
  filter_upwards [scalarH1PosPart_scalar g a, ha] with x hx hz
  exact hx.trans (max_eq_left hz)

private lemma scalar_positive_cross (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ⟪scalarH1ToL2 g a, scalarH1ToL2 g (scalarH1PosPart g a)⟫_ℝ =
      ⟪scalarH1ToL2 g (scalarH1PosPart g a),
        scalarH1ToL2 g (scalarH1PosPart g a)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarH1PosPart_scalar g a] with x hx
  simp only [Real.inner_apply, hx]
  by_cases ha : 0 ≤ scalarH1ToL2 g a x
  · rw [max_eq_left ha]
  · rw [max_eq_right (le_of_not_ge ha)]
    ring

private lemma fixed_relative_excess
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a d : TensorH1Compl g 1 0) (k h l : TensorH1Compl g 0 0)
    (Z : TensorH1Compl g 0 0 → TensorH1Compl g 1 0) (A B : ℝ≥0)
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (hl : scalarH1ToL2 g l = N (TensorH1ComplToTensorL2 g 1 0 (a - d)))
    (hZb : ∀ z, ‖Z z‖ ^ 2 ≤ (A : ℝ) + (B : ℝ) * ‖z‖ ^ 2)
    (hZ : ∀ z, (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g z x) →
      let b := scalarH1PosPart g (l - z)
      N (TensorH1ComplToTensorL2 g 1 0 (Z z)) = scalarH1ToL2 g b ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 (a - d), TensorH1ComplToTensorL2 g 1 0 (Z z)⟫_ℝ -
        ⟪scalarH1ToL2 g z, scalarH1ToL2 g b⟫_ℝ =
          ⟪scalarH1ToL2 g b, scalarH1ToL2 g b⟫_ℝ)
    (hd : d ∈ vectorRelativeFormDomain g (U : Set M))
    (hh : h ∈ scalarRelativeFormDomain g (U : Set M))
    (hdom : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g h x ∧ scalarH1ToL2 g h x ≤ scalarH1ToL2 g k x ∧
        N (TensorH1ComplToTensorL2 g 1 0 a) x ≤ scalarH1ToL2 g k x) :
    let b := scalarH1PosPart g (l - (k - h))
    b ∈ scalarRelativeFormDomain g (U : Set M) ∧
      Z (k - h) ∈ vectorRelativeFormDomain g (U : Set M) := by
  let R := fun b => Z (l - b)
  let A' : ℝ≥0 := ⟨(A : ℝ) + 2 * (B : ℝ) * ‖l‖ ^ 2, by positivity⟩
  let B' : ℝ≥0 := 2 * B
  have hRb (b : TensorH1Compl g 0 0) :
      ‖R b‖ ^ 2 ≤ (A' : ℝ) + (B' : ℝ) * ‖b‖ ^ 2 := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le l b) 2
    have hs : ‖l - b‖ ^ 2 ≤ 2 * ‖l‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      nlinarith [sq_nonneg (‖l‖ - ‖b‖)]
    have hm := mul_le_mul_of_nonneg_left hs B.property
    have hz := hZb (l - b)
    change ‖Z (l - b)‖ ^ 2 ≤ ((A : ℝ) + 2 * (B : ℝ) * ‖l‖ ^ 2) +
      2 * (B : ℝ) * ‖b‖ ^ 2
    calc
      _ ≤ (A : ℝ) + (B : ℝ) * ‖l - b‖ ^ 2 := hz
      _ ≤ (A : ℝ) + (B : ℝ) * (2 * ‖l‖ ^ 2 + 2 * ‖b‖ ^ 2) :=
        add_le_add le_rfl hm
      _ = _ := by ring
  have hRa (b : TensorH1Compl g 0 0)
      (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        0 ≤ scalarH1ToL2 g b x ∧
          scalarH1ToL2 g b x ≤ N (TensorH1ComplToTensorL2 g 1 0 (a - d)) x) :
      N (TensorH1ComplToTensorL2 g 1 0 (R b)) = scalarH1ToL2 g b ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 (a - d), TensorH1ComplToTensorL2 g 1 0 (R b)⟫_ℝ =
        ⟪N (TensorH1ComplToTensorL2 g 1 0 (a - d)), scalarH1ToL2 g b⟫_ℝ := by
    have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g (l - b) x := by
      filter_upwards [hb, Lp.coeFn_sub (scalarH1ToL2 g l) (scalarH1ToL2 g b)] with x hx hs
      rw [map_sub, hs, Pi.sub_apply, hl]
      exact sub_nonneg.mpr hx.2
    have he : scalarH1PosPart g (l - (l - b)) = b := by
      rw [sub_sub_cancel]
      exact scalar_pos_self g b (hb.mono (fun _ hx => hx.1))
    obtain ⟨hn, hm⟩ := hZ (l - b) hz
    rw [he] at hn hm
    refine ⟨hn, ?_⟩
    rw [← hl]
    change ⟪_, TensorH1ComplToTensorL2 g 1 0 (Z (l - b))⟫_ℝ = _
    simp only [map_sub, inner_sub_left] at hm ⊢
    linarith
  intro b
  obtain ⟨hbr, hRbr⟩ := vectorRelativeFormDomain_excess_test g U N a d k h l R A' B'
    hN hcore hRb hRa hl hd hh hdom
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g (k - h) x := by
    filter_upwards [hdom, Lp.coeFn_sub (scalarH1ToL2 g k) (scalarH1ToL2 g h)] with x hx hs
    rw [map_sub, hs, Pi.sub_apply]
    exact sub_nonneg.mpr hx.2.1
  have had : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g b x ∧
        scalarH1ToL2 g b x ≤ N (TensorH1ComplToTensorL2 g 1 0 (a - d)) x := by
    have hn := (physical_properties g N hN hcore
      (TensorH1ComplToTensorL2 g 1 0 (a - d))).2
    filter_upwards [scalarH1PosPart_scalar g (l - (k - h)), hz, hn,
      Lp.coeFn_sub (scalarH1ToL2 g l) (scalarH1ToL2 g (k - h))] with x hx hp hn hs
    change scalarH1ToL2 g b x = _ at hx
    rw [map_sub, hs, Pi.sub_apply, hl] at hx
    rw [hx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ hp) hn⟩
  have he : Z (k - h) = R b := by
    apply vectorH1ToTensorL2_injective g
    apply native_aligned_unique g N hN hcore _ _ _ (scalarH1ToL2 g b) had
    · obtain ⟨hn, hm⟩ := hZ (k - h) hz
      have hp := scalar_positive_cross g (l - (k - h))
      change ⟪scalarH1ToL2 g (l - (k - h)), scalarH1ToL2 g b⟫_ℝ = _ at hp
      rw [map_sub, inner_sub_left, hl] at hp
      exact ⟨hn, by linarith⟩
    · exact hRa b had
  exact ⟨hbr, he.symm ▸ hRbr⟩

private lemma scalar_transport_nonnegative
    (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (a : TensorH1Compl q 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g (scalarH1MetricEquiv q g hb a) x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q a x := by
  have hr := metricUniformEquivalentOn_symm hb
  have hac : (riemannianVolumeMeasure I M q).AbsolutelyContinuous
      (riemannianVolumeMeasure I M g) :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le g q
      (zero_lt_one.trans_le hr.1) (fun x v => (hr.2 x (mem_univ x) v).2))
  filter_upwards [hac.ae_le ha, (scalarH1MetricEquiv_ae q g hb a).1] with x hx he
  exact he ▸ hx

private lemma transported_excess_slice
    (q g : SmoothRiemannianMetric I M) {C B A : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (hA : VectorConnectionBound q g B) (hA0 : 0 ≤ A)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (L : TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (Z : TensorH1Compl q 1 0 × TensorH1Compl q 0 0 → TensorH1Compl q 1 0)
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (hL : ∀ a, scalarH1ToL2 g (scalarH1MetricEquiv q g hb (L a)) =
      N (TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA a)))
    (hZb : ∀ a k, ‖Z (a, k)‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2))
    (hZ : ∀ a k, (∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L a - k)
      let F := vectorH1MetricEquiv q g hb hA
      let T := scalarH1MetricEquiv q g hb
      N (TensorH1ComplToTensorL2 g 1 0 (F (Z (a, k)))) = scalarH1ToL2 g (T b) ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 (F a),
        TensorH1ComplToTensorL2 g 1 0 (F (Z (a, k)))⟫_ℝ -
          ⟪scalarH1ToL2 g (T k), scalarH1ToL2 g (T b)⟫_ℝ =
            ⟪scalarH1ToL2 g (T b), scalarH1ToL2 g (T b)⟫_ℝ)
    (U : TopologicalSpace.Opens M)
    (a d : TensorH1Compl q 1 0) (k h : TensorH1Compl q 0 0)
    (hd : d ∈ vectorRelativeFormDomain q (U : Set M))
    (hh : h ∈ scalarRelativeFormDomain q (U : Set M))
    (hdom : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g (scalarH1MetricEquiv q g hb h) x ∧
      scalarH1ToL2 g (scalarH1MetricEquiv q g hb h) x ≤
        scalarH1ToL2 g (scalarH1MetricEquiv q g hb k) x ∧
      N (TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA a)) x ≤
        scalarH1ToL2 g (scalarH1MetricEquiv q g hb k) x) :
    scalarH1PosPart q (L (a - d) - (k - h)) ∈ scalarRelativeFormDomain q (U : Set M) ∧
      Z (a - d, k - h) ∈ vectorRelativeFormDomain q (U : Set M) := by
  let F := vectorH1MetricEquiv q g hb hA
  let T := scalarH1MetricEquiv q g hb
  let R := fun z : TensorH1Compl g 0 0 => F (Z (a - d, T.symm z))
  let A' : ℝ≥0 := ⟨‖F.toContinuousLinearMap‖ ^ 2 * A * ‖a - d‖ ^ 2, by positivity⟩
  let B' : ℝ≥0 := ⟨‖F.toContinuousLinearMap‖ ^ 2 * A *
    ‖T.symm.toContinuousLinearMap‖ ^ 2, by positivity⟩
  have hRb (z : TensorH1Compl g 0 0) :
      ‖R z‖ ^ 2 ≤ (A' : ℝ) + (B' : ℝ) * ‖z‖ ^ 2 := by
    have hf := pow_le_pow_left₀ (norm_nonneg _)
      (F.toContinuousLinearMap.le_opNorm (Z (a - d, T.symm z))) 2
    have ht := pow_le_pow_left₀ (norm_nonneg _)
      (T.symm.toContinuousLinearMap.le_opNorm z) 2
    simp only [mul_pow] at hf ht
    have hz := hZb (a - d) (T.symm z)
    calc
      _ ≤ ‖F.toContinuousLinearMap‖ ^ 2 * ‖Z (a - d, T.symm z)‖ ^ 2 := hf
      _ ≤ ‖F.toContinuousLinearMap‖ ^ 2 *
          (A * (‖a - d‖ ^ 2 + ‖T.symm z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hz (sq_nonneg _)
      _ ≤ ‖F.toContinuousLinearMap‖ ^ 2 *
          (A * (‖a - d‖ ^ 2 + ‖T.symm.toContinuousLinearMap‖ ^ 2 * ‖z‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hA0) (sq_nonneg _)
      _ = _ := by
        change _ = ‖F.toContinuousLinearMap‖ ^ 2 * A * ‖a - d‖ ^ 2 +
          (‖F.toContinuousLinearMap‖ ^ 2 * A * ‖T.symm.toContinuousLinearMap‖ ^ 2) * ‖z‖ ^ 2
        ring
  have hpos (z : TensorH1Compl g 0 0) :
      T (scalarH1PosPart q (L (a - d) - T.symm z)) =
        scalarH1PosPart g (T (L (a - d)) - z) := by
    rw [scalarH1MetricEquiv_posPart, map_sub, T.apply_symm_apply]
  have hR (z : TensorH1Compl g 0 0)
      (hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g z x) :
      let b := scalarH1PosPart g (T (L (a - d)) - z)
      N (TensorH1ComplToTensorL2 g 1 0 (R z)) = scalarH1ToL2 g b ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 (F a - F d),
        TensorH1ComplToTensorL2 g 1 0 (R z)⟫_ℝ -
          ⟪scalarH1ToL2 g z, scalarH1ToL2 g b⟫_ℝ =
            ⟪scalarH1ToL2 g b, scalarH1ToL2 g b⟫_ℝ := by
    have hq := scalar_transport_nonnegative q g hb (T.symm z)
      (by change ∀ᵐ x ∂riemannianVolumeMeasure I M g,
            0 ≤ scalarH1ToL2 g (T (T.symm z)) x
          simpa only [T.apply_symm_apply] using hz)
    have hr := hZ (a - d) (T.symm z) hq
    dsimp only at hr
    change N (TensorH1ComplToTensorL2 g 1 0 (R z)) =
      scalarH1ToL2 g (T (scalarH1PosPart q (L (a - d) - T.symm z))) ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 (F (a - d)),
        TensorH1ComplToTensorL2 g 1 0 (R z)⟫_ℝ -
        ⟪scalarH1ToL2 g (T (T.symm z)),
          scalarH1ToL2 g (T (scalarH1PosPart q (L (a - d) - T.symm z)))⟫_ℝ =
        ⟪scalarH1ToL2 g (T (scalarH1PosPart q (L (a - d) - T.symm z))),
          scalarH1ToL2 g (T (scalarH1PosPart q (L (a - d) - T.symm z)))⟫_ℝ at hr
    simpa only [hpos z, map_sub, T.apply_symm_apply] using hr
  have hvrel := vectorH1MetricEquiv_relative q g hb hA (U : Set M)
  have hsrel := scalarH1MetricEquiv_relative q g hb (U : Set M)
  have hfd : F d ∈ vectorRelativeFormDomain g (U : Set M) := by
    change F d ∈ (vectorRelativeFormDomain g (U : Set M) : Set _)
    rw [← hvrel]
    exact ⟨d, hd, rfl⟩
  have hth : T h ∈ scalarRelativeFormDomain g (U : Set M) := by
    change T h ∈ (scalarRelativeFormDomain g (U : Set M) : Set _)
    rw [← hsrel]
    exact ⟨h, hh, rfl⟩
  have hl : scalarH1ToL2 g (T (L (a - d))) =
      N (TensorH1ComplToTensorL2 g 1 0 (F a - F d)) := by
    simpa only [map_sub] using hL (a - d)
  obtain ⟨hbr, hzr⟩ := fixed_relative_excess g U N (F a) (F d) (T k) (T h)
    (T (L (a - d))) R A' B' hN hcore hl hRb hR hfd hth hdom
  have hp : T (scalarH1PosPart q (L (a - d) - (k - h))) =
      scalarH1PosPart g (T (L (a - d)) - (T k - T h)) := by
    rw [scalarH1MetricEquiv_posPart, map_sub, map_sub]
  rw [← hp] at hbr
  change T (scalarH1PosPart q (L (a - d) - (k - h))) ∈
    (scalarRelativeFormDomain g (U : Set M) : Set _) at hbr
  rw [← hsrel] at hbr
  obtain ⟨b, hb', he⟩ := hbr
  have hbe := T.injective he
  have hze : R (T k - T h) = F (Z (a - d, k - h)) := by
    dsimp only [R]
    rw [← map_sub T k h, T.symm_apply_apply]
  rw [hze] at hzr
  change F (Z (a - d, k - h)) ∈ (vectorRelativeFormDomain g (U : Set M) : Set _) at hzr
  rw [← hvrel] at hzr
  obtain ⟨z, hz', hez⟩ := hzr
  exact ⟨hbe ▸ hb', F.injective hez ▸ hz'⟩


/-- The existing moving excess profiles are admitted on every original relative test domain. -/
theorem exists_native_relative_excess_profiles
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
    (hlt : lo < hi) (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS) :
    let g := S.family.metric
    let K := Icc lo hi
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
        (Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0),
        (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
          N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
            (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
              (reconstructVectorField (g t) S x)))) ∧
        Continuous (fun p => scalarH1ToL2 q (L p)) ∧
        @Measurable _ _ (borel _) (borel _) L ∧
        @Measurable _ _ (borel _) (borel _) Z ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0),
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
            N t (TensorH1ComplToTensorL2 (g t) 1 0
              (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          let b := scalarH1PosPart q (L (t, a) - k)
          ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let b := scalarH1PosPart q (L (t, a) - k)
          L (t, Z (t, (a, k))) = b ∧
          vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
            scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
          scalarMetricFamilyEnergy q g hb t b b ≤
            vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
              scalarMetricFamilyEnergy q g hb t k b ∧
          ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
            let b' := scalarH1PosPart q (L (t, a') - k')
            2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
              scalarMetricFamilyMass q g hb t (k' - k) b) ≤
                scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
        (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let β : K → TensorH1Compl q 0 0 := fun r =>
            scalarH1PosPart q (L (r, a) - k)
          let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
          let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
                (Z (r, (a, k))))
          let Q : K → ℝ := fun r =>
            -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
          (∀ (s t : K),
            IntervalIntegrable (fun r => Q (projIcc lo hi hlt.le r)) volume (s : ℝ) (t : ℝ) ∧
            scalarMetricFamilyMass q g hb t (β t) (β t) -
              scalarMetricFamilyMass q g hb s (β s) (β s) =
                ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc lo hi hlt.le r)) ∧
          ∀ r : K,
            let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
            let b := scalarH1ToL2 (g r)
              (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
            Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
              (riemannianVolumeMeasure I M (g r)) ∧
            Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
              ∫ x, metricScalarAt (g r) x * (κ x * b x)
                ∂riemannianVolumeMeasure I M (g r)) ∧
        (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
          let b := scalarH1PosPart q (L (s, a) - k)
          let b' := scalarH1PosPart q (L (t, a') - k')
          let b₀ := scalarH1PosPart q (L (t, a) - k)
          let z := Z (s, (a, k))
          let z' := Z (t, (a', k'))
          let mv := vectorMetricFamilyMass q g hb hA
          let ms := scalarMetricFamilyMass q g hb
          2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
            (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
              2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b'))) ∧
        (∀ (U : TopologicalSpace.Opens M) (t : K)
          (a d : TensorH1Compl q 1 0) (k h : TensorH1Compl q 0 0),
          d ∈ vectorRelativeFormDomain q (U : Set M) →
          h ∈ scalarRelativeFormDomain q (U : Set M) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
            0 ≤ scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ∧
            scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ≤
              scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x ∧
            N t (TensorH1ComplToTensorL2 (g t) 1 0
              (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) x ≤
              scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x) →
          let b := scalarH1PosPart q (L (t, a - d) - (k - h))
          b ∈ scalarRelativeFormDomain q (U : Set M) ∧
            Z (t, (a - d, k - h)) ∈ vectorRelativeFormDomain q (U : Set M)) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K),
          Measurable τ → ∀ (U : TopologicalSpace.Opens M)
            (a d : Ω → TensorH1Compl q 1 0) (k h : Ω → TensorH1Compl q 0 0),
          MemLp a 2 μ → MemLp d 2 μ → MemLp k 2 μ → MemLp h 2 μ →
          (∀ᵐ r ∂μ, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
            h r ∈ scalarRelativeFormDomain q (U : Set M)) →
          (∀ᵐ r ∂μ, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (τ r)),
            0 ≤ scalarH1ToL2 (g (τ r))
              (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ∧
            scalarH1ToL2 (g (τ r))
              (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ≤
              scalarH1ToL2 (g (τ r))
                (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x ∧
            N (τ r) (TensorH1ComplToTensorL2 (g (τ r)) 1 0
              (vectorH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property)
                (hA (τ r) (τ r).property) (a r))) x ≤
              scalarH1ToL2 (g (τ r))
                (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x) →
          let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
          let β := fun r => scalarH1PosPart q (L (τ r, a r - d r) - (k r - h r))
          let W := fun r => (Z (τ r, (a r - d r, k r - h r)), -β r)
          MemLp W 2 μ ∧
            ∀ᵐ r ∂μ, ∃ v s,
              (vectorOpenH1Isometry q U v, scalarOpenH1Isometry q U s) = W r := by
  intro g K
  obtain ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, hFTC, hsec⟩ :=
    exists_moving_vector_excess_time_secant S hS q hlt hKD hb hA hKR hKS hR hSc
  have hrelative (U : TopologicalSpace.Opens M) (t : K)
      (a d : TensorH1Compl q 1 0) (k h : TensorH1Compl q 0 0)
      (hd : d ∈ vectorRelativeFormDomain q (U : Set M))
      (hh : h ∈ scalarRelativeFormDomain q (U : Set M))
      (hdom : ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        0 ≤ scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ∧
        scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x ∧
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x) :
      scalarH1PosPart q (L (t, a - d) - (k - h)) ∈ scalarRelativeFormDomain q (U : Set M) ∧
        Z (t, (a - d, k - h)) ∈ vectorRelativeFormDomain q (U : Set M) := by
    apply transported_excess_slice q (g t) (hb t t.property) (hA t t.property)
      (zero_le_one.trans hA1) (N t) (fun u => L (t, u)) (fun p => Z (t, p))
      (hN t).1 (hN t).2 (hL t) ?_ ?_ U a d k h hd hh hdom
    · intro u z
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hbound t u z)
    · intro u z hz
      have ht := htest t u z hz
      have hn := hL t (Z (t, (u, z)))
      rw [ht.1] at hn
      exact ⟨hn.symm, ht.2.1⟩
  refine ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, hFTC, hsec,
    hrelative, ?_⟩
  intro Ω _ μ τ hτ U a d k h ha hd hk hh hrel hdom σ β W
  have hmem := (moving_vector_excess_memLp q L Z hLm hZm hbound μ τ hτ
    (a - d) (k - h) (ha.sub hd) (hk.sub hh)).2.2
  refine ⟨hmem, ?_⟩
  filter_upwards [hrel, hdom] with r hr hdomr
  obtain ⟨hbr, hzr⟩ := hrelative U (τ r) (a r) (d r) (k r) (h r) hr.1 hr.2 hdomr
  have hneg := (scalarRelativeFormDomain q (U : Set M)).neg_mem hbr
  rw [← scalarOpenH1Isometry_range q U] at hneg
  rw [← vectorOpenH1Isometry_range q U] at hzr
  obtain ⟨v, hv⟩ := hzr
  obtain ⟨s, hs⟩ := hneg
  exact ⟨v, s, Prod.ext hv hs⟩

end DifferentialGeometry.PDE.RicciFlow
