/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedVectorEnergy
import RicciFlow.Analysis.Sobolev.VectorQuotientEnergy

/-! # Exact native reciprocal-row energy rate -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma h1_weight_transport (q r : SmoothRiemannianMetric I M) {C D : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) q r C) (hc : VectorConnectionBound q r D)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (A Bq Br : ℝ) (hA : 0 ≤ A) (hBq : 0 ≤ Bq) (hBr : 0 ≤ Br)
    (ha : ∀ x, |φ x| ≤ A)
    (hbq : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ Bq)
    (hbr : ∀ x, Real.sqrt (r.inner x (gradFun r φ x) (gradFun r φ x)) ≤ Br)
    (a : TensorH1Compl q 1 0) :
    vectorH1MetricEquiv q r he hc (vectorH1Mul q φ hφ A Bq hA hBq ha hbq a) =
      vectorH1Mul r φ hφ A Br hA hBr ha hbr (vectorH1MetricEquiv q r he hc a) := by
  refine (denseRange_compactTangentTensorH1 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  change vectorH1MetricEquiv q r he hc
    (vectorH1Mul q φ hφ A Bq hA hBq ha hbq
      (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q U⟩)) = _
  have ht (Z : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
      vectorH1MetricEquiv q r he hc
        (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q Z⟩) =
      smoothToTensorH1Compl r 1 0 ⟨compactTangentTensorEquiv r Z⟩ :=
    vectorH1MetricEquiv_tangent q r he hc Z
  exact (congrArg (vectorH1MetricEquiv q r he hc)
    (vectorH1Mul_core q φ hφ A Bq hA hBq ha hbq U)).trans
    ((ht (compactTangentMul φ hφ U)).trans
      ((vectorH1Mul_core r φ hφ A Br hA hBr ha hbr U).symm.trans
        (congrArg (vectorH1Mul r φ hφ A Br hA hBr ha hbr) (ht U).symm)))

omit [I.Boundaryless] in
private lemma l2_weight_transport (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) q r C)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (a : TensorL2 1 0 q) :
    vectorL2MetricEquiv q r he (vectorL2Mul q φ hφ A hA ha a) =
      vectorL2Mul r φ hφ A hA ha (vectorL2MetricEquiv q r he a) := by
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [vectorL2Mul_core, vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent,
    vectorL2Mul_core]

private lemma scalar_quotient_cancellation (g : SmoothRiemannianMetric I M)
    (k δ : M → ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k) (hδ : ContMDiff I 𝓘(ℝ, ℝ) ∞ δ)
    (hpos : ∀ x, 0 < k x)
    (hδeq : ∀ x, δ x = -ΔG g ⟨k, hk⟩ x / k x ^ 2 + metricScalarAt g x / k x)
    {KS : ℝ} (hSc : ∀ x, |metricScalarAt g x| ≤ KS)
    (Ai Ad Dk : ℝ) (hAi : 0 ≤ Ai) (hAd : 0 ≤ Ad) (hDk : 0 ≤ Dk)
    (hai : ∀ x, |(k x)⁻¹| ≤ Ai) (had : ∀ x, |δ x| ≤ Ad)
    (hdk : ∀ x, |ΔG g ⟨k, hk⟩ x| ≤ Dk) (a : TensorL2 1 0 g) :
    let hi := hk.inv₀ (fun x => (hpos x).ne')
    let b := vectorL2Mul g (fun x => (k x)⁻¹) hi Ai hAi hai a
    ⟪vectorL2Mul g δ hδ Ad hAd had a, a⟫_ℝ - vectorL2ScalarForm g hSc b a =
      -⟪vectorL2Mul g (ΔG g ⟨k, hk⟩) (Δ_g_contMDiff g ⟨k, hk⟩) Dk hDk hdk b, b⟫_ℝ := by
  dsimp only
  refine (denseRange_compactTangentTensorL2 g).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  let hi := hk.inv₀ (fun x => (hpos x).ne')
  let V := compactTangentMul (fun x => (k x)⁻¹) hi U
  rw [vectorL2Mul_core g (fun x => (k x)⁻¹) hi Ai hAi hai U]
  have hd := vectorL2Mul_pairing_core g δ hδ Ad hAd had U U
  have hs := vectorL2ScalarForm_core g hSc V U
  have hl := vectorL2Mul_pairing_core g (ΔG g ⟨k, hk⟩)
    (Δ_g_contMDiff g ⟨k, hk⟩) Dk hDk hdk V V
  rw [hd.2, hs.2, hl.2, ← integral_sub hd.1 hs.1, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  change δ x * g.inner x (U.val x) (U.val x) -
    metricScalarAt g x * g.inner x ((k x)⁻¹ • U.val x) (U.val x) =
    -(ΔG g ⟨k, hk⟩ x * g.inner x ((k x)⁻¹ • U.val x) ((k x)⁻¹ • U.val x))
  rw [hδeq]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(hpos x).ne']
  ring


private lemma native_rate_algebra (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x, |metricScalarAt (g t) x| ≤ KS) (t : K)
    (W V : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0)
    (L Ld : TensorL2 1 0 q →L[ℝ] TensorL2 1 0 q)
    (hW : ∀ z, TensorH1ComplToTensorL2 q 1 0 (W z) = L (TensorH1ComplToTensorL2 q 1 0 z))
    (hV : ∀ z, TensorH1ComplToTensorL2 q 1 0 (V z) = Ld (TensorH1ComplToTensorL2 q 1 0 z))
    (a : TensorH1Compl q 1 0) :
    let i := TensorH1ComplToTensorL2 q 1 0
    let H := vectorL2MetricEquiv q (g t) (hb t t.property)
    let m := vectorMetricFamilyMass q g hb hA t
    let f := vectorMetricFamilyFlux q g hb hA hR t
    let e := vectorMetricFamilyEnergy q g hb hA t
    let J₀ := vectorL2FamilyMass q g hb t
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc t
    2 * (m a (V a) + f a (W a)) -
        ((R₀.comp L + J₀.comp Ld) (i a) (i a)) =
      -2 * e a (W a) + m a (V a) -
        vectorL2ScalarForm (g t) (hSc t t.property) (H (L (i a))) (H (i a)) := by
  intro i H m f e J₀ R₀
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let j := TensorH1ComplToTensorL2 (g t) 1 0
  have he (z : TensorH1Compl q 1 0) : H (i z) = j (F z) :=
    (DFunLike.congr_fun (vectorH1MetricEquiv_toL2 q (g t)
      (hb t t.property) (hA t t.property)) z).symm
  have heW : H (L (i a)) = j (F (W a)) := by rw [← hW, he]
  have heV : H (Ld (i a)) = j (F (V a)) := by rw [← hV, he]
  have hr : R₀ (L (i a)) (i a) =
      2 * vectorL2RicciForm (g t) (hR t t.property) (H (L (i a))) (H (i a)) +
        vectorL2ScalarForm (g t) (hSc t t.property) (H (L (i a))) (H (i a)) := by
    simp [R₀, vectorL2FamilyMassRate, H, two_smul, two_mul]
  change 2 * (m a (V a) + f a (W a)) -
      (R₀ (L (i a)) (i a) + J₀ (Ld (i a)) (i a)) = _
  rw [hr]
  change 2 * (⟪j (F a), j (F (V a))⟫_ℝ +
      (vectorL2RicciForm (g t) (hR t t.property) (j (F a)) (j (F (W a))) -
        vectorH1Energy (g t) (F a) (F (W a)))) -
      (2 * vectorL2RicciForm (g t) (hR t t.property) (H (L (i a))) (H (i a)) +
        vectorL2ScalarForm (g t) (hSc t t.property) (H (L (i a))) (H (i a)) +
          ⟪H (Ld (i a)), H (i a)⟫_ℝ) =
    -2 * vectorH1Energy (g t) (F a) (F (W a)) + ⟪j (F a), j (F (V a))⟫_ℝ -
      vectorL2ScalarForm (g t) (hSc t t.property) (H (L (i a))) (H (i a))
  rw [heW, heV, he]
  rw [real_inner_comm (j (F (V a))), vectorL2RicciForm_symm (g t) (hR t t.property)
    (j (F (W a)))]
  ring

/-- The actual native reciprocal-row rate is minus twice its nonnegative quotient energy. -/
theorem native_vector_quotient_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x, |metricScalarAt (g t) x| ≤ KS)
    (t : K) (k δ : M → ℝ)
    (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k) (hδ : ContMDiff I 𝓘(ℝ, ℝ) ∞ δ)
    (hpos : ∀ x, 0 < k x)
    (hδeq : ∀ x, δ x = -ΔG (g t) ⟨k, hk⟩ x / k x ^ 2 + metricScalarAt (g t) x / k x)
    (Ak Bk Dk Ai Bq Bi Ad Bd : ℝ)
    (hAk : 0 ≤ Ak) (hBk : 0 ≤ Bk) (hDk : 0 ≤ Dk) (hAi : 0 ≤ Ai)
    (hBq : 0 ≤ Bq) (hBi : 0 ≤ Bi) (hAd : 0 ≤ Ad) (hBd : 0 ≤ Bd)
    (hak : ∀ x, |k x| ≤ Ak)
    (hbk : ∀ x, Real.sqrt ((g t).inner x (gradFun (g t) k x) (gradFun (g t) k x)) ≤ Bk)
    (hdk : ∀ x, |ΔG (g t) ⟨k, hk⟩ x| ≤ Dk)
    (hai : ∀ x, |(k x)⁻¹| ≤ Ai)
    (hbq : ∀ x, Real.sqrt (q.inner x (gradFun q (fun y => (k y)⁻¹) x)
      (gradFun q (fun y => (k y)⁻¹) x)) ≤ Bq)
    (hbi : ∀ x, Real.sqrt ((g t).inner x (gradFun (g t) (fun y => (k y)⁻¹) x)
      (gradFun (g t) (fun y => (k y)⁻¹) x)) ≤ Bi)
    (had : ∀ x, |δ x| ≤ Ad)
    (hbd : ∀ x, Real.sqrt (q.inner x (gradFun q δ x) (gradFun q δ x)) ≤ Bd)
    (a : TensorH1Compl q 1 0) :
    let hi := hk.inv₀ (fun x => (hpos x).ne')
    let W := vectorH1Mul q (fun x => (k x)⁻¹) hi Ai Bq hAi hBq hai hbq
    let V := vectorH1Mul q δ hδ Ad Bd hAd hBd had hbd
    let L := vectorL2Mul q (fun x => (k x)⁻¹) hi Ai hAi hai
    let Ld := vectorL2Mul q δ hδ Ad hAd had
    let i := TensorH1ComplToTensorL2 q 1 0
    let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
    let b := F (W a)
    let Q := ⟪tensor11L2Mul (g t) k hk Ak hAk hak (tensorCovGradL2Compl (g t) 1 0 b),
      tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    let m := vectorMetricFamilyMass q g hb hA t
    let f := vectorMetricFamilyFlux q g hb hA hR t
    let J₀ := vectorL2FamilyMass q g hb t
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc t
    b = vectorH1Mul (g t) (fun x => (k x)⁻¹) hi Ai Bi hAi hBi hai hbi (F a) ∧
    0 ≤ Q ∧
    2 * (m a (V a) + f a (W a)) -
      ((R₀.comp L + J₀.comp Ld) (i a) (i a)) = -2 * Q
 := by
  intro hi W V L Ld i F b Q m f J₀ R₀
  have hquot : b = vectorH1Mul (g t) (fun x => (k x)⁻¹) hi Ai Bi hAi hBi hai hbi (F a) :=
    h1_weight_transport q (g t) (hb t t.property) (hA t t.property)
      _ hi Ai Bq Bi hAi hBq hBi hai hbq hbi a
  have henergy := vectorH1_quotient_energy (g t) k hk hpos Ak Bk Dk Ai Bi
    hAk hBk hDk hAi hBi hak hbk hdk hai hbi (F a)
  dsimp only at henergy
  rw [← hquot] at henergy
  have hW (z : TensorH1Compl q 1 0) : i (W z) = L (i z) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 q _ hi Ai Bq hAi hBq hai hbq) z
  have hV (z : TensorH1Compl q 1 0) : i (V z) = Ld (i z) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 q δ hδ Ad Bd hAd hBd had hbd) z
  have hrate := native_rate_algebra q g hb hA hR hSc t W V L Ld hW hV a
  let H := vectorL2MetricEquiv q (g t) (hb t t.property)
  let j := TensorH1ComplToTensorL2 (g t) 1 0
  have he (z : TensorH1Compl q 1 0) : H (i z) = j (F z) :=
    (DFunLike.congr_fun (vectorH1MetricEquiv_toL2 q (g t)
      (hb t t.property) (hA t t.property)) z).symm
  have heW : H (L (i a)) = j b := by rw [← hW, he]
  have heV : j (F (V a)) = vectorL2Mul (g t) δ hδ Ad hAd had (j (F a)) := by
    rw [← he, hV]
    exact (l2_weight_transport q (g t) (hb t t.property) δ hδ Ad hAd had (i a)).trans
      (congrArg (vectorL2Mul (g t) δ hδ Ad hAd had) (he a))
  have hm : m a (V a) = ⟪vectorL2Mul (g t) δ hδ Ad hAd had (j (F a)), j (F a)⟫_ℝ := by
    change ⟪j (F a), j (F (V a))⟫_ℝ = _
    rw [heV, real_inner_comm]
  have hjb : vectorL2Mul (g t) (fun x => (k x)⁻¹) hi Ai hAi hai (j (F a)) = j b := by
    rw [hquot]
    exact (DFunLike.congr_fun
      (vectorH1Mul_toL2 (g t) _ hi Ai Bi hAi hBi hai hbi) (F a)).symm
  have hscalar := scalar_quotient_cancellation (g t) k δ hk hδ hpos hδeq
    (hSc t t.property) Ai Ad Dk hAi hAd hDk hai had hdk (j (F a))
  dsimp only at hscalar
  rw [hjb] at hscalar
  refine ⟨hquot, henergy.1, ?_⟩
  change _ = -2 * vectorH1Energy (g t) (F a) b + m a (V a) -
    vectorL2ScalarForm (g t) (hSc t t.property) (H (L (i a))) (H (i a)) at hrate
  rw [hm, heW, he] at hrate
  have heq := henergy.2
  change Q = vectorH1Energy (g t) (F a) b + (1 / 2 : ℝ) *
    ⟪vectorL2Mul (g t) (ΔG (g t) ⟨k, hk⟩) (Δ_g_contMDiff (g t) ⟨k, hk⟩)
      Dk hDk hdk (j b), j b⟫_ℝ at heq
  rw [hm]
  linarith only [hrate, hscalar, heq]

end DifferentialGeometry.PDE.RicciFlow
