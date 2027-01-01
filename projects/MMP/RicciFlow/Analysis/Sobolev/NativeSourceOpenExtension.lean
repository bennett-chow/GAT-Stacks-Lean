/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeWeightedSourceMap
import RicciFlow.Analysis.Integration.L2.VectorOpenL2Support

/-! # Native weighted source maps commute with open zero extension -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.L2.VectorPhysicalNorm

private def sourcePacket (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g) : Prop :=
      (∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        Integrable (fun x => k x * g.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M g) ∧
        ⟪W k, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
          ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g) ∧
      ‖W‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor g 1 0,
          N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
            (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
              (reconstructVectorField g S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (W k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
          N (W k - W l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I M g, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (W k - W l) x ≤ k x - l x)

private def extensionPacket (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g) : Prop :=
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          J (compactTangentTensorEquiv (g.restrictOpen U) X) =
            (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) ∧
      ∀ (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
        (NU : TensorL2 1 0 (g.restrictOpen U) →
          Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
        LipschitzWith 1 N →
        (∀ a : SmoothCcTensor g 1 0,
          N a =ᵐ[riemannianVolumeMeasure I M g]
            (fun x => Real.sqrt (g.inner x (reconstructVectorField g a x)
              (reconstructVectorField g a x)))) →
        LipschitzWith 1 NU →
        (∀ a : SmoothCcTensor (g.restrictOpen U) 1 0,
          NU a =ᵐ[riemannianVolumeMeasure I U (g.restrictOpen U)]
            (fun x => Real.sqrt ((g.restrictOpen U).inner x
              (reconstructVectorField (g.restrictOpen U) a x)
              (reconstructVectorField (g.restrictOpen U) a x)))) →
        ∀ u : TensorL2 1 0 (g.restrictOpen U),
          N (J u) = scalarOpenL2Isometry g U (NU u)

private lemma ae_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (P : M → Prop)
    (h : ∀ᵐ x ∂riemannianVolumeMeasure I M g, P x) :
    ∀ᵐ (x : U) ∂riemannianVolumeMeasure I U (g.restrictOpen U), P (x : M) := by
  have hr := ae_restrict_of_ae (s := (U : Set M)) h
  rw [← map_riemannianVolumeMeasure_restrictOpen g U] at hr
  exact U.isOpenEmbedding'.measurableEmbedding.ae_map_iff.mp hr

private lemma scalar_pullback (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (k : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) :
    ∀ᵐ (x : U) ∂riemannianVolumeMeasure I U (g.restrictOpen U),
      scalarOpenL2Isometry g U k (x : M) = k x := by
  filter_upwards [ae_open g U _ (scalarOpenL2Isometry_coe g U k)] with x hx
  exact hx.trans (Subtype.val_injective.extend_apply (k : U → ℝ) 0 x)

private def restrictedMap (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g) :
    Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) →L[ℝ]
      TensorL2 1 0 (g.restrictOpen U) :=
  J.toContinuousLinearMap.adjoint.comp (W.comp (scalarOpenL2Isometry g U).toContinuousLinearMap)

private lemma restricted_commutes (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (Z : ∀ x : M, TangentSpace I x)
    (W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g)
    (hW : sourcePacket g Z W)
    (J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hJ : extensionPacket g U J)
    (k : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) :
    J (restrictedMap g U J W k) = W (scalarOpenL2Isometry g U k) := by
  obtain ⟨N, hN, _⟩ := exists_unique_physical_vector_norm g
  have hs : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ U → N (W (scalarOpenL2Isometry g U k)) x = 0 := by
    filter_upwards [(hW.2.2 N hN.1 hN.2.1).1 (scalarOpenL2Isometry g U k),
      (hN.2.2.1 (W (scalarOpenL2Isometry g U k))).2,
      scalarOpenL2Isometry_zero_off g U k] with x hx hn hz
    intro hxu
    exact le_antisymm (by simpa only [hz hxu, abs_zero] using hx) hn
  obtain ⟨v, hv⟩ := (vector_open_L2_range_iff_physical_support g U J hJ.1
    N hN.1 hN.2.1 _).2 hs
  change J (J.toContinuousLinearMap.adjoint (W (scalarOpenL2Isometry g U k))) = _
  rw [← hv]
  have he := congrArg (fun A : TensorL2 1 0 (g.restrictOpen U) →L[ℝ]
    TensorL2 1 0 (g.restrictOpen U) => A v) J.adjoint_comp_self
  exact congrArg J he

private lemma restricted_core (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (Z : ∀ x : M, TangentSpace I x)
    (W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g)
    (hW : sourcePacket g Z W)
    (J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hJ : extensionPacket g U J)
    (k : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    Integrable (fun x => k x * (g.restrictOpen U).inner x (Z (x : M)) (X.val x))
      (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
    ⟪restrictedMap g U J W k,
      (compactTangentTensorEquiv (g.restrictOpen U) X : TensorL2 1 0 (g.restrictOpen U))⟫_ℝ =
      ∫ x, k x * (g.restrictOpen U).inner x (Z (x : M)) (X.val x)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  obtain ⟨Y, hY, hJY⟩ := hJ.1 X
  let F (x : M) := scalarOpenL2Isometry g U k x * g.inner x (Z x) (Y.val x)
  have hF : Integrable F (riemannianVolumeMeasure I M g) :=
    (hW.1 (scalarOpenL2Isometry g U k) Y).1
  have he : (fun x : U => F (x : M)) =ᵐ[
      riemannianVolumeMeasure I U (g.restrictOpen U)]
      (fun x => k x * (g.restrictOpen U).inner x (Z (x : M)) (X.val x)) := by
    filter_upwards [scalar_pullback g U k] with x hx
    dsimp only [F]
    rw [hx, hY (x : M), extendOpenTangentField_apply, mfderiv_subtype_val_apply]
    rfl
  have hFr : Integrable F ((riemannianVolumeMeasure I M g).restrict U) := hF.restrict
  rw [← map_riemannianVolumeMeasure_restrictOpen g U] at hFr
  have hi := U.isOpenEmbedding'.measurableEmbedding.integrable_map_iff.mp hFr
  refine ⟨hi.congr he, ?_⟩
  change ⟪J.toContinuousLinearMap.adjoint (W (scalarOpenL2Isometry g U k)), _⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪W (scalarOpenL2Isometry g U k),
    J (compactTangentTensorEquiv (g.restrictOpen U) X)⟫_ℝ = _
  rw [hJY, (hW.1 _ Y).2]
  change (∫ x, F x ∂riemannianVolumeMeasure I M g) = _
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U → F x = 0 := by
    filter_upwards [scalarOpenL2Isometry_zero_off g U k] with x hx hn
    simp only [F, hx hn, zero_mul]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g U]
  rw [integral_map continuous_subtype_val.measurable.aemeasurable hFr.aestronglyMeasurable]
  exact integral_congr_ae he

private lemma restricted_norm (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (Z : ∀ x : M, TangentSpace I x)
    (W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g)
    (hW : sourcePacket g Z W)
    (J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hJ : extensionPacket g U J) : ‖restrictedMap g U J W‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro k
  rw [one_mul, ← J.norm_map, restricted_commutes g U Z W hW J hJ]
  calc
    _ ≤ ‖W‖ * ‖scalarOpenL2Isometry g U k‖ := W.le_opNorm _
    _ ≤ 1 * ‖scalarOpenL2Isometry g U k‖ :=
      mul_le_mul_of_nonneg_right hW.2.1 (norm_nonneg _)
    _ = ‖k‖ := by rw [one_mul, (scalarOpenL2Isometry g U).norm_map]

private lemma restricted_domination (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (Z : ∀ x : M, TangentSpace I x)
    (W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g)
    (hW : sourcePacket g Z W)
    (J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hJ : extensionPacket g U J)
    (NU : TensorL2 1 0 (g.restrictOpen U) →
      Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
    (hNU : LipschitzWith 1 NU)
    (hc : ∀ S : SmoothCcTensor (g.restrictOpen U) 1 0,
      NU S =ᵐ[riemannianVolumeMeasure I U (g.restrictOpen U)]
        (fun x => Real.sqrt ((g.restrictOpen U).inner x
          (reconstructVectorField (g.restrictOpen U) S x)
          (reconstructVectorField (g.restrictOpen U) S x))))
    (k : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) :
    ∀ᵐ x ∂riemannianVolumeMeasure I U (g.restrictOpen U),
      NU (restrictedMap g U J W k) x ≤ |k x| := by
  obtain ⟨N, hN, _⟩ := exists_unique_physical_vector_norm g
  have hd := (hW.2.2 N hN.1 hN.2.1).1 (scalarOpenL2Isometry g U k)
  rw [← restricted_commutes g U Z W hW J hJ k,
    hJ.2 N NU hN.1 hN.2.1 hNU hc] at hd
  filter_upwards [ae_open g U _ hd, scalar_pullback g U (NU (restrictedMap g U J W k)),
    scalar_pullback g U k] with x hx hn hk
  simpa only [hn, hk] using hx

private lemma restricted_packet (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (Z : ∀ x : M, TangentSpace I x)
    (W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g)
    (hW : sourcePacket g Z W)
    (J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hJ : extensionPacket g U J) :
    sourcePacket (g.restrictOpen U) (fun x => Z (x : M)) (restrictedMap g U J W) := by
  refine ⟨restricted_core g U Z W hW J hJ, restricted_norm g U Z W hW J hJ, ?_⟩
  intro N hN hc
  have hd := restricted_domination g U Z W hW J hJ N hN hc
  have hdiff (k l : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) :
      ∀ᵐ x ∂riemannianVolumeMeasure I U (g.restrictOpen U),
        N (restrictedMap g U J W k - restrictedMap g U J W l) x ≤ |k x - l x| := by
    have hh := hd (k - l)
    rw [map_sub] at hh
    filter_upwards [hh, Lp.coeFn_sub k l] with x hx he
    exact hx.trans_eq (congrArg abs he)
  refine ⟨hd, hdiff, ?_⟩
  intro k l hkl
  filter_upwards [hdiff k l, hkl] with x hx he
  simpa only [abs_of_nonneg (sub_nonneg.mpr he)] using hx

omit [I.Boundaryless] in
private lemma source_unique (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (W W' : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g)
    (hW : sourcePacket g Z W) (hW' : sourcePacket g Z W') : W = W' := by
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_right ℝ
  intro v
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro V
  exact (hW.1 k V).2.trans (hW'.1 k V).2.symm

private lemma extension_eq (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (J L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hJ : extensionPacket g U J)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) : L = J := by
  apply LinearIsometry.ext
  have he : (L : TensorL2 1 0 (g.restrictOpen U) → TensorL2 1 0 g) = J := by
    apply (denseRange_compactTangentTensorL2 (g.restrictOpen U)).equalizer
      L.continuous J.continuous
    funext X
    obtain ⟨Y, hY, hLY⟩ := hL X
    obtain ⟨Z, hZ, hJZ⟩ := hJ.1 X
    have hyz : Y = Z := by
      apply Subtype.ext
      apply ContMDiffSection.ext
      intro x
      exact (hY x).trans (hZ x).symm
    exact hLY.trans ((congrArg (fun Y =>
      (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) hyz).trans hJZ.symm)
  exact fun v => congrFun he v

theorem exists_unique_native_source_open_extension
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (Z : ∀ x : M, TangentSpace I x)
    (_hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (_hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let gU := g.restrictOpen U
    let ZU : ∀ x : U, TangentSpace I x := fun x => Z (x : M)
    ∃! W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        Integrable (fun x => k x * g.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M g) ∧
        ⟪W k, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
          ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g) ∧
      ‖W‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor g 1 0,
          N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
            (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
              (reconstructVectorField g S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (W k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
          N (W k - W l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I M g, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (W k - W l) x ≤ k x - l x)) ∧
    (∃! WU : Lp ℝ 2 (riemannianVolumeMeasure I U gU) →L[ℝ] TensorL2 1 0 gU,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I U gU))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := U)),
        Integrable (fun x => k x * gU.inner x (ZU x) (V.val x))
          (riemannianVolumeMeasure I U gU) ∧
        ⟪WU k, (compactTangentTensorEquiv gU V : TensorL2 1 0 gU)⟫_ℝ =
          ∫ x, k x * gU.inner x (ZU x) (V.val x) ∂riemannianVolumeMeasure I U gU) ∧
      ‖WU‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 gU → Lp ℝ 2 (riemannianVolumeMeasure I U gU),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor gU 1 0,
          N (S : TensorL2 1 0 gU) =ᵐ[riemannianVolumeMeasure I U gU]
            (fun x => Real.sqrt (gU.inner x (reconstructVectorField gU S x)
              (reconstructVectorField gU S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I U gU, N (WU k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I U gU,
          N (WU k - WU l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I U gU, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I U gU, N (WU k - WU l) x ≤ k x - l x)) ∧
    ∀ (L : TensorL2 1 0 gU →ₗᵢ[ℝ] TensorL2 1 0 g),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv gU X) =
            (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
      ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I U gU),
        L (WU k) = W (scalarOpenL2Isometry g U k)) := by
  intro _σ
  dsimp only
  obtain ⟨W, hW, huniq⟩ := exists_unique_native_weighted_source_map g Z _hZ _hunit
  refine ⟨W, ⟨hW, ?_⟩, fun W' hW' => huniq W' hW'.1⟩
  obtain ⟨J, hJ, _⟩ := exists_unique_native_vector_open_extension g U
  have hp := restricted_packet g U Z W hW J hJ
  refine ⟨restrictedMap g U J W, ⟨hp, ?_⟩, ?_⟩
  · intro L hL k
    rw [extension_eq g U J L hJ hL]
    exact restricted_commutes g U Z W hW J hJ k
  · intro WU hWU
    exact source_unique (g.restrictOpen U) (fun x => Z (x : M)) WU
      (restrictedMap g U J W) hWU.1 hp

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
