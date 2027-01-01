/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicCutoffCoframe
import RicciFlow.Geometry.Exponential.IntrinsicCutoffSupport
import RicciFlow.Geometry.Exponential.IntrinsicCoframeLabels
import RicciFlow.Geometry.Metric.OrthonormalFrame.OrbitLabelSmooth
import RicciFlow.Geometry.Metric.OrthonormalFrame.WeightedAtlas
import RicciFlow.Analysis.Matrix.FrobeniusOperator

/-! # Actual weighted coframe atlas from retained exponential cutoff charts

The chart witnesses retain the literal inverse images and normalized weights.
One global label family on each actual fiber supplies coherent corrected
samples. Support equivalences match literal inverse images on overlaps.
The model is explicitly Euclidean, as required by the existing polar API.
-/

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff Matrix.Norms.L2Operator
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
variable {n : ℕ}
variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [metricM : PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace I x)]

/-- Actual cutoff charts and the proved separated radial orbit comparison
construct a weighted coframe atlas with exact subgroup overlap. The output
retains its literal weights, actual branch coframes and locally constant
correction labels for subsequent quantitative derivative estimates. -/
theorem exists_intrinsicWeightedCoframeData_of_charts
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R r c : ℝ} (hrR : r ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)))
    (e : ∀ x : (EuclideanSpace ℝ (Fin n)), (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] TangentSpace 𝓘(ℝ,
      (EuclideanSpace ℝ (Fin n))) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, (EuclideanSpace ℝ (Fin n))).prod
      𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ
        (Fin n)))))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hmetric : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R, ∀ v w : (EuclideanSpace ℝ
      (Fin n)),
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (C : ∀ q : M, IntrinsicCutoffChart g hEnorm p r c q)
    (J : Subgroup ((EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))) {δ ε : ℝ} (hε :
      0 ≤ ε)
    (hsep : ∀ a b : J, a ≠ b → δ ≤ ‖(a : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin
      n))) - (b : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖)
    (hsmall : 3 * ε ≤ δ) (hcluster : Real.sqrt n * ε < 1)
    (horbit : ∀ (y z : Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R), ‖(y : (EuclideanSpace ℝ
      (Fin n)))‖ < r → ‖(z : (EuclideanSpace ℝ (Fin n)))‖ < r →
      ∀ himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z,
        ∃ a : J, ‖(intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z himage
          ).toContinuousLinearMap - (a : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin
            n)))‖ < ε) :
    ∃ L : ∀ q, (C q).branches → M → J,
      ∃ A : FiberBundle.WeightedCoframeData I (Fin n) (TangentSpace I)
          (fun q => (C q).branches),
        (∀ q i, IsLocallyConstant (fun x : (C q).domain => L q i x)) ∧
        (∀ q, A.domain q = (C q).domain) ∧
        (∀ q i x, A.weight q i x = (C q).weight i x) ∧
        (∀ q i x, A.sample q i x =
          ((C q).coframe hloc G e ho hmetric hrR i x).trans (L q i x : (EuclideanSpace ℝ (Fin n))
            ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ q x, A.radius q x = Real.sqrt n * ε) ∧ A.HasSubgroupOverlap J := by
  classical
  let : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
  let B (x : M) := {y : Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) R //
    ‖(y : (EuclideanSpace ℝ (Fin n)))‖ < r ∧ intrinsicFramedExp g hEnorm p y = x}
  let Q (x : M) (y : B x) :=
    intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric y.val x y.property.2
  obtain ⟨lab, hnear, _, _, hchange, hbound⟩ :=
    exists_intrinsicProjectedCoframe_labels g hEnorm p hloc G e ho hmetric J hsep hsmall horbit
  let ref (q : M) : (C q).branches := Classical.choice (C q).nonempty_branches
  let bf (q : M) (i : (C q).branches) (x : M) (hx : x ∈ (C q).domain) : B x :=
    ⟨⟨((C q).inverseChart i).symm x,
      Metric.ball_subset_ball hrR (((C q).inverseChart i).symm x).property⟩,
      by simpa only [Metric.mem_ball, dist_zero_right] using
        (((C q).inverseChart i).symm x).property, (C q).point_image i hx⟩
  let P (q : M) (i : (C q).branches) := (C q).coframe hloc G e ho hmetric hrR i
  have hP (q : M) (i : (C q).branches) (x : M) (hx : x ∈ (C q).domain) :
      P q i x = Q x (bf q i x hx) :=
    (C q).coframe_eq_projected hloc G e ho hmetric hrR i hx
  let L (q : M) (i : (C q).branches) (x : M) : J :=
    if hx : x ∈ (C q).domain then lab x (bf q i x hx) (bf q (ref q) x hx) else 1
  have hL (q : M) (i : (C q).branches) (x : M) (hx : x ∈ (C q).domain) :
      ‖((P q i x).symm.trans (P q (ref q) x) : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ
        (Fin n))) - (L q i x : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖ < ε
        := by
    simp only [L, dite_eq_left hx, hP q i x hx, hP q (ref q) x hx]
    exact hnear x (bf q i x hx) (bf q (ref q) x hx)
  have hPs (q : M) (i : (C q).branches) (w : (EuclideanSpace ℝ (Fin n))) :
      ContMDiffOn I (I.prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) ∞
        (fun x => (⟨x, (P q i x).symm w⟩ : TangentBundle I M)) (C q).domain :=
    (C q).contMDiffOn_coframe_symm hloc G e ho hmetric hrR he i w
  have htwo : 2 * ε ≤ δ := by linarith
  have hLC (q : M) (i : (C q).branches) :
      IsLocallyConstant (fun x : (C q).domain => L q i x) :=
    LinearIsometryEquiv.isLocallyConstant_coframe_label
      (P q i) (P q (ref q)) (hPs q i) (hPs q (ref q)) J hsep htwo (L q i) (hL q i)
  let S (q : M) (i : (C q).branches) (x : M) := (P q i x).trans (L q i x : (EuclideanSpace ℝ (Fin
    n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
  have hS (q : M) (i : (C q).branches) (w : (EuclideanSpace ℝ (Fin n))) :
      ContMDiffOn I (I.prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))) ∞
        (fun x => (⟨x, (S q i x).symm w⟩ : TangentBundle I M)) (C q).domain :=
    LinearIsometryEquiv.contMDiffOn_coframe_corrected
      (P q i) (P q (ref q)) (hPs q i) (hPs q (ref q)) J hsep htwo (L q i) (hL q i) w
  have hclusterOp (q : M) (i : (C q).branches) (x : M) (hx : x ∈ (C q).domain) :
      ‖((P q (ref q) x).symm.trans (S q i x) : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ
        (Fin n))) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ < ε := by
    simp only [S, L, dite_eq_left hx, hP q i x hx, hP q (ref q) x hx]
    exact hbound x (bf q i x hx) (bf q (ref q) x hx)
  let A : FiberBundle.WeightedCoframeData I (Fin n) (TangentSpace I)
      (fun q => (C q).branches) :=
    { domain := fun q => (C q).domain
      isOpen_domain := fun q => (C q).isOpen_domain
      exists_mem := fun x => ⟨x, (C x).basepoint_mem⟩
      reference := fun q => P q (ref q)
      weight := fun q => (C q).weight
      sample := S
      smooth_weight := fun q => (C q).smooth_weight
      smooth_sample := hS
      weight_nonneg := fun q => (C q).weight_nonneg
      weight_sum := fun q => (C q).weight_sum
      radius := fun _ _ => Real.sqrt n * ε
      radius_lt_one := fun _ _ _ => hcluster
      anchor := fun q => P q (ref q)
      cluster := by
        intro q x hx i
        rw [LinearIsometryEquiv.symm_trans_self]
        have hid : LinearIsometryEquiv.orthogonalMatrix (LinearIsometryEquiv.refl ℝ
          (EuclideanSpace ℝ (Fin n))) = 1 := by
          simp [LinearIsometryEquiv.orthogonalMatrix]
          rfl
        rw [hid, LinearIsometryEquiv.orthogonalMatrix_eq_euclideanCLMEquiv_symm]
        simpa only [Fintype.card_fin] using Matrix.frobeniusNorm_matrix_sub_one_le
          (((P q (ref q) x).symm.trans (S q i x)) : (EuclideanSpace ℝ (Fin n)) →L[ℝ]
            (EuclideanSpace ℝ (Fin n))) (hclusterOp q i x hx).le }
  refine ⟨L, A, hLC, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, ?_⟩
  intro q q' x hx hx'
  change x ∈ (C q).domain at hx
  change x ∈ (C q').domain at hx'
  let b0 := bf q (ref q) x hx
  let b1 := bf q' (ref q') x hx'
  let a : J := lab x b0 b1
  let eqv := ((C q).supportEquiv hx).trans ((C q').supportEquiv hx').symm
  refine ⟨a, eqv, ?_, ?_⟩
  · intro i
    have hh : (C q').supportEquiv hx' (eqv i) = (C q).supportEquiv hx i := by
      exact Equiv.apply_symm_apply _ _
    have hp := congrArg Subtype.val hh
    change ((C q').inverseChart (eqv i).val).symm x = ((C q).inverseChart i.val).symm x at hp
    change (C q').weight (eqv i).val x = (C q).weight i.val x
    exact congrArg (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =>
      Real.radialSmoothCutoff c (z : EuclideanSpace ℝ (Fin n)) /
        fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff c) x) hp
  · intro i
    have hh : (C q').supportEquiv hx' (eqv i) = (C q).supportEquiv hx i := by
      exact Equiv.apply_symm_apply _ _
    have hp := congrArg Subtype.val hh
    change ((C q').inverseChart (eqv i).val).symm x = ((C q).inverseChart i.val).symm x at hp
    have hb : bf q' (eqv i).val x hx' = bf q i.val x hx := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =>
        (z : EuclideanSpace ℝ (Fin n))) hp
    change S q' (eqv i).val x = (S q i.val x).trans (a : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin n)))
    simp only [S, L, dite_eq_left hx, dite_eq_left hx',
      hP q' (eqv i).val x hx', hP q i.val x hx, hb]
    exact hchange x (bf q i.val x hx) b0 b1

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
