/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Submanifold.Gauss
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong

/-! # The Gauss formula for a moving tangent vector along an immersion

We use the arbitrary smooth curve and slot-vector formulations of Qin's parallel
transport and second fundamental form. No coordinate choices enter the result.
-/

noncomputable section
open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness

namespace BryantBlueprint.SphericalEnd
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem center_triv (p : M) (v : TangentSpace I p) :
    trivToE (I := I) p p v = tangentSpaceModelContinuousLinearEquiv (I := I) p v := by
  change (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p v = _
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I)
    (mem_chart_source H p), mfderiv_extChartAt_self]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [J.Boundaryless] in
private theorem chartRep_image {φ : M → N} (hφ : ContMDiff I J ∞ φ)
    {γ : ℝ → M} {t : ℝ} (hγ : ContinuousAt γ t) (V : (r : ℝ) → TangentSpace I (γ r)) :
    chartRepAt (I := J) (φ ∘ γ) (fun r => mfderiv I J φ (γ r) (V r)) t =ᶠ[𝓝 t]
      fun r => fderiv ℝ (writtenInExtChartAt I J (γ t) φ) (chartCurve (I := I) (γ t) γ r)
        (chartRepAt (I := I) γ V t r) := by
  have hs := hγ.preimage_mem_nhds
    ((chartAt H (γ t)).open_source.mem_nhds (mem_chart_source H (γ t)))
  have ht := (hφ.continuous.continuousAt.comp hγ).preimage_mem_nhds
    ((chartAt K (φ (γ t))).open_source.mem_nhds (mem_chart_source K (φ (γ t))))
  filter_upwards [hs, ht] with u hu hφu
  let w := trivToE (I := I) (γ t) (γ u) (V u)
  have hbase : γ u ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have he := trivToE_mfderiv_trivFromE (I := J) (IN := I) (γ t) (γ u) (φ (γ t))
    hu hφu (hφ.mdifferentiableAt (by simp)) w
  rw [trivFromE_trivToE (I := I) (γ t) hbase] at he
  exact he

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [J.Boundaryless] in
private theorem chartRep_image_differentiable {φ : M → N} (hφ : ContMDiff I J ∞ φ)
    {γ : ℝ → M} {t : ℝ} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (V : (r : ℝ) → TangentSpace I (γ r))
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    DifferentiableAt ℝ
      (chartRepAt (I := J) (φ ∘ γ) (fun r => mfderiv I J φ (γ r) (V r)) t) t := by
  let u := chartCurve (I := I) (γ t) γ
  let ψ := writtenInExtChartAt I J (γ t) φ
  have hu : DifferentiableAt ℝ u t :=
    ((contMDiffAt_extChartAt' (mem_chart_source H (γ t))).comp t hγ.contMDiffAt).contDiffAt
      |>.differentiableAt (by simp)
  have hψ : ContDiffAt ℝ ∞ ψ (u t) := by
    simpa only [ψ, u, writtenInExtChartAt, chartCurve,
      ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hφ.contMDiffAt (x := γ t))).2
  exact (((hψ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).comp t hu
    |>.clm_apply hV).congr_of_eventuallyEq (chartRep_image hφ hγ.continuous.continuousAt V)

omit [I.Boundaryless] in
private theorem model_covAlong (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : (r : ℝ) → TangentSpace I (γ r)) (t : ℝ) :
    tangentSpaceModelContinuousLinearEquiv (I := I) (γ t) (covDerivAlong g γ V t) =
      deriv (chartRepAt (I := I) γ V t) t +
        chartChristoffelContraction g (γ t) (deriv (chartCurve (I := I) (γ t) γ) t)
          (chartRepAt (I := I) γ V t t) (extChartAt I (γ t) (γ t)) := by
  rw [← center_triv]
  exact covDerivAlong_chartCoord g γ V t

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem model_velocity {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (t : ℝ) :
    tangentSpaceModelContinuousLinearEquiv (I := I) (γ t) (mfderiv 𝓘(ℝ) I γ t 1) =
      deriv (chartCurve (I := I) (γ t) γ) t := by
  rw [← center_triv, ← fderiv_apply_one_eq_deriv]
  exact MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv hγ (γ t)
    (mem_chart_source H (γ t))

omit [J.Boundaryless] in
/-- Ambient covariant differentiation of a pushed-forward moving vector is the
pushforward of the source derivative plus the vector-valued Hessian of the map.
For an isometric immersion this is the Gauss formula with its normal second form. -/
theorem covDerivAlong_image_eq (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    {φ : M → N} (hφ : ContMDiff I J ∞ φ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (t : ℝ) (V : (r : ℝ) → TangentSpace I (γ r))
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    covDerivAlong gN (φ ∘ γ) (fun u => mfderiv I J φ (γ u) (V u)) t =
      mfderiv I J φ (γ t) (covDerivAlong gM γ V t) +
        secondFundamentalFormAmbientAt gM gN φ (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (V t) := by
  let z := γ t
  let u := chartCurve (I := I) z γ
  let ψ := writtenInExtChartAt I J z φ
  let w := chartRepAt (I := I) γ V t
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) z
  let Eφ := tangentSpaceModelContinuousLinearEquiv (I := J) (φ z)
  let D := fderiv ℝ ψ (u t)
  let η := φ ∘ γ
  let S := fun r => mfderiv I J φ (γ r) (V r)
  have hη := hφ.comp hγ
  have hu : DifferentiableAt ℝ u t :=
    ((contMDiffAt_extChartAt' (mem_chart_source H z)).comp t hγ.contMDiffAt).contDiffAt
      |>.differentiableAt (by simp)
  have hψ : ContDiffAt ℝ ∞ ψ (u t) := by
    simpa only [ψ, u, writtenInExtChartAt, chartCurve,
      ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hφ.contMDiffAt (x := z))).2
  have hrep := chartRep_image (γ := γ) (t := t) hφ hγ.continuous.continuousAt V
  have hpush (v : TangentSpace I z) : Eφ (mfderiv I J φ z v) = D (e v) := by
    have h := tangentLinearMapToModel_mfderiv_eq_fderiv_writtenInExtChartAt
      (I := J) (IN := I) (x := z) (hφ.contMDiffAt.mdifferentiableAt (by simp)) (e v)
    simpa only [e, Eφ, D, u, ψ, z, chartCurve, tangentLinearMapToModel_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h
  have htarget : deriv (chartCurve (I := J) (η t) η) t = D (deriv u t) := by
    rw [← model_velocity hη, mfderiv_comp t (hφ.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
    exact (hpush _).trans (congrArg D (model_velocity hγ t))
  have hd : deriv (chartRepAt (I := J) η S t) t =
      fderiv ℝ (fderiv ℝ ψ) (u t) (deriv u t) (w t) + D (deriv w t) := by
    rw [hrep.deriv_eq]
    have hb := (hψ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have h := (hb.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).clm_apply hV.hasDerivAt
    exact h.deriv
  have hw : e (V t) = w t := (center_triv z (V t)).symm
  let DF := tangentLinearMapToModel (mfderiv I J φ z)
  have he : Eφ (secondFundamentalFormAmbientAt gM gN φ z (mfderiv 𝓘(ℝ) I γ t 1) (V t)) =
      fderiv ℝ (fderiv ℝ ψ) (u t) (deriv u t) (w t) +
        chartChristoffelContraction gN (φ z) (D (deriv u t)) (D (w t))
          (extChartAt J (φ z) (φ z)) -
        D (chartChristoffelContraction gM z (deriv u t) (w t) (u t)) := by
    change Eφ (Eφ.symm _) = _
    rw [Eφ.apply_symm_apply]
    have hmodel := tangentLinearMapToModel_mfderiv_eq_fderiv_writtenInExtChartAt
      (I := J) (IN := I) (hφ.contMDiffAt (x := z) |>.mdifferentiableAt (by simp))
    change fderiv ℝ (fderiv ℝ ψ) (u t) (e (mfderiv 𝓘(ℝ) I γ t 1)) (e (V t)) +
      chartChristoffelContraction gN (φ z) (DF (e (mfderiv 𝓘(ℝ) I γ t 1))) (DF (e (V t)))
        (extChartAt J (φ z) (φ z)) - DF (chartChristoffelContraction gM z
          (e (mfderiv 𝓘(ℝ) I γ t 1)) (e (V t)) (u t)) = _
    rw [hw, show e (mfderiv 𝓘(ℝ) I γ t 1) = deriv u t from model_velocity hγ t]
    have hdf (v : E) : DF v = D v := hmodel v
    rw [hdf, hdf, hdf]
  apply Eφ.injective
  rw [map_add, hpush, he]
  change tangentSpaceModelContinuousLinearEquiv (I := J) (η t) (covDerivAlong gN η S t) = _
  rw [model_covAlong, hd, htarget, show chartRepAt (I := J) η S t t = D (w t) from hrep.eq_of_nhds]
  change _ = D (tangentSpaceModelContinuousLinearEquiv (I := I) (γ t)
    (covDerivAlong gM γ V t)) + _
  rw [model_covAlong, map_add]
  dsimp only [η, Function.comp_apply, z, w, u, chartCurve]
  abel

/-- Differentiate a covariant tensor restricted by a smooth map. Relative to
the two Levi-Civita connections, each slot contributes the actual second
fundamental form of the map. For a level immersion its value is the normal
multiple computed in `NormalEndChart.levelSecondFundamental_eq`. -/
theorem covStep_restriction [T2Space M] [T2Space N]
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    {φ : M → N} (hφ : ContMDiff I J ∞ φ) {r : ℕ}
    (A : Tensor0SField (I := J) (M := N) (n := ∞) r)
    (B : Tensor0SField (I := I) (M := M) (n := ∞) r)
    (hAB : ∀ (p : M) (v : Fin r → TangentSpace I p),
      B p v = A (φ p) (fun i => mfderiv I J φ p (v i)))
    (p : M) (X : TangentSpace I p) (v : Fin r → TangentSpace I p) :
    let D := mfderiv I J φ p
    covStep gM r B p (Fin.cons X v) = covStep gN r A (φ p) (Fin.cons (D X) (fun i => D (v i))) +
      ∑ i, A (φ p) (update (fun j => D (v j)) i
        (secondFundamentalFormAmbientAt gM gN φ p X (v i))) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let Q (b : TangentBundle I M) := ∀ w : Fin r → TangentSpace I b.1,
    let D := mfderiv I J φ b.1
    covStep gM r B b.1 (Fin.cons b.2 w) =
      covStep gN r A (φ b.1) (Fin.cons (D b.2) (fun i => D (w i))) +
      ∑ i, A (φ b.1) (update (fun j => D (w j)) i
        (secondFundamentalFormAmbientAt gM gN φ b.1 b.2 (w i)))
  suffices h : Q ⟨p,X⟩ from h v
  obtain ⟨γ,hγ,_,hv⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := I) BoundarylessManifold.isInteriorPoint X (Filter.univ_mem : univ ∈ 𝓝 p)
  rw [← hv]
  intro w
  let a := γ 0
  let U := mfderiv 𝓘(ℝ) I γ 0 1
  let W (i : Fin r) (t : ℝ) := trivFromE (I := I) a (γ t) (trivToE (I := I) a a (w i))
  have hW (i : Fin r) : DifferentiableAt ℝ (chartRepAt (I := I) γ (W i) 0) 0 := by
    apply (differentiableAt_const (c := trivToE (I := I) a a (w i))).congr_of_eventuallyEq
    have hn := hγ.continuous.continuousAt (x := 0) |>.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) a))
    filter_upwards [hn] with t ht
    exact trivToE_trivFromE (I := I) a ht _
  have hW₀ (i : Fin r) : W i 0 = w i :=
    trivFromE_trivToE (I := I) a (mem_baseSet_trivializationAt E (TangentSpace I) a) _
  let η := φ ∘ γ
  let D := mfderiv I J φ a
  let Z (i : Fin r) (t : ℝ) := mfderiv I J φ (γ t) (W i t)
  have hS := tensor_eval_deriv gM B γ W 0 (hγ.mdifferentiableAt (by simp)) hW
  have hT := tensor_eval_deriv gN A η Z 0 ((hφ.comp hγ).mdifferentiableAt (by simp))
    (fun i => chartRep_image_differentiable hφ hγ (W i) (hW i))
  have heval : (fun t => B (γ t) (fun i => W i t)) =
      fun t => A (η t) (fun i => Z i t) := funext (fun t => hAB (γ t) _)
  rw [heval] at hS
  have h := hS.unique hT
  have hu : mfderiv 𝓘(ℝ) J η 0 1 = D U := by
    unfold η
    rw [mfderiv_comp _ (hφ.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))]
    rfl
  have hZ (i : Fin r) : Z i 0 = D (w i) := congrArg D (hW₀ i)
  change covStep gM r B a (Fin.cons U (fun i => W i 0)) +
    (∑ i, B a (update (fun j => W j 0) i (covDerivAlong gM γ (W i) 0))) =
    covStep gN r A (η 0) (Fin.cons (mfderiv 𝓘(ℝ) J η 0 1) (fun i => Z i 0)) +
    (∑ i, A (η 0) (update (fun j => Z j 0) i (covDerivAlong gN η (Z i) 0))) at h
  have hcov (i : Fin r) : covDerivAlong gN η (Z i) 0 =
      D (covDerivAlong gM γ (W i) 0) + secondFundamentalFormAmbientAt gM gN φ a U (w i) :=
    (covDerivAlong_image_eq gM gN hφ hγ 0 (W i) (hW i)).trans (by rw [hW₀])
  have hmap (i : Fin r) (u : TangentSpace I a) :
      (fun j => D (update w i u j)) = update (fun j => D (w j)) i (D u) := by
    funext j
    by_cases he : j = i <;> simp [he,Function.update]
  have hplus (i : Fin r) (v₁ v₂ : TangentSpace J (η 0)) :
      A (η 0) (update (fun j => D (w j)) i (v₁+v₂)) =
        A (η 0) (update (fun j => D (w j)) i v₁) + A (η 0) (update (fun j => D (w j)) i v₂) :=
    (tensor0SSpaceFiberContinuousLinearEquiv (I := J) r (η 0) (A (η 0))).map_update_add _ _ _ _
  simp only [hW₀, hZ, hu, hcov, hplus, Finset.sum_add_distrib] at h
  have hsum : (∑ i, B a (update w i (covDerivAlong gM γ (W i) 0))) =
      ∑ i, A (η 0) (update (fun j => D (w j)) i (D (covDerivAlong gM γ (W i) 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hAB]
    exact congrArg (A (η 0)) (hmap i _)
  rw [hsum] at h
  change covStep gM r B a (Fin.cons U w) = covStep gN r A (η 0)
    (Fin.cons (D U) (fun i => D (w i))) +
    ∑ i, A (η 0) (update (fun j => D (w j)) i
      (secondFundamentalFormAmbientAt gM gN φ a U (w i)))
  linarith only [h]

end BryantBlueprint.SphericalEnd
