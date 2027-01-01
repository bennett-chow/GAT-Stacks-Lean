/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMassChildren
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Analysis.Calculus.Compactness.SpatialJetConvergence
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.UniformConvergence

/-! # Row cutoffs with a uniform Laplacian bound

Proof of `RowCutoffLaplacianStatement` (Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
proof of `Thm_limit_from_almost_cone`, the Claim), as `rowCutoffLaplacian`.

Reusable pieces:
* `RowCutoff.laplacian_localPull_cross`: naturality of the Laplacian under a local
  diffeomorphism between different models;
* `RowCutoff.laplacian_eq_lapJet`: the Laplacian of `f` at `ψ w`, for a local
  parametrization `ψ` with `f ∘ ψ = u`, is the jet expression
  `g^{ij} (∂_i ∂_j u - Γ_{ij}^k ∂_k u)` of the pulled back Gram field;
* `RowCutoff.exists_eventually_abs_lapJet_le`: a uniform bound for that expression under
  smooth convergence of Gram fields depending on a time parameter;
* `RowCutoff.exists_smooth_pushforward`: push-forward of a compactly supported function
  along an injective immersion of equal dimension;
* `SplitStaticLimit.injOn_chart`, `SplitStaticLimit.eventually_chart_comp_symm`: on late
  rows, `chart i ∘ c.symm` is a smooth injective immersion on compact subsets of a chart
  target of the limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure.RowCutoff

open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

section LocalPull

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] [J.Boundaryless]

/-- The Laplacian is natural under a local diffeomorphism between possibly different
models. -/
theorem laplacian_localPull_cross (g : SmoothRiemannianMetric J N) (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I J ∞ Phi) (f : C^∞⟮J, N; ℝ⟯) (x : M) :
    laplacian (LeviCivita (localPullMetric g Phi hPhi)) (localPullMetric g Phi hPhi)
        (f ∘ Phi) x = laplacian (LeviCivita g) g f (Phi x) := by
  classical
  obtain ⟨B, hB⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g (Phi x)
  let A : TangentSpace I x ≃L[ℝ] TangentSpace J (Phi x) :=
    hPhi.mfderivToContinuousLinearEquiv (by simp) x
  let b := B.map A.symm.toLinearEquiv
  have hA (v : TangentSpace I x) : A v = mfderiv I J Phi x v :=
    congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace J (Phi x) => L v)
      (hPhi.mfderivToContinuousLinearEquiv_coe (x := x) (by simp))
  have hb_push (j) : mfderiv I J Phi x (b j) = B j := by
    rw [← hA]
    change A (A.symm (B j)) = B j
    exact A.apply_symm_apply _
  have hb : ∀ j k, (localPullMetric g Phi hPhi).inner x (b j) (b k) =
      if j = k then (1 : ℝ) else 0 := by
    intro j k
    rw [localPullMetric_inner, hb_push, hb_push]
    exact hB j k
  rw [laplacian_eq_sum_hessFun (localPullMetric g Phi hPhi) (f ∘ Phi)
    (f.contMDiff.comp hPhi.contMDiff) x b hb,
    laplacian_eq_sum_hessFun g f f.contMDiff (Phi x) B hB]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hessFun_localPull g Phi hPhi f x (b j) (b j)]
  simp only [hb_push]

end LocalPull

section Jet

open RicciFlow.Bamler.Structure.ChartScalar

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Laplacian of a function `u` as a function of a metric jet `J` at `w`:
`g^{ij} (∂_i ∂_j u - Γ_{ij}^k ∂_k u)`. Only the value and first derivative of `J` enter. -/
def lapJet (u : V → ℝ) (J : MatJet V (Module.finrank ℝ V)) (w : V) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ V), ∑ j : Fin (Module.finrank ℝ V),
    (Matrix.of J.1)⁻¹ i j * (partialDeriv i (partialDeriv j u) w -
      ∑ k : Fin (Module.finrank ℝ V),
        jetChristoffel (chartModelBasis V) J i j k * partialDeriv k u w)

variable {V}

theorem partialDeriv_congr_of_eventuallyEq {F u : V → ℝ} {w : V} (h : F =ᶠ[𝓝 w] u)
    (i : Fin (Module.finrank ℝ V)) : partialDeriv i F w = partialDeriv i u w := by
  unfold partialDeriv
  rw [h.fderiv_eq]

theorem partialDeriv_eventuallyEq {F u : V → ℝ} {w : V} (h : F =ᶠ[𝓝 w] u)
    (i : Fin (Module.finrank ℝ V)) : partialDeriv i F =ᶠ[𝓝 w] partialDeriv i u := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact partialDeriv_congr_of_eventuallyEq hy i

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The Laplacian in a local parametrization.** If `ψ : V → M` is smooth with injective
differential on an open set `U`, `dim V = dim M`, and `f ∘ ψ = u` on `U`, then the Laplacian
of `f` at `ψ w` is the jet expression `lapJet` of the pulled back coefficients and of `u`. -/
theorem laplacian_eq_lapJet [NeZero (Module.finrank ℝ V)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ψ : V → M}
    {U : Set V} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {u : V → ℝ} (hu : ContDiff ℝ ∞ u)
    (hfu : ∀ y ∈ U, f (ψ y) = u y) {w : V} (hw : w ∈ U) :
    laplacian (LeviCivita g) g f (ψ w) =
      lapJet V u (jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) w) w := by
  let W : TopologicalSpace.Opens V := ⟨U, hU⟩
  let Ψ : W → M := fun x => ψ x
  have : SigmaCompactSpace W :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen 𝓘(ℝ, V) hU)
  have hΨ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ :=
    hψ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (v : V) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ x v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x v := by
    have hψx : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (x : V) :=
      ((hψ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : W → V) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hψx hval
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ ∘ Subtype.val) x v = _
    rw [h]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Subtype.val x v) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, V)) W x v]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x v w hvw => hinj x x.2 ((hdΨ x v).symm.trans (hvw.trans (hdΨ x w)))) hdim
  let h := localPullMetric g Ψ hloc
  let p : W := ⟨w, hw⟩
  have hpe : extChartAt 𝓘(ℝ, V) p p = w := rfl
  have h1 : laplacian (LeviCivita h) h (f ∘ Ψ) p = laplacian (LeviCivita g) g f (ψ w) :=
    laplacian_localPull_cross g Ψ hloc ⟨f, hf⟩ p
  have hfΨ : f ∘ Ψ = u ∘ Subtype.val := funext fun x => hfu x x.2
  have hu' : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (u ∘ (Subtype.val : W → V)) :=
    hu.contMDiff.comp contMDiff_subtype_val
  have h2 := laplacian_eq_chart_hessian_trace h p hu' (mem_chart_source V p)
  rw [hfΨ] at h1
  rw [← h1, h2]
  have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ, V)) p
  rw [hpe] at ht
  have hgram (z : W) (l m : Fin (Module.finrank ℝ V)) :
      chartGramMatrix h p z l m =
        pullbackMetricCoefficients g ψ (z : V) (chartModelBasis V l) (chartModelBasis V m) := by
    rw [chartGramMatrix_apply, chartBasisVecFiber_opens_model' W p z l,
      chartBasisVecFiber_opens_model' W p z m]
    refine (localPullMetric_inner g Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hev : chartGramPi h p =ᶠ[𝓝 w] coefficientGram (pullbackMetricCoefficients g ψ) := by
    filter_upwards [ht] with y hy
    funext l m
    rw [chartGramPi_apply, chartGramOnE_def, hgram, extChartAt_opens_model_symm' W p hy,
      coefficientGram_apply]
  have hjet := jet2_congr_of_eventuallyEq hev
  have hs : scalarOnE (I := 𝓘(ℝ, V)) p (u ∘ Subtype.val) =ᶠ[𝓝 w] u := by
    filter_upwards [ht] with y hy
    rw [scalarOnE_def, Function.comp_apply, extChartAt_opens_model_symm' W p hy]
  have hG : DifferentiableAt ℝ (chartGramPi h p) w := by
    have hc := gramPi_smooth' h p
    rw [← hpe] at ht ⊢
    exact (hc.contDiffAt ht).differentiableAt (by simp)
  have hsymm : (extChartAt 𝓘(ℝ, V) p).symm w = p := extChartAt_to_inv p
  unfold lapJet
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hinv : chartInvGramMatrix h p p i j =
      (Matrix.of (jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) w).1)⁻¹ i j := by
    rw [← hjet, jet2_chartGram_invGram h p w i j, chartInvGramOnE_def, hsymm]
  rw [hinv, chartHessianTensor_def, chartIteratedPartialDeriv_def, hpe]
  congr 1
  rw [partialDeriv_congr_of_eventuallyEq (partialDeriv_eventuallyEq hs j) i]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chartChristoffel_eq_jet h p hG i j k, hjet, partialDeriv_congr_of_eventuallyEq hs k]

end Jet

section Bound

open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Compactness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem contDiff_partialDeriv {u : V → ℝ} (hu : ContDiff ℝ ∞ u)
    (i : Fin (Module.finrank ℝ V)) : ContDiff ℝ ∞ (partialDeriv i u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- `lapJet` is smooth in the jet and the point, wherever the jet is nondegenerate. -/
theorem contDiffAt_lapJet {u : V → ℝ} (hu : ContDiff ℝ ∞ u)
    {P₀ : MatJet V (Module.finrank ℝ V) × V} (hP₀ : (Matrix.of P₀.1.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun P : MatJet V (Module.finrank ℝ V) × V => lapJet V u P.1 P.2) P₀ := by
  unfold lapJet
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  refine ((contDiffAt_jetInvGram hP₀ i j).comp P₀ contDiffAt_fst).mul ?_
  refine ((contDiff_partialDeriv (contDiff_partialDeriv hu j) i).comp
    contDiff_snd).contDiffAt.sub (ContDiffAt.sum fun k _ => ?_)
  exact ((contDiffAt_jetChristoffel (chartModelBasis V) hP₀ i j k).comp P₀
    contDiffAt_fst).mul ((contDiff_partialDeriv hu k).comp contDiff_snd).contDiffAt

/-- **Uniform Laplacian bound from smooth convergence of coefficients.** If smooth Gram
fields `G k` on `O ⊆ ℝ × V` converge smoothly on compact sets to a field `G₀` that is
nondegenerate on a compact `D ⊆ O`, then the spatial `lapJet` of a fixed smooth `u` is
eventually bounded on `D`, uniformly in the parameter. -/
theorem exists_eventually_abs_lapJet_le {O : Set (ℝ × V)} (hO : IsOpen O) {D : Set (ℝ × V)}
    (hD : IsCompact D) (hDO : D ⊆ O)
    {G : ℕ → ℝ × V → (Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ)}
    {G₀ : ℝ × V → (Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ)}
    (hG : ∀ k, ContDiffOn ℝ ∞ (G k) O) (hG₀ : ContDiffOn ℝ ∞ G₀ O)
    (hconv : MapCInfConvergenceOnCompacts O G G₀)
    (hdet : ∀ z ∈ D, (Matrix.of (G₀ z)).det ≠ 0) {u : V → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ D,
      |lapJet V u (jet2 (fun y => G k (z.1, y)) z.2) z.2| ≤ C := by
  have hj := mapCInfConvergence_spatial_jet2 hO hconv hG hG₀
  have hu0 := tendstoUniformlyOn_of_cPConvergence (hj D hD hDO 0)
  let J₀ : ℝ × V → MatJet V (Module.finrank ℝ V) × V :=
    fun z => (jet2 (fun y => G₀ (z.1, y)) z.2, z.2)
  have hJ₀ : ContinuousOn J₀ D :=
    ((contDiffOn_spatial_jet2 hO hG₀).continuousOn.mono hDO).prodMk
      continuous_snd.continuousOn
  have hK : IsCompact (J₀ '' D) := hD.image_of_continuousOn hJ₀
  let Φ : MatJet V (Module.finrank ℝ V) × V → ℝ := fun P => lapJet V u P.1 P.2
  have hΦ : ∀ P ∈ J₀ '' D, ContinuousAt Φ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact (contDiffAt_lapJet hu (hdet z hz)).continuousAt
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
    (fun P hP => (hΦ P hP).continuousWithinAt)
  have hr := hK.uniformContinuousAt_of_continuousAt Φ hΦ (Metric.dist_mem_uniformity one_pos)
  obtain ⟨δ, hδ, hδr⟩ :=
    (Metric.mem_uniformity_dist (α := MatJet V (Module.finrank ℝ V) × V)).1 hr
  refine ⟨C₀ + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu0 δ hδ] with k hk z hz
  have hdist : dist (J₀ z)
      ((jet2 (fun y => G k (z.1, y)) z.2, z.2) : MatJet V (Module.finrank ℝ V) × V) < δ := by
    simp only [J₀, Prod.dist_eq, dist_self]
    exact max_lt (hk z hz) hδ
  have key : dist (Φ (J₀ z)) (Φ (jet2 (fun y => G k (z.1, y)) z.2, z.2)) < 1 :=
    hδr hdist (mem_image_of_mem J₀ hz)
  have hb := hC₀ _ (mem_image_of_mem J₀ hz)
  rw [Real.norm_eq_abs] at hb
  rw [Real.dist_eq] at key
  have h1 := abs_sub_abs_le_abs_sub (Φ (jet2 (fun y => G k (z.1, y)) z.2, z.2)) (Φ (J₀ z))
  rw [abs_sub_comm] at h1
  change |Φ (jet2 (fun y => G k (z.1, y)) z.2, z.2)| ≤ C₀ + 1
  linarith

end Bound

section Pushforward

variable {V E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- The differential of the restriction of `ψ` to an open set is that of `ψ`. -/
theorem mfderiv_opens_restrict_apply {ψ : V → M} {U : Set V} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ψ U) (x : (⟨U, hU⟩ : TopologicalSpace.Opens V))
    (v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens V) => ψ x) x v =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x v := by
  let W : TopologicalSpace.Opens V := ⟨U, hU⟩
  have hψx : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (x : V) :=
    ((hψ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : W → V) x :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp x hψx hval
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ ∘ Subtype.val) x v = _
  rw [h]
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Subtype.val x v) = _
  rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, V)) W x v]

/-- **Push-forward of a compactly supported function along an injective immersion.** If
`ψ : V → M` is smooth, injective and immersive on an open set `U` with `dim V = dim M`, a
smooth `u` with compact support in `U` is `φ ∘ ψ` on `U` for a smooth `φ` on `M` supported in
`ψ '' tsupport u` whose values are `0` or values of `u`. -/
theorem exists_smooth_pushforward {ψ : V → M} {U : Set V} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ψ U) (hinj : InjOn ψ U)
    (himm : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {u : V → ℝ} (hu : ContDiff ℝ ∞ u)
    (hcpt : IsCompact (tsupport u)) (hsU : tsupport u ⊆ U) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ y ∈ U, φ (ψ y) = u y) ∧
      tsupport φ ⊆ ψ '' tsupport u ∧ ∀ x, φ x = 0 ∨ ∃ y ∈ U, φ x = u y := by
  classical
  let W : TopologicalSpace.Opens V := ⟨U, hU⟩
  let Ψ : W → M := fun x => ψ x
  have hΨ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ :=
    hψ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hinjΨ : Function.Injective Ψ := fun a b h => Subtype.ext (hinj a.2 b.2 h)
  have himmΨ (x : W) : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ x) := fun v w hvw =>
    himm x x.2 ((mfderiv_opens_restrict_apply hU hψ x v).symm.trans
      (hvw.trans (mfderiv_opens_restrict_apply hU hψ x w)))
  obtain ⟨O, Φ, hOr, -, hΦs⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      Ψ hΨ hinjΨ himmΨ hdim
  let φ : M → ℝ := fun x => if h : x ∈ O then u ((Φ.symm ⟨x, h⟩ : W) : V) else 0
  let S := ψ '' tsupport u
  have hS : IsCompact S := hcpt.image_of_continuousOn (hψ.continuousOn.mono hsU)
  have hSc : IsClosed S := hS.isClosed
  have hmemO {y : V} (hy : y ∈ U) : ψ y ∈ O := by
    rw [← SetLike.mem_coe, hOr]
    exact ⟨⟨y, hy⟩, rfl⟩
  have hφψ : ∀ y ∈ U, φ (ψ y) = u y := by
    intro y hy
    have hm := hmemO hy
    simp only [φ, dite_eq_left hm]
    have : Φ.symm ⟨ψ y, hm⟩ = ⟨y, hy⟩ := hinjΨ (hΦs _)
    rw [this]
  have hzero : ∀ x, x ∉ S → φ x = 0 := by
    intro x hx
    by_cases h : x ∈ O
    · simp only [φ, dite_eq_left h]
      have hxy : ψ ((Φ.symm ⟨x, h⟩ : W) : V) = x := hΦs _
      refine image_eq_zero_of_notMem_tsupport fun hmem => hx ⟨_, hmem, hxy⟩
    · simp only [φ, dite_eq_right h]
  refine ⟨φ, ?_, hφψ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · have hxO : x ∈ O := by
        obtain ⟨y, hy, rfl⟩ := hx
        exact hmemO (hsU hy)
      have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x' : O => φ x') := by
        have heq : (fun x' : O => φ x') = fun x' => u ((Φ.symm x' : W) : V) := by
          funext x'
          simp only [φ, dite_eq_left x'.2]
        rw [heq]
        exact hu.contMDiff.comp (contMDiff_subtype_val.comp Φ.symm.contMDiff)
      exact contMDiffAt_subtype_iff.mp (hsm (⟨x, hxO⟩ : O))
    · have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hSc.isOpen_compl.mem_nhds hx] with x' hx'
        exact hzero x' hx'
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  · refine closure_minimal (fun x hx => ?_) hSc
    by_contra h
    exact hx (hzero x h)
  · intro x
    by_cases h : x ∈ O
    · refine Or.inr ⟨((Φ.symm ⟨x, h⟩ : W) : V), (Φ.symm ⟨x, h⟩).2, ?_⟩
      simp only [φ, dite_eq_left h]
    · exact Or.inl (by simp only [φ, dite_eq_right h])

end Pushforward

end RicciFlow.Bamler.Structure.RowCutoff

namespace RicciFlow.Bamler.Structure

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness

universe u uE

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _

/-- The chart of a static split limit is injective on its domain. -/
theorem SplitStaticLimit.injOn_chart {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    (i : ℕ) : InjOn (L.chart i) (L.domain i) := by
  intro a ha b hb hab
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have h := (L.chart_embedding i).injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
  exact congrArg Subtype.val h

/-- **Local parametrizations of the rows by a limit chart.** For a chart `c` of a static
split limit and a compact `K ⊆ c.target`, on late rows `chart i ∘ c.symm` is smooth and
injective with injective differential on every open `B ⊆ K`, and `c.symm '' K` lies in the
chart domain. -/
theorem SplitStaticLimit.eventually_chart_comp_symm {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit) {K : Set (EuclideanSpace ℝ (Fin 4))}
    (hK : IsCompact K) (hKt : K ⊆ c.target) :
    ∀ᶠ i in atTop, c.symm '' K ⊆ L.domain i ∧ InjOn (L.chart i ∘ c.symm) K ∧
      (∀ w ∈ K, Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) w)) ∧
      ∀ B ⊆ K, IsOpen B → ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) B := by
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hKimg : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  filter_upwards [L.exhausts _ hKimg, splitStaticChartImmersion X y t L _ hKimg] with i hdom himm
  refine ⟨hdom, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 := L.injOn_chart i (hdom ⟨a, ha, rfl⟩) (hdom ⟨b, hb, rfl⟩) hab
    exact c.symm.injOn (hKt ha) (hKt hb) h1
  · intro w hw
    have hwt := hKt hw
    have hdi : c.symm w ∈ L.domain i := hdom ⟨w, hw, rfl⟩
    have hcd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (L.chart i) (c.symm w) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp w hcd (hmd.mdifferentiableAt_symm hwt), ContinuousLinearMap.coe_comp]
    exact (himm (c.symm w) ⟨w, hw, rfl⟩).comp (hmd.symm.mfderiv_injective hwt)
  · intro B hBK _
    exact (L.chart_smooth i).comp (hcs.mono (hBK.trans hKt)) fun w hw => hdom ⟨w, hBK hw, rfl⟩

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure.ChartScalar

/-- **Row cutoffs with a uniform Laplacian bound**, proved. Around `z`, take a bump `β` in a
chart `c` of the limit supported in a small ball `B`; on late rows `chart i ∘ c.symm` is an
injective immersion on `B`, so `β` pushes forward to a smooth cutoff `φ_i`. Its Laplacian at
`chart i (c.symm w)` is `lapJet β` of the pulled back Gram field at `w`, which converges
smoothly, uniformly in the time window, to the nondegenerate limit field. -/
theorem rowCutoffLaplacian {k : ℕ} : RowCutoffLaplacianStatement.{u} E k := by
  intro hdim A X δ y hrows t hage L z U hU
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit := chart_mem_atlas _ z
  have hz : z ∈ c.source := mem_chart_source _ z
  have hy₀ : c z ∈ c.target := c.map_source hz
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  -- a ball around `c z` inside the target and mapped into `U`
  have hT : IsOpen (c.target ∩ c.symm ⁻¹' interior U) :=
    c.isOpen_inter_preimage_symm isOpen_interior
  have hzT : c z ∈ c.target ∩ c.symm ⁻¹' interior U := by
    refine ⟨hy₀, ?_⟩
    rw [mem_preimage, c.left_inv hz]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hT (c z) hzT
  let K := Metric.closedBall (c z) (R / 2)
  let B := Metric.ball (c z) (R / 2)
  have hKT : K ⊆ c.target ∩ c.symm ⁻¹' interior U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKt : K ⊆ c.target := fun w hw => (hKT hw).1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hB : IsOpen B := Metric.isOpen_ball
  -- the bump
  let β : ContDiffBump (c z) := ⟨R / 8, R / 4, by positivity, by linarith⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hβs : tsupport β = Metric.closedBall (c z) (R / 4) := β.tsupport_eq
  have hβc : IsCompact (tsupport β) := by
    rw [hβs]
    exact isCompact_closedBall _ _
  have hβB : tsupport β ⊆ B := by
    rw [hβs]
    exact Metric.closedBall_subset_ball (by linarith)
  -- the time window and the late rows
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  set η₂ := min η 1 with hη₂def
  have hη₂ : 0 < η₂ := lt_min hη one_pos
  have hη₂1 : η₂ ≤ 1 := min_le_right η 1
  have hη₂η : η₂ ≤ η := min_le_left η 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (L.eventually_chart_comp_symm (E := E) hc hK hKt)
  have hψs (j : ℕ) : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (L.chart (j + N) ∘ c.symm) B :=
    (hN (j + N) (by omega)).2.2.2 B hBK hB
  -- the Gram fields on `O = (-η₂, η₂) × B`
  let O : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := Ioo (-η₂) η₂ ×ˢ B
  have hO : IsOpen O := isOpen_Ioo.prod hB
  let D : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := Icc (-(η₂ / 2)) 0 ×ˢ tsupport β
  have hD : IsCompact D := isCompact_Icc.prod hβc
  have hDO : D ⊆ O := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hβB hq.2⟩
  let P : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun j q =>
    pullbackMetricCoefficients ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)) + q.1)) (L.chart (j + N) ∘ c.symm) q.2
  let P₀ : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun q => pullbackMetricCoefficients L.metric c.symm q.2
  let G : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))
      → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) → ℝ) := fun j q =>
    coefficientGramCLM (EuclideanSpace ℝ (Fin 4)) (P j q)
  let G₀ : ℝ × EuclideanSpace ℝ (Fin 4) → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))
      → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) → ℝ) := fun q =>
    coefficientGramCLM (EuclideanSpace ℝ (Fin 4)) (P₀ q)
  have hP (j : ℕ) : ContDiffOn ℝ ∞ (P j) O := by
    let n := L.subsequence (j + N)
    have hJ := contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage n) hB (hψs j)
    have hmap : ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2)) O :=
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2)) O
        (Ioo (t n - 1) (t n + 1) ×ˢ B) := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    exact (hJ.comp hmap hm2).congr fun q _ => rfl
  have hP₀ : ContDiffOn ℝ ∞ P₀ O :=
    (contDiffOn_pullback_metric_coefficients L.metric c.open_target hcs).comp
      contDiff_snd.contDiffOn fun q hq => hKt (hBK hq.2)
  have hG (j : ℕ) : ContDiffOn ℝ ∞ (G j) O :=
    (coefficientGramCLM (EuclideanSpace ℝ (Fin 4))).contDiff.comp_contDiffOn (hP j)
  have hG₀ : ContDiffOn ℝ ∞ G₀ O :=
    (coefficientGramCLM (EuclideanSpace ℝ (Fin 4))).contDiff.comp_contDiffOn hP₀
  have hGc : MapCInfConvergenceOnCompacts O G G₀ := by
    let bas := chartModelBasis (EuclideanSpace ℝ (Fin 4))
    let Ob : Set (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4)) := Ioo (-1) 1 ×ˢ (B ×ˢ univ)
    have hOb : IsOpen Ob := isOpen_Ioo.prod (hB.prod isOpen_univ)
    let F : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) → ℝ := fun j =>
      rowMetricCoord (X (L.subsequence (j + N))).data.S.base.metric
        (t (L.subsequence (j + N))) (L.chart (j + N)) c
    have hF (j : ℕ) : ContDiffOn ℝ ∞ (F j) Ob := by
      let n := L.subsequence (j + N)
      have hJ := contDiffOn_joint_pullbackMetricCoefficients
        (X n).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage n) hB
        (hψs j)
      have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2.1)) Ob :=
        ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      have hm2 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2.1)) Ob
          (Ioo (t n - 1) (t n + 1) ×ˢ B) := fun q hq =>
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
      have h1 := (hJ.comp hmap hm2).clm_apply
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      have h2 := h1.clm_apply
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      exact h2.congr fun q _ => rfl
    have hF₀ : ContDiffOn ℝ ∞ (limitMetricCoord L.metric c) Ob := by
      have hB₀ := contDiffOn_pullback_metric_coefficients L.metric c.open_target hcs
      have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => q.2.1) Ob :=
        (contDiff_fst.comp contDiff_snd).contDiffOn
      have h1 := (hB₀.comp hmap fun q hq => hKt (hBK hq.2.1)).clm_apply
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      have h2 := h1.clm_apply
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      exact h2.congr fun q _ => rfl
    let Λ : ℝ × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 4))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 4))).prod 0)
    have hΛ : ‖Λ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      simp only [Λ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_apply, Prod.norm_def, norm_zero,
        one_mul]
      rw [max_eq_left (norm_nonneg q.2)]
    have hentry (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
        MapCInfConvergenceOnCompacts O (fun j q => G j q l m) (fun q => G₀ q l m) := by
      intro K' hK' hK'O p
      have hp : (p : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hconvN : MapCPConvergenceOn
          (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p F
          (limitMetricCoord L.metric c) := by
        intro ε hε
        obtain ⟨k0, hk0⟩ := hconv p ε hε
        exact ⟨k0, fun j hj => hk0 (j + N) (by omega)⟩
      have hl : bas l ≠ 0 := bas.ne_zero l
      have hm : bas m ≠ 0 := bas.ne_zero m
      let a : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) := (0, 0, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m)
      have hΛa (q : ℝ × EuclideanSpace ℝ (Fin 4)) :
          Λ q + a = (q.1, q.2, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) := by
        simp [Λ, a]
      have hunit (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
          ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hOOb : ∀ q ∈ O, Λ q + a ∈ Ob := fun q hq => by
        rw [hΛa]
        exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2, mem_univ _⟩
      have hD' : ∀ q ∈ K', Λ q + a ∈
          (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) ∩ Ob := by
        intro q hq
        have h := hK'O hq
        refine ⟨?_, hOOb q h⟩
        rw [hΛa]
        exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, hBK h.2, hunit _ hl, hunit _ hm⟩
      have hsl := mapCPConvergenceOn_affine_slice hOb (fun j => (hF j).of_le hp)
        (hF₀.of_le hp) Λ hΛ a hD' hconvN
      have hslc (j : ℕ) : ContDiffOn ℝ p (fun q => F j (Λ q + a)) O :=
        ((hF j).comp (Λ.contDiff.add contDiff_const).contDiffOn hOOb).of_le hp
      have hslc₀ : ContDiffOn ℝ p (fun q => limitMetricCoord L.metric c (Λ q + a)) O :=
        (hF₀.comp (Λ.contDiff.add contDiff_const).contDiffOn hOOb).of_le hp
      have hsc := mapCPConvergenceOn_comp_clm hO hK'O hslc hslc₀
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) hsl
      have e1 : (fun j q => G j q l m) = fun j q =>
          ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) (F j (Λ q + a)) := by
        funext j q
        rw [hΛa]
        change P j q (bas l) (bas m) = _
        rw [bilin_rescale (P j q) hl hm]
        rfl
      have e2 : (fun q => G₀ q l m) = fun q =>
          ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ)
            (limitMetricCoord L.metric c (Λ q + a)) := by
        funext q
        rw [hΛa]
        change P₀ q (bas l) (bas m) = _
        rw [bilin_rescale (P₀ q) hl hm]
        rfl
      rw [e1, e2]
      exact hsc
    have hrow (l : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
        MapCInfConvergenceOnCompacts O (fun j q m => G j q l m) (fun q m => G₀ q l m) :=
      mapCInfConvergence_pi hO (fun m => hentry l m)
        (fun m j => contDiffOn_pi.mp (contDiffOn_pi.mp (hG j) l) m)
        (fun m => contDiffOn_pi.mp (contDiffOn_pi.mp hG₀ l) m)
    exact mapCInfConvergence_pi hO hrow (fun l j => contDiffOn_pi.mp (hG j) l)
      (fun l => contDiffOn_pi.mp hG₀ l)
  have hdet : ∀ q ∈ D, (Matrix.of (G₀ q)).det ≠ 0 := by
    intro q hq
    exact det_coefficientGram_ne_zero' fun v hv => pullbackMetricCoefficients_pos L.metric
      (hmd.symm.mfderiv_injective (hKt (hBK (hβB hq.2)))) hv
  obtain ⟨C, hC⟩ := RowCutoff.exists_eventually_abs_lapJet_le hO hD hDO hG hG₀ hGc hdet hβ
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hC
  refine ⟨max C 0, η₂ / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N' + N)] with i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, by omega⟩
  obtain ⟨-, hinj, himm, -⟩ := hN (j + N) (by omega)
  obtain ⟨φ, hφ, hφψ, hφs, hφv⟩ := RowCutoff.exists_smooth_pushforward hB (hψs j)
    (hinj.mono hBK) (fun w hw => himm w (hBK hw)) hV hβ hβc hβB
  refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
  · refine hφs.trans ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨c.symm w, interior_subset (hKT (hBK (hβB hw))).2, rfl⟩
  · intro x
    rcases hφv x with h | ⟨w, -, h⟩
    · rw [h]
      norm_num
    · rw [h]
      exact β.le_one
  · have he : L.chart (j + N) z = (L.chart (j + N) ∘ c.symm) (c z) := by
      simp only [Function.comp_apply, c.left_inv hz]
    rw [he, hφψ _ (Metric.mem_ball_self (by linarith))]
    exact β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  · intro r hr x
    by_cases hx : x ∈ (L.chart (j + N) ∘ c.symm) '' tsupport β
    · obtain ⟨w, hw, rfl⟩ := hx
      have hlap := RowCutoff.laplacian_eq_lapJet
        ((X (L.subsequence (j + N))).data.S.base.metric r) hB (hψs j)
        (fun w hw => himm w (hBK hw)) hV hφ hβ hφψ (hβB hw)
      unfold sliceLaplacian
      rw [hlap]
      have hq : (r - t (L.subsequence (j + N)), w) ∈ D :=
        ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hw⟩
      have h := hN' j (by omega) _ hq
      have hr' : t (L.subsequence (j + N)) + (r - t (L.subsequence (j + N))) = r := by ring
      simp only [G, P, hr'] at h
      exact h.trans (le_max_left _ _)
    · have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hφs h)
      unfold sliceLaplacian
      rw [laplacian_congr_of_eventuallyEq _ _ (hφ x) contMDiffAt_const hev, laplacian_const]
      simp

end RicciFlow.Bamler.Structure
