/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import DifferentialGeometry.Geometry.Metric.LipschitzApproximation

/-! # Local convolution input for global radius-cutoff smoothing

This public local leaf follows the chart/convolution proof of the private
`local_smooth_approx` in the pinned DG Manifold/LipschitzApproximation source.
It exposes that input for the existing noncompact partition-of-unity engine.
Neither regular-slice completeness nor compact support of the seed is used.
-/
noncomputable section
open Bundle Manifold Filter Set Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Actual Riemannian Lipschitz control supplies local smooth convolution
approximants with the same physical directional-derivative scale. -/
theorem splittingTrajectory_local_lipschitz_smoothing
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {κ : ℝ≥0} (hκ : (1 : ℝ) < κ) (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ ε : ℝ, 0 < ε →
      ∃ h : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ h U ∧
        (∀ x ∈ U, |h x - f x| < ε) ∧
        ∀ x ∈ U, ∀ v : TangentSpace I x,
          |(show ℝ from mfderiv I 𝓘(ℝ) h x v)| ≤ (κ : ℝ) ^ 2 * L * Real.sqrt (g.inner x v v) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let e := trivializationAt E (TangentSpace I) p
  let A : TangentSpace I p ≃L[ℝ] E :=
    e.continuousLinearEquivAt ℝ p (mem_baseSet_trivializationAt E (TangentSpace I) p)
  let φ : M → TangentSpace I p := fun x => A.symm (extChartAt I p x)
  let ψ : TangentSpace I p → M := fun v => (extChartAt I p).symm (A v)
  have hφsmooth : ContMDiffOn I 𝓘(ℝ, TangentSpace I p) ∞ φ (extChartAt I p).source :=
    A.symm.contDiff.contMDiff.comp_contMDiffOn (by
      simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (x := p) (n := ∞)))
  have hψsmooth : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ ψ
      (A ⁻¹' (extChartAt I p).target) :=
    (contMDiffOn_extChartAt_symm p).comp A.contDiff.contMDiff.contMDiffOn (fun _ h => h)
  have hψφ (x : M) (hx : x ∈ (extChartAt I p).source) : ψ (φ x) = x := by
    dsimp only [φ, ψ]
    rw [A.apply_symm_apply, (extChartAt I p).left_inv hx]
  have hV := Metric.eventually_tangent_transport_le g p hκ
  obtain ⟨V, hVV, hVo, hpV⟩ := mem_nhds_iff.mp hV
  have htarget : IsOpen (A ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage A.continuous
  have hptarget : A (φ p) ∈ (extChartAt I p).target := by
    simpa only [φ, A.apply_symm_apply] using (extChartAt I p).map_source (mem_extChartAt_source p)
  have hψp : ContinuousAt ψ (φ p) :=
    (hψsmooth.continuousOn (φ p) hptarget).continuousAt (htarget.mem_nhds hptarget)
  have hpreV : ψ ⁻¹' V ∈ 𝓝 (φ p) := by
    apply hψp.preimage_mem_nhds
    rw [hψφ p (mem_extChartAt_source p)]
    exact hVo.mem_nhds hpV
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (htarget.mem_nhds hptarget) hpreV)
  let W : Set (TangentSpace I p) := Metric.ball (φ p) r
  let U : Set M := (extChartAt I p).source ∩ φ ⁻¹' W
  have hUo : IsOpen U := hφsmooth.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_source p) isOpen_ball
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
  have hWV : ∀ v ∈ W, ψ v ∈ V := fun v hv => (hrsub hv).2
  have hWt : ∀ v ∈ W, A v ∈ (extChartAt I p).target := fun v hv => (hrsub hv).1
  have hUV : U ⊆ V := by
    intro x hx
    have h := hWV (φ x) hx.2
    rwa [hψφ x hx.1] at h
  have hφbound (x : M) (hx : x ∈ U) (v : TangentSpace I x) :
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) φ x v‖ ≤ κ * Real.sqrt (g.inner x v v) := by
    have hxs : x ∈ (chartAt H p).source := by simpa only [extChartAt_source] using hx.1
    have hder := mfderiv_comp x A.symm.hasMFDerivAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (I := I) hxs)
    change ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (A.symm ∘ extChartAt I p) x v‖ ≤ _
    rw [hder, A.symm.hasMFDerivAt.mfderiv]
    change ‖A.symm (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x v)‖ ≤ _
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hxs]
    have hAs : (A.symm : E → TangentSpace I p) = e.symmL ℝ p :=
      e.symm_continuousLinearEquivAt_eq _
    rw [hAs, norm_eq_sqrt_real_inner]
    exact (hVV (hUV hx)).2.1 v
  have hψbound (v : TangentSpace I p) (hv : v ∈ W) (w : TangentSpace I p) :
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I ψ v w‖ ≤ κ * ‖w‖ := by
    have hvT := hWt v hv
    have hy := (extChartAt I p).map_target hvT
    have hs := ((contMDiffOn_extChartAt_symm (n := ∞) p) (A v) hvT).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hvT)
    have hder := mfderiv_comp v (hs.mdifferentiableAt (by simp)) A.hasMFDerivAt.mdifferentiableAt
    change ‖mfderiv 𝓘(ℝ, TangentSpace I p) I ((extChartAt I p).symm ∘ A) v w‖ ≤ _
    rw [hder, A.hasMFDerivAt.mfderiv]
    change ‖mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (A v) (A w)‖ ≤ _
    have htriv := TangentBundle.symmL_trivializationAt (I := I) (by
      simpa only [extChartAt_source] using hy)
    rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ,
      (extChartAt I p).right_inv hvT] at htriv
    rw [← htriv]
    have hA : (A : TangentSpace I p → E) = e.continuousLinearMapAt ℝ p :=
      e.coe_continuousLinearEquivAt_eq _
    have hAw : A w = e.continuousLinearMapAt ℝ p w := congrFun hA w
    rw [hAw, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact (hVV (hWV v hv)).2.2 w
  have hLip : LipschitzOnWith (κ * L) (f ∘ ψ) W := by
    intro v hv w hw
    have hdist : riemannianEDistOf g (ψ v) (ψ w) ≤ ENNReal.ofReal (κ * dist v w) := by
      apply riemannianEDist_le_of_mfderivWithin_le (s := W) (U := W)
        ((hψsmooth.mono (fun y hy => hWt y hy)).of_le (by simp)) Subset.rfl
      · intro y hy z
        rw [mfderivWithin_eq_mfderiv
          (isOpen_ball.uniqueMDiffWithinAt hy)
          (((hψsmooth y (hWt y hy)).contMDiffAt
            (htarget.mem_nhds (hWt y hy))).mdifferentiableAt (by simp)),
          ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hψbound y hy z)
      · exact (convex_ball (φ p) r).segment_subset hv hw
    calc edist (f (ψ v)) (f (ψ w)) ≤ (L : ℝ≥0∞) * riemannianEDistOf g (ψ v) (ψ w) := hf _ _
      _ ≤ (L : ℝ≥0∞) * ENNReal.ofReal (κ * dist v w) := mul_le_mul_right hdist _
      _ = (κ * L : ℝ≥0) * edist v w := by
        rw [ENNReal.ofReal_mul κ.coe_nonneg, edist_dist]
        simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
        ring
  obtain ⟨F, hF, hFeq⟩ := hLip.extend_real
  obtain ⟨G, hGs, hGL, hGlim⟩ := hF.exists_contDiff_lipschitz_tendstoUniformly
  refine ⟨U, hUo, hpU, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.mp hGlim) ε hε).exists
  let h : M → ℝ := G n ∘ φ
  refine ⟨h, (hGs n).contMDiff.comp_contMDiffOn (hφsmooth.mono inter_subset_left), ?_, ?_⟩
  · intro x hx
    have heq : F (φ x) = f x := by
      rw [← hFeq hx.2]
      simp only [Function.comp_apply, hψφ x hx.1]
    simpa only [h, Function.comp_apply, heq, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm]
      using hn (φ x)
  · intro x hx v
    have hgd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) (G n) (φ x) :=
      ((hGs n).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have hpd := ((hφsmooth x hx.1).contMDiffAt
      ((isOpen_extChartAt_source p).mem_nhds hx.1)).mdifferentiableAt (by simp)
    have hd := mfderiv_comp x hgd hpd
    change |(show ℝ from mfderiv I 𝓘(ℝ) (G n ∘ φ) x v)| ≤ _
    rw [hd]
    change |(show ℝ from mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) (G n) (φ x)
      (mfderiv I 𝓘(ℝ, TangentSpace I p) φ x v))| ≤ _
    rw [mfderiv_eq_fderiv, ← Real.norm_eq_abs]
    have hb := (fderiv ℝ (G n) (φ x)).le_opNorm (mfderiv I 𝓘(ℝ, TangentSpace I p) φ x v)
    calc _ ≤ ‖fderiv ℝ (G n) (φ x)‖ * ‖mfderiv I 𝓘(ℝ, TangentSpace I p) φ x v‖ := hb
      _ ≤ (κ * L : ℝ≥0) * (κ * Real.sqrt (g.inner x v v)) :=
        mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (hGL n)) (hφbound x hx v)
          (norm_nonneg _) (by positivity)
      _ = _ := by simp only [NNReal.coe_mul]; ring

/-- The native noncompact partition engine globalizes the local convolution
input. The additive one is explicit; no support or completeness is assumed. -/
theorem splittingTrajectory_global_lipschitz_smoothing
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (L : ℝ≥0)
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧ (∀ x, |F x - f x| ≤ ε) ∧
      ∀ x (v : TangentSpace I x),
        |mvfderiv I F x v| ≤ (4 * (L : ℝ) + 1) * Real.sqrt (g.inner x v v) := by
  apply exists_contMDiff_approx_with_mvfderiv_bound_of_local g f (4 * (L : ℝ)) _ hε
  intro x
  obtain ⟨U, hU, hxU, happrox⟩ := splittingTrajectory_local_lipschitz_smoothing g hf
    (κ := 2) (by norm_num) x
  refine ⟨U, hU, hxU, ?_⟩
  intro δ hδ
  obtain ⟨u, hu, herr, hdu⟩ := happrox δ hδ
  refine ⟨u, hu, fun y hy => (herr y hy).le, ?_⟩
  intro y hy v
  have he : mvfderiv I u y v = (mfderiv I 𝓘(ℝ) u y) v := by
    rw [mvfderiv]
    rfl
  rw [he]
  simpa only [NNReal.coe_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] using hdu y hy v


end RicciFlow.VolumeDichotomy.Closing
