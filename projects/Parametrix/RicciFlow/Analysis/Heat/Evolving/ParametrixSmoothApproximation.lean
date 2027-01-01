/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicOperatorUniformLimit
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorJoint
import RicciFlow.Geometry.Metric.Family.ModelChange

/-! # Genuine smooth approximation with exactly finite input regularity -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Every genuine Cm function can be approximated by a genuine smooth function
in the original intrinsic Cm norm. The actual normal-parametrix integral
supplies the approximation; no additional input derivatives are required. -/
theorem exists_smooth_intrinsic_approximation (q : SmoothRiemannianMetric I M)
    (m : ℕ) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : M → ℝ, ∃ hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u,
      finiteCovariantNorm q m (u - f) ((hu.of_le (by simp)).sub hf) < ε := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let : T2Space (TangentBundle J M) := FiberBundle.totalSpace_t2Space
  let G : ℝ → SmoothRiemannianMetric J M := fun _ => modelChangeMetric e q
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, q.inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    q.contMDiff.comp contMDiff_snd
  have hG := modelChangeMetric_contMDiffOn e (fun _ : ℝ => q) univ hg.contMDiffOn
  let b := stdOrthonormalBasis ℝ F
  let Q := fun (_ : ℝ) (_ : M) => (0 : ℝ)
  have hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q)
      (univ ×ˢ univ) := contMDiffOn_const
  obtain ⟨d⟩ := exists_normalParametrixAtlas b G isOpen_univ hG Q hQ
    (a := -1) (c := 1) (subset_univ _)
  obtain ⟨δ, hδ, hlim⟩ := intrinsicNormalOperator_uniform_initial_limit q e b
    (fun _ : ℝ => q) isOpen_Ioo (subset_univ _) hg.contMDiffOn Q d 0 m
    (S := {0}) isCompact_singleton
    (by intro s hs; simp only [mem_singleton_iff] at hs; subst s; norm_num)
    f hf ε hε
  let h := min (δ / 2) (1 / 2)
  have hh : 0 < h := lt_min (by positivity) (by norm_num)
  have hhδ : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hh1 : h < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨hUm, hsmall⟩ := hlim 0 (mem_singleton 0) h hh (by simpa using hhδ)
  have hj := d.contMDiffOn_operator_joint b G isOpen_univ hG Q isOpen_Ioo
    (subset_univ _) 0 f hf.continuous
  have hUinfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞
      (normalParametrixOperator G d.coefficients d.domain d.radius 0 0 h f) := by
    apply contMDiffOn_univ.mp
    exact hj.comp ((contMDiff_const (c := ((0, h) : ℝ × ℝ))).prodMk contMDiff_id).contMDiffOn
      (fun x _ => ⟨⟨by norm_num, ⟨by linarith, hh1⟩, hh⟩, mem_univ x⟩)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hUinfI := (contMDiff_iff_of_identity_diffeomorph Φ (fun _ => rfl) (by simp)).mpr hUinfJ
  have he := normalParametrixOperator_modelChange e (fun _ : ℝ => q)
    d.coefficients d.domain d.radius 0 0 h f
  have hUinf := hUinfI.congr (fun x => congrFun he.symm x)
  exact ⟨_, hUinf, hsmall⟩

/-- Smooth functions are dense among actual Cm functions in the intrinsic
Cm norm, with no replacement by an arbitrary jet completion. -/
theorem smooth_dense_intrinsic (q : SmoothRiemannianMetric I M) (m : ℕ) :
    Dense {f : IntrinsicScalarSpace q m | ContMDiff I 𝓘(ℝ, ℝ) ∞ f} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨u, hu, hsmall⟩ := exists_smooth_intrinsic_approximation q m f
    (IntrinsicScalarSpace.contMDiff q m f) hε
  let u' : IntrinsicScalarSpace q m := (⟨u, hu.of_le (by simp)⟩ : C^m⟮I, M; ℝ⟯)
  refine ⟨u', hu, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hsmall

end HeatParametrix
