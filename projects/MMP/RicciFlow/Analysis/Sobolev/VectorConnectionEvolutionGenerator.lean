/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Actual-domain invariance and weak vector evolution

The same native limit evolution preserves the actual weak connection-Laplacian domain.
Its produced H¹ lift satisfies the physical weak equation, including the right derivative at zero.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private abbrev rate (n : ℕ) : ℝ := (n : ℝ)+1
private theorem rate_pos (n : ℕ) : 0 < rate n := by positivity
private theorem rate_top : Tendsto rate atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private theorem bounded_resolvent_commute (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (t : ℝ) (f : TensorL2 1 0 g) :
    vectorConnectionBoundedEvolution g r hr t (vectorConnectionResolvent g s hs f) =
      vectorConnectionResolvent g s hs (vectorConnectionBoundedEvolution g r hr t f) := by
  have hR : Commute (vectorConnectionResolvent g r hr) (vectorConnectionResolvent g s hs) :=
    vectorConnectionResolvent_commute g r s hr hs
  have hY := ((Commute.one_left (vectorConnectionResolvent g s hs)).sub_left
    (hR.smul_left r)).smul_left r
  exact congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g => F f)
    ((hY.neg_left.smul_left t).exp_left.eq)

/-- The actual limit evolution commutes with each actual positive-shift resolvent. -/
theorem vectorConnectionEvolution_resolvent_commute (g : SmoothRiemannianMetric I M)
    (s : ℝ) (hs : 0 < s) (t : ℝ≥0) (f : TensorL2 1 0 g) :
    vectorConnectionEvolution g t (vectorConnectionResolvent g s hs f) =
      vectorConnectionResolvent g s hs (vectorConnectionEvolution g t f) := by
  apply tendsto_nhds_unique
    (vectorConnectionEvolution_tendsto g rate rate_pos rate_top _ t)
  have heq : (fun n => vectorConnectionBoundedEvolution g (rate n) (rate_pos n) t
      (vectorConnectionResolvent g s hs f)) =
      (fun n => vectorConnectionResolvent g s hs
        (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) t f)) :=
    funext fun n => bounded_resolvent_commute g _ _ _ _ _ _
  rw [heq]
  exact ((vectorConnectionResolvent g s hs).continuous.tendsto _).comp
    (vectorConnectionEvolution_tendsto g rate rate_pos rate_top f t)

/-- The produced native H¹ trajectory for data in the actual operator domain. -/
def vectorConnectionEvolutionH1 (g : SmoothRiemannianMetric I M) (t : ℝ≥0)
    (z : (vectorWeakConnectionLaplacian g).domain) : TensorH1Compl g 1 0 :=
  vectorConnectionResolventH1 g 1 (by norm_num)
    (vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z+(z : TensorL2 1 0 g)))

/-- The produced H¹ lift realizes exactly the same true-L² evolution. -/
theorem vectorConnectionEvolutionH1_inclusion (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    TensorH1ComplToTensorL2 g 1 0 (vectorConnectionEvolutionH1 g t z) =
      vectorConnectionEvolution g t (z : TensorL2 1 0 g) := by
  change vectorConnectionResolvent g 1 (by norm_num)
    (vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z+(z : TensorL2 1 0 g))) = _
  rw [← vectorConnectionEvolution_resolvent_commute]
  congr 1
  simpa only [one_smul] using vectorConnectionResolvent_inverse g 1 (by norm_num) z

/-- The actual all-H¹ weak equation holds for the produced native lift. -/
theorem vectorConnectionEvolutionH1_weak (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) (b : TensorH1Compl g 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ =
      ⟪vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z),
        TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ := by
  have h := vectorConnectionResolventH1_weak g 1 (by norm_num)
    (vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z+(z : TensorL2 1 0 g))) b
  change 1 * ⟪TensorH1ComplToTensorL2 g 1 0 (vectorConnectionEvolutionH1 g t z),_⟫_ℝ +
    ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z),_⟫_ℝ = _ at h
  rw [vectorConnectionEvolutionH1_inclusion,map_add,inner_add_left,one_mul] at h
  linarith

/-- The same limit evolution preserves the actual operator graph and commutes with its value. -/
theorem vectorConnectionEvolution_graph (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    (vectorConnectionEvolution g t (z : TensorL2 1 0 g),
      vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z)) ∈
      (vectorWeakConnectionLaplacian g).graph := by
  exact (vectorWeakConnectionLaplacian_graph g _ _).mpr
    ⟨vectorConnectionEvolutionH1 g t z,vectorConnectionEvolutionH1_inclusion g t z,
      vectorConnectionEvolutionH1_weak g t z⟩

/-- The produced trajectory's physical covariant energy has the exact coefficient-one pairing. -/
theorem vectorConnectionEvolutionH1_energy (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z)‖ ^ 2 =
      ⟪vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z),
        vectorConnectionEvolution g t (z : TensorL2 1 0 g)⟫_ℝ := by
  simpa only [real_inner_self_eq_norm_sq,vectorConnectionEvolutionH1_inclusion] using
    vectorConnectionEvolutionH1_weak g t z (vectorConnectionEvolutionH1 g t z)

/-- The actual native H¹ norm is mass plus the same physical covariant energy. -/
theorem vectorConnectionEvolutionH1_norm (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    ‖vectorConnectionEvolutionH1 g t z‖ ^ 2 =
      ‖vectorConnectionEvolution g t (z : TensorL2 1 0 g)‖ ^ 2 +
      ⟪vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z),
        vectorConnectionEvolution g t (z : TensorL2 1 0 g)⟫_ℝ := by
  rw [vectorH1_norm_sq_eq_mass_add_covGrad,vectorConnectionEvolutionH1_inclusion,
    vectorConnectionEvolutionH1_energy]

/-- Every produced actual-domain trajectory is strongly continuous in the native H¹ norm. -/
theorem vectorConnectionEvolutionH1_continuous (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    Continuous (fun t : ℝ≥0 => vectorConnectionEvolutionH1 g t z) :=
  (vectorConnectionResolventH1 g 1 (by norm_num)).continuous.comp
    (vectorConnectionEvolution_continuous g (vectorWeakConnectionLaplacian g z+z))

/-- True-L² realization uniquely determines the entire produced actual-domain H¹ family. -/
theorem vectorConnectionEvolutionH1_unique (g : SmoothRiemannianMetric I M)
    (Q : ℝ≥0 → (vectorWeakConnectionLaplacian g).domain → TensorH1Compl g 1 0)
    (hQ : ∀ t z, TensorH1ComplToTensorL2 g 1 0 (Q t z) =
      vectorConnectionEvolution g t (z : TensorL2 1 0 g)) : Q = vectorConnectionEvolutionH1 g := by
  funext t z
  exact vectorH1ToTensorL2_injective g ((hQ t z).trans
    (vectorConnectionEvolutionH1_inclusion g t z).symm)

private theorem derivatives_uniform (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) (T : ℝ) (hT : 0 < T) :
    TendstoUniformlyOn
      (fun n s => -vectorConnectionBoundedEvolution g (rate n) (rate_pos n) s
        (vectorConnectionYosida g (rate n) (rate_pos n) (z : TensorL2 1 0 g)))
      (fun s => -vectorConnectionEvolution g s.toNNReal (vectorWeakConnectionLaplacian g z))
      atTop (Ioo (0 : ℝ) T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hY := (tendsto_iff_norm_sub_tendsto_zero.mp
    (vectorConnectionRegularization_graph_tendsto g rate rate_pos rate_top z).snd_nhds).eventually
      (gt_mem_nhds (half_pos hε))
  obtain ⟨Ny,hNy⟩ := eventually_atTop.mp hY
  obtain ⟨Nu,hNu⟩ := vectorConnectionEvolution_uniform g rate rate_pos rate_top
    (vectorWeakConnectionLaplacian g z) ⟨T,hT.le⟩ (ε/2) (half_pos hε)
  refine eventually_atTop.mpr ⟨max Ny Nu,fun n hn s hs => ?_⟩
  have hy := hNy n ((le_max_left Ny Nu).trans hn)
  have hu := hNu n ((le_max_right Ny Nu).trans hn) ⟨s,hs.1.le⟩ hs.2.le
  change ‖vectorConnectionYosida g (rate n) (rate_pos n) z-
    vectorWeakConnectionLaplacian g z‖ < ε/2 at hy
  change ‖vectorConnectionBoundedEvolution g (rate n) (rate_pos n) s
    (vectorWeakConnectionLaplacian g z)-vectorConnectionEvolution g ⟨s,hs.1.le⟩
      (vectorWeakConnectionLaplacian g z)‖ < ε/2 at hu
  have he : s.toNNReal = (⟨s,hs.1.le⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal s hs.1.le
  rw [he]
  simp only [dist_eq_norm,neg_sub_neg]
  have hc := vectorConnectionBoundedEvolution_contract g (rate n) (rate_pos n) s hs.1.le
    (vectorConnectionYosida g (rate n) (rate_pos n) z-vectorWeakConnectionLaplacian g z)
  rw [map_sub] at hc
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) s
      (vectorConnectionYosida g (rate n) (rate_pos n) z))
    (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) s (vectorWeakConnectionLaplacian g z))
    (vectorConnectionEvolution g ⟨s,hs.1.le⟩ (vectorWeakConnectionLaplacian g z))
  linarith

private theorem derivative_pos (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g))
      (-vectorConnectionEvolution g t.toNNReal (vectorWeakConnectionLaplacian g z)) t := by
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (derivatives_uniform g z (t+1) (by linarith))
  · exact Eventually.of_forall fun n s _ => by
      simpa only [vectorConnectionBoundedEvolution_commute] using
        vectorConnectionBoundedEvolution_hasDerivAt g (rate n) (rate_pos n) z s
  · intro s hs
    simpa only [Real.coe_toNNReal s hs.1.le] using
      vectorConnectionEvolution_tendsto g rate rate_pos rate_top z s.toNNReal
  · exact ⟨ht,by linarith⟩

private theorem derivative_zero (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    HasDerivWithinAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g))
      (-vectorWeakConnectionLaplacian g z) (Ici (0 : ℝ)) 0 := by
  have hc := (vectorConnectionEvolution_continuous g (z : TensorL2 1 0 g)).comp
    continuous_real_toNNReal
  have hd : (fun s : ℝ => deriv
      (fun u : ℝ => vectorConnectionEvolution g u.toNNReal (z : TensorL2 1 0 g)) s)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s => -vectorConnectionEvolution g s.toNNReal (vectorWeakConnectionLaplacian g z)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (derivative_pos g z s hs).deriv
  have hl := (((vectorConnectionEvolution_continuous g (vectorWeakConnectionLaplacian g z)).comp
    continuous_real_toNNReal).neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hl' := hl.congr' hd.symm
  simp only [Function.comp_def,Pi.neg_apply,Real.toNNReal_zero,
    vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply] at hl'
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (derivative_pos g z s hs).differentiableAt.differentiableWithinAt)
    hc.continuousAt.continuousWithinAt self_mem_nhdsWithin hl'

/-- The same native trajectory has its actual strong derivative at every positive time. -/
theorem vectorConnectionEvolution_hasDerivAt (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (ht : 0 < t) (z : (vectorWeakConnectionLaplacian g).domain) :
    HasDerivAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g))
      (-vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z)) (t : ℝ) := by
  simpa only [Real.toNNReal_coe] using derivative_pos g z t ht

/-- The actual operator-domain derivative includes the separately justified right endpoint zero. -/
theorem vectorConnectionEvolution_hasDerivWithinAt (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    HasDerivWithinAt (fun s : ℝ => vectorConnectionEvolution g s.toNNReal (z : TensorL2 1 0 g))
      (-vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z))
      (Ici (0 : ℝ)) (t : ℝ) := by
  by_cases ht : t = 0
  · subst t
    simpa only [NNReal.coe_zero,vectorConnectionEvolution_zero,ContinuousLinearMap.id_apply] using
      derivative_zero g z
  · exact (vectorConnectionEvolution_hasDerivAt g t (pos_iff_ne_zero.mpr ht) z).hasDerivWithinAt

/-- Every native H¹ test sees the actual covariant weak heat identity, including time zero. -/
theorem vectorConnectionEvolution_pairing_hasDerivWithinAt (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) (b : TensorH1Compl g 1 0) :
    HasDerivWithinAt (fun s : ℝ => ⟪vectorConnectionEvolution g s.toNNReal
      (z : TensorL2 1 0 g),TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
      (-⟪tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ) (Ici (0 : ℝ)) (t : ℝ) := by
  simpa only [inner_zero_right,zero_add,inner_neg_left,vectorConnectionEvolutionH1_weak] using
    (vectorConnectionEvolution_hasDerivWithinAt g t z).inner ℝ
      (hasDerivWithinAt_const (t : ℝ) (Ici (0 : ℝ)) (TensorH1ComplToTensorL2 g 1 0 b))

/-- The actual native mass derivative is minus twice the physical covariant energy. -/
theorem vectorConnectionEvolution_norm_sq_hasDerivWithinAt (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (z : (vectorWeakConnectionLaplacian g).domain) :
    HasDerivWithinAt (fun s : ℝ => ‖vectorConnectionEvolution g s.toNNReal
      (z : TensorL2 1 0 g)‖ ^ 2)
      (-2 * ‖tensorCovGradL2Compl g 1 0 (vectorConnectionEvolutionH1 g t z)‖ ^ 2)
      (Ici (0 : ℝ)) (t : ℝ) := by
  have hd := vectorConnectionEvolution_hasDerivWithinAt g t z
  have hn := hd.inner ℝ hd
  simp only [Real.toNNReal_coe,inner_neg_left,inner_neg_right,real_inner_self_eq_norm_sq] at hn
  have he₁ := (vectorConnectionEvolutionH1_energy g t z).symm
  have he₂ := (real_inner_comm (vectorConnectionEvolution g t (z : TensorL2 1 0 g))
    (vectorConnectionEvolution g t (vectorWeakConnectionLaplacian g z))).symm.trans he₁
  simp only [he₁,he₂] at hn
  convert hn using 1
  ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
