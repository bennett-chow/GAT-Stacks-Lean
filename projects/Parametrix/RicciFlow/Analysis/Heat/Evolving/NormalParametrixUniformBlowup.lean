/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformBound
import RicciFlow.Geometry.Metric.Family.NormalRescalingLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform normal-coordinate asymptotics over compact terminal parameters -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Joint continuity of the actual rescaled amplitude on its common
normal-tube range, including zero and reversed gaps. -/
theorem NormalParametrixAtlas.continuousOn_rescaled_tube_amplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)}
    (hCT : C ⊆ T.base) (R : ℝ) :
    ContinuousOn (fun q : ℝ × (C × Metric.closedBall (0 : E) R) =>
      normalParametrixAmplitude g d.coefficients d.domain d.radius N
        (q.2.1.val.1 - q.1) (q.2.1.val.1, expMap (g q.2.1.val.1) q.2.1.val.2
          (orthonormalFrameVector b (coordinateMetricFrame g α) q.2.1.val
            (Real.sqrt q.1 • q.2.2.val)), q.2.1.val.2))
      ({τ : ℝ | Real.sqrt τ * R < T.radius} ×ˢ univ) := by
  let V := Metric.closedBall (0 : E) R
  let U := {τ : ℝ | Real.sqrt τ * R < T.radius}
  let F (τ : ℝ) (q : C × V) :=
    normalParametrixAmplitude g d.coefficients d.domain d.radius N
      (q.1.val.1 - τ) (q.1.val.1, expMap (g q.1.val.1) q.1.val.2
        (orthonormalFrameVector b (coordinateMetricFrame g α) q.1.val
          (Real.sqrt τ • q.2.val)), q.1.val.2)
  have hvbound (q : C × V) : ‖q.2.val‖ ≤ R := by
    simpa only [V, Metric.mem_closedBall, dist_zero_right] using q.2.property
  have harg : Continuous (fun q : ℝ × (C × V) =>
      (q.2.1.val, Real.sqrt q.1 • q.2.2.val)) :=
    (continuous_subtype_val.comp continuous_snd.fst).prodMk
      ((Real.continuous_sqrt.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd.snd))
  have hmap : ContinuousOn (fun q : ℝ × (C × V) => expMap (g q.2.1.val.1) q.2.1.val.2
      (orthonormalFrameVector b (coordinateMetricFrame g α) q.2.1.val
        (Real.sqrt q.1 • q.2.2.val))) (U ×ˢ univ) :=
    T.smooth_map.continuousOn.comp harg.continuousOn (by
      intro q hq
      refine ⟨hCT q.2.1.property, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hvbound q.2) (Real.sqrt_nonneg _)).trans_lt hq.1)
  have hp : Continuous (fun q : ℝ × (C × V) => q.2.1.val) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hFc : ContinuousOn (Function.uncurry F) (U ×ˢ univ) := by
    exact (d.continuousOn_terminal_family_amplitude b g N).comp
      (f := fun q : ℝ × (C × V) =>
        (q.2.1.val.1, q.1, expMap (g q.2.1.val.1) q.2.1.val.2
          (orthonormalFrameVector b (coordinateMetricFrame g α) q.2.1.val
            (Real.sqrt q.1 • q.2.2.val)), q.2.1.val.2))
      (hp.fst.continuousOn.prodMk (continuous_fst.continuousOn.prodMk
        (hmap.prodMk hp.snd.continuousOn)))
      (fun q _ => ⟨(T.time_subset (hCT q.2.1.property)).1, mem_univ _⟩)
  exact hFc

/-- On a retained normal tube, the actual normalized polynomial amplitude
tends to one uniformly over compact terminal parameters and bounded vectors. -/
theorem NormalParametrixAtlas.rescaled_amplitude_uniform_on_tube
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCT : C ⊆ T.base) (R : ℝ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝 0, ∀ p ∈ C, ∀ v : E, ‖v‖ ≤ R →
      |1 - normalParametrixAmplitude g d.coefficients d.domain d.radius N
        (p.1 - τ) (p.1, expMap (g p.1) p.2
          (orthonormalFrameVector b (coordinateMetricFrame g α) p (Real.sqrt τ • v)),
          p.2)| < ε := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let V := Metric.closedBall (0 : E) R
  let : CompactSpace V := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let U := {τ : ℝ | Real.sqrt τ * R < T.radius}
  have hU : U ∈ 𝓝 (0 : ℝ) := by
    exact (isOpen_lt (Real.continuous_sqrt.mul_const R) continuous_const).mem_nhds
      (by simpa only [mem_ofPred_eq, Real.sqrt_zero, zero_mul] using T.radius_pos)
  let F (τ : ℝ) (q : C × V) :=
    normalParametrixAmplitude g d.coefficients d.domain d.radius N
      (q.1.val.1 - τ) (q.1.val.1, expMap (g q.1.val.1) q.1.val.2
        (orthonormalFrameVector b (coordinateMetricFrame g α) q.1.val
          (Real.sqrt τ • q.2.val)), q.1.val.2)
  have hFc : ContinuousOn (Function.uncurry F) (U ×ˢ univ) :=
    d.continuousOn_rescaled_tube_amplitude b g N T hCT R
  have hF0 (q : C × V) : F 0 q = 1 := by
    dsimp only [F]
    rw [Real.sqrt_zero, zero_smul, sub_zero, orthonormalFrame_exp_zero]
    exact normalParametrixAmplitude_diagonal g d.coefficients d.radius_pos N _ _
      (d.diagonal _ (T.time_subset (hCT q.1.property)).1 _).1
      (d.diagonal _ (T.time_subset (hCT q.1.property)).1 _).2
  intro ε hε
  obtain ⟨W, hW, hw⟩ :=
    (isCompact_univ : IsCompact (univ : Set (C × V))).mem_uniformity_of_prod
      hFc (mem_of_mem_nhds hU) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_eq_nhds.mpr hU] at hW
  filter_upwards [hW] with τ hτ p hp v hv
  have h := hw τ hτ
    (⟨p, hp⟩, ⟨v, by simpa only [V, Metric.mem_closedBall, dist_zero_right] using hv⟩)
      (mem_univ _)
  change dist (F τ _) (F 0 _) < ε at h
  rw [hF0, dist_comm, Real.dist_eq] at h
  exact h

/-- The exact Gaussian limit is uniform in all terminal parameters in a
compact part of one retained normal tube and all vectors in a fixed ball. -/
theorem NormalParametrixAtlas.normalized_gaussian_uniform_on_tube
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCT : C ⊆ T.base) (R : ℝ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ p ∈ C, ∀ v : E, ‖v‖ ≤ R →
      |Real.exp (-(‖v‖ ^ 2) / 4) -
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          normalParametrix g d.coefficients d.domain d.radius N (p.1 - τ)
            (p.1, expMap (g p.1) p.2
              (orthonormalFrameVector b (coordinateMetricFrame g α) p (Real.sqrt τ • v)),
              p.2)| < ε := by
  have hr : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ * R < T.radius := by
    have hlim : Tendsto (fun τ : ℝ => Real.sqrt τ * R) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero, zero_mul] using
        ((Real.continuous_sqrt.tendsto 0).mul_const R).mono_left nhdsWithin_le_nhds
    exact hlim.eventually (gt_mem_nhds T.radius_pos)
  intro ε hε
  filter_upwards [(d.rescaled_amplitude_uniform_on_tube b g N T hC hCT R ε hε).filter_mono
    nhdsWithin_le_nhds, hr, self_mem_nhdsWithin] with τ ha hrτ hτ p hp v hv
  have hτ0 : 0 < τ := hτ
  have hvT : Real.sqrt τ • v ∈ Metric.ball (0 : E) T.radius := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans_lt hrτ
  have hphase : -((riemannianEDistOf (g p.1)
      (expMap (g p.1) p.2
        (orthonormalFrameVector b (coordinateMetricFrame g α) p (Real.sqrt τ • v)))
      p.2).toReal ^ 2) / (4 * τ) = -(‖v‖ ^ 2) / 4 := by
    rw [riemannianEDistOf_comm, T.radial_distance p (hCT hp) _ hvT,
      ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hτ0.le]
    field_simp [ne_of_gt hτ0]
  rw [normalParametrix_normalized_eq g d.coefficients d.domain d.radius N p.1 hτ0,
    hphase, ← mul_one_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(‖v‖ ^ 2) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖v‖])
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans_lt (ha p hp v hv)

/-- The actual finite parametrix has a Gaussian limit uniform over every
compact set of terminal times, all poles, and their actual metric tangent balls. -/
theorem NormalParametrixAtlas.normalized_gaussian_uniform_compact_terminal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    {S : Set ℝ} (hS : IsCompact S) (hSJ : S ⊆ J) {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ p : M, ∀ v : TangentSpace I p,
      (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          normalParametrix g d.coefficients d.domain d.radius N (T - τ)
            (T, expMap (g T) p (Real.sqrt τ • v), p)| < ε := by
  classical
  let C (i : {i // i ∈ d.indices}) :=
    S ×ˢ ((extChartAt I (d.cores i).center).symm '' (d.cores i).carrier)
  have hC (i : {i // i ∈ d.indices}) : IsCompact (C i) :=
    hS.prod ((d.cores i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (d.cores i).center).mono (d.cores i).subset_target))
  have hCT (i : {i // i ∈ d.indices}) : C i ⊆ (d.tubes i).base := by
    rintro ⟨t, p⟩ ⟨ht, x, hx, rfl⟩
    exact d.tube_base i t (hSJ ht) x (d.core_subset i hx)
  intro ε hε
  have hall := Filter.eventually_all.mpr (fun i : {i // i ∈ d.indices} =>
    d.normalized_gaussian_uniform_on_tube b g N (d.tubes i) (hC i) (hCT i) R ε hε)
  filter_upwards [hall] with τ hτ T hT p v hv
  obtain ⟨i, x, hx, he⟩ := d.cover p
  have hpC : (T, p) ∈ C i := ⟨hT, x, hx, he⟩
  have hpchart : p ∈ (chartAt H (d.cores i).center).source := by
    rw [← extChartAt_source (I := I), ← he]
    exact (extChartAt I (d.cores i).center).map_target ((d.cores i).subset_target hx)
  have ht₀ : T ∈ J₀ := d.domain_time (T, p, p) (d.diagonal T (hSJ hT) p).1
  have horth := (contMDiffOn_coordinateMetricFrame g (d.cores i).center hJ₀ hg).2
    (T, p) ⟨ht₀, hpchart⟩
  let w := orthonormalFrameCoordinates b (coordinateMetricFrame g (d.cores i).center) g (T, p) v
  have hvec : orthonormalFrameVector b (coordinateMetricFrame g (d.cores i).center) (T, p) w = v :=
    orthonormalFrameVector_coordinates b _ g (T, p) horth v
  have hsq : ‖w‖ ^ 2 = (g T).inner p v v := by
    have h := orthonormalFrameVector_inner b (coordinateMetricFrame g (d.cores i).center)
      g (T, p) horth w w
    rw [hvec, real_inner_self_eq_norm_sq] at h
    exact h.symm
  have hw : ‖w‖ ≤ R := by nlinarith [norm_nonneg w]
  have hscale : orthonormalFrameVector b (coordinateMetricFrame g (d.cores i).center)
      (T, p) (Real.sqrt τ • w) = Real.sqrt τ • v := by
    rw [← hvec]
    simp only [orthonormalFrameVector, inner_smul_right, Finset.smul_sum, smul_smul]
  have h := hτ i (T, p) hpC w hw
  rw [hsq, hscale] at h
  exact h

end HeatParametrix
