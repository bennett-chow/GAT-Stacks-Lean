/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.IntrinsicCurvatureConvergence
import RicciFlow.VolumeDichotomy.CenterCaptureCompact

/-! # All intrinsic curvature norms at convergent, moving center representatives -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Smooth
variable {E H P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]

/-- Smooth metric convergence on compact sets gives uniform convergence
of each intrinsic covariant curvature norm, including its varying metric. -/
theorem curvDerivNorm_tendstoUniformlyOn_of_metricCInf
    (G : ℕ → SmoothRiemannianMetric I P) (g R : SmoothRiemannianMetric I P)
    (hg : MetricCInfConvergenceOnCompacts G g R) (p : ℕ) {C : Set P} (hC : IsCompact C) :
    TendstoUniformlyOn (fun i => curvDerivNorm p (G i)) (curvDerivNorm p g) atTop C := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hc := eventually_curvDerivNorm_abs_sub_lt R (fun _ => g) (fun i _ => G i)
    (a := 0) (b := 0) le_rfl (g.contMDiff.comp contMDiff_snd).contMDiffOn (fun K hK j δ hδ =>
      ((eventually_atTop.mpr (hg K hK j δ hδ)).mono fun _ hi _ _ => hi)) hC p hε
  filter_upwards [hc] with i hi x hx
  simpa only [Real.dist_eq,abs_sub_comm] using hi 0 ⟨le_rfl,le_rfl⟩ x hx

/-- Spatial continuity of an intrinsic curvature norm of any fixed order. -/
theorem continuous_curvDerivNorm_slice (g : SmoothRiemannianMetric I P) (p : ℕ) :
    Continuous (curvDerivNorm p g) := by
  let G : ℝ → SmoothRiemannianMetric I P := fun _ => g
  have hcont := curvDerivNormSq_joint_continuousOn_of_joint_metric G
    (J := univ) (g.contMDiff.comp contMDiff_snd).contMDiffOn p
  have hs : Continuous (fun x : ℝ × P => curvDerivNormSq p g x.2) :=
    continuousOn_univ.mp (by simpa only [univ_prod_univ,G] using hcont)
  let e : P → ℝ × P := fun z => (0,z)
  have he : Continuous e := continuous_const.prodMk continuous_id
  exact (hs.comp he).sqrt

/-- The limit follows on an arbitrary subsequence, at moving points, with
no fixed-point substitution in the norm convergence theorem. -/
theorem curvDerivNorm_tendsto_moving_of_metricCInf
    (G : ℕ → SmoothRiemannianMetric I P) (g R : SmoothRiemannianMetric I P)
    (hg : MetricCInfConvergenceOnCompacts G g R) (p : ℕ) (k : ℕ → ℕ) (hk : StrictMono k)
    (z : ℕ → P) (x : P) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => curvDerivNorm p (G (k i)) (z i)) atTop (𝓝 (curvDerivNorm p g x)) := by
  let C := insert x (range z)
  have hC : IsCompact C := hz.isCompact_insert_range
  have hu := curvDerivNorm_tendstoUniformlyOn_of_metricCInf G g R hg p hC
  exact (hu.seq_tendstoUniformlyOn k hk.tendsto_atTop).tendsto_comp
    ((continuous_curvDerivNorm_slice g p).continuousWithinAt)
    (tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall
      (fun i => mem_insert_of_mem _ (mem_range_self i))⟩)

end Smooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D] [T2Space D]
private local instance : MeasurableSpace N := borel N
variable {g : SmoothRiemannianMetric (𝓡 d) D} {p : D}
  {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set D → ℝ}

/-- All curvature jet norms along the physical centers are simultaneously
represented by the corresponding norms at their actual limiting point. -/
theorem RegularSliceComparison.center_curvature_norms
    (c : RegularSliceComparison g p G ν m) {z : ℕ → N} {S : ℝ}
    (hc : c.RepresentsScalarCenter z S) :
    ∃ (x : c.domain) (k : ℕ → ℕ), StrictMono k ∧ metricScalarAt g x.val = S ∧
      ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j (G (c.seq (k i))) (z (c.seq (k i)))) atTop
        (𝓝 (curvDerivNorm j g x.val)) := by
  obtain ⟨x,y,k,hk,hy,hz,hS⟩ := hc
  refine ⟨x,k,hk,hS,?_⟩
  intro j
  have ht := curvDerivNorm_tendsto_moving_of_metricCInf _ _ _ c.metric j k hk _ x hy
  rw [curvDerivNorm_restrictOpen] at ht
  apply ht.congr'
  filter_upwards [hz] with i hi
  change curvDerivNorm j (localPullMetric _ _ _) (y (k i)) = _
  rw [curvDerivNorm_localPullMetric,hi]

end RicciFlow.VolumeDichotomy

