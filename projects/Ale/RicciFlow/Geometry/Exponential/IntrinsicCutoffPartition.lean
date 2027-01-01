/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicCutoffWeights

/-! # Local smooth partitions from actual intrinsic exponential fibers

Compact inverse-branch existence supplies the actual finite family. The
weights retain the literal global fiber-sum denominator and satisfy the
collapse-independent total derivative estimate in metric coordinates.
-/

noncomputable section
open Bundle Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Near each base point, actual smooth disjoint inverse branches produce a
nonnegative partition of unity with the literal cutoff fiber-sum denominator.
The total differential is bounded independently of the number of sheets. -/
theorem exists_intrinsicFramedExp_cutoff_partition [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : M) {ρ L R : ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ) (hscale : 4 * L ≤ ρ) (hρR : ρ + L < R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖^2)
    (q : M) :
    ∃ (s : Finset (Metric.ball (0 : E) R)) (W : Set M)
      (e : Metric.ball (0 : E) R → OpenPartialHomeomorph (Metric.ball (0 : E) R) M),
      IsOpen W ∧ q ∈ W ∧
      (∀ x ∈ s, (fun z : Metric.ball (0 : E) R => intrinsicFramedExp g hEnorm p z) =
        e x ∧ W ⊆ (e x).target ∧
        ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => ((e x).symm y : E)) W) ∧
      (s : Set (Metric.ball (0 : E) R)).PairwiseDisjoint (fun x => (e x).source) ∧
      (∀ z : Metric.ball (0 : E) R, Real.radialSmoothCutoff ρ (z : E) ≠ 0 →
        intrinsicFramedExp g hEnorm p z ∈ W → ∃ x ∈ s, z ∈ (e x).source) ∧
      (∀ i : s, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y =>
        Real.radialSmoothCutoff ρ ((e i).symm y : E) /
          fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) y) W) ∧
      ∀ y ∈ W,
        (∀ i : s, 0 ≤ Real.radialSmoothCutoff ρ ((e i).symm y : E) /
          fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) y) ∧
        (∑ i : s, Real.radialSmoothCutoff ρ ((e i).symm y : E) /
          fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) y) = 1 ∧
        ∀ T : V →L[ℝ] TangentSpace I y,
          (∀ v : V, g.inner y (T v) (T v) ≤ ‖v‖^2) →
          (∑ i : s, ‖(mvfderiv I (fun z =>
            Real.radialSmoothCutoff ρ ((e i).symm z : E) /
              fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) z) y).comp T‖) ≤
            4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ)^Module.finrank ℝ E / ρ := by
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  let F := intrinsicFramedExp g hEnorm p
  let w : E → ℝ := Real.radialSmoothCutoff ρ
  let U : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let fr : U → M := fun z => F z
  let wr : U → ℝ := fun z => w z
  obtain ⟨hw, hws⟩ := Real.hasCompactSupport_radialSmoothCutoff (E := E) hρ
  have hwU : tsupport w ⊆ U := hws.trans (Metric.ball_subset_ball (by linarith))
  have hwr := hw.comp_subtype_val_of_tsupport_subset hwU
  have hwrSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ wr :=
    (Real.contDiff_radialSmoothCutoff ρ).contMDiff.comp contMDiff_subtype_val
  have hfU := isLocalDiffeomorph_restrict_open U hloc
  obtain ⟨s, W, e, hW, hq, he, hd, hc⟩ :=
    hfU.exists_finite_inverseBranches_near_compact hwr.isCompact q
  have hcapture : ∀ z ∈ support wr, fr z ∈ W → ∃ x ∈ s, z ∈ (e x).source :=
    fun z hz hzy => hc z (subset_tsupport wr hz) hzy
  have hsumeq : fiberSum fr wr = fiberSum F w := funext fun y =>
    fiberSum_restrict_eq F (U := (U : Set E)) ((subset_tsupport w).trans hwU) y
  have hden := (contMDiff_one_le_intrinsicFramedExp_cutoff_fiberSum
    g hEnorm p hL hρ hscale hρR hdiam hloc).2
  have hpos (y : M) : 0 < fiberSum F w y := zero_lt_one.trans_le (hden y)
  have hamb (x : U) (hx : x ∈ s) :
      ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => ((e x).symm y : E)) W :=
    contMDiff_subtype_val.comp_contMDiffOn (he x hx).2.2
  refine ⟨s, W, e, hW, hq,
    fun x hx => ⟨(he x hx).1, (he x hx).2.1, hamb x hx⟩,
    hd, hcapture, ?_, ?_⟩
  · intro i
    have hn := hfU.contMDiffOn_normalized_inverseBranch_weight hwrSmooth hwr
      (e i) (he i i.property).1
    have hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun y => wr ((e i).symm y) / fiberSum fr wr y) W := hn.mono (fun y hy => by
          refine ⟨(he i i.property).2.1 hy, ?_⟩
          rw [hsumeq]
          exact (hpos y).ne')
    rw [hsumeq] at hh
    exact hh
  · intro y hy
    refine ⟨fun i => div_nonneg (Real.radialSmoothCutoff_mem_Icc ρ _).1 (hpos y).le, ?_, ?_⟩
    · have hh := IsLocalHomeomorph.sum_normalized_inverseBranch_weights s e
        (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hd hcapture hy
        (show fiberSum fr wr y ≠ 0 by rw [hsumeq]; exact (hpos y).ne')
      rw [hsumeq] at hh
      exact (Finset.sum_attach s (fun x => wr ((e x).symm y) / fiberSum F w y)).trans hh
    · intro T hT
      exact sum_norm_mvfderiv_intrinsicFramedExp_cutoff_weights_le
        g hEnorm G p hL hρ hscale hρR hdiam hloc hmetric hcomp s e hW
        (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hd hcapture hy
        (fun i => ((hamb i i.property).contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp))
        T hT

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
