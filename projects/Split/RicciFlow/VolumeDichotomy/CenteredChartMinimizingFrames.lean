/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarChartSectionalLimit
import RicciFlow.VolumeDichotomy.SectionalEvolutionFrameCharts

/-! # Transport of a prescribed minimizing frame to the common flow chart -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- Pull back the given basis, retaining its horizontal matrix entry by entry.
The basepoint equality transports the whole tangent-space basis. -/
theorem exists_pullback_of_scalarSectionalFrame
    (p : ScalarSectionalFrame g f) (ψ : N → M)
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ) (y : N) (hy : ψ y = p.center) :
    let G := localPullMetric (scaleMetric _ p.scalar_pos g) ψ hψ
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) y),
      (∀ i j, G.inner y (b i) (b j) = if i = j then 1 else 0) ∧
      b 0 = potentialUnitNormal G (localPullPotential f ψ hψ) y ∧
      pointwiseHorizontalHodgeMatrix G y (fun i => b i.succ) = p.matrix := by
  rcases p with ⟨x, hx, B, horth, hnormal⟩
  change ψ y = x at hy
  subst x
  let L := hψ.mfderivToContinuousLinearEquiv (by simp) y
  let b := B.map L.symm.toLinearEquiv
  have he (i : Fin 4) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ y (b i) = B i :=
    L.apply_symm_apply (B i)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i j
    rw [localPullMetric_inner, he, he, horth]
  · apply L.injective
    exact (he 0).trans (hnormal.trans (potentialUnitNormal_localPull_pushforward _ f ψ hψ y).symm)
  · rw [pointwiseHorizontalHodgeMatrix_localPullMetric]
    simp only [he, ScalarSectionalFrame.matrix]

variable [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]

omit [T2Space N] in
/-- At time zero the centered potential differs from the original pullback by
a positive affine transformation. The gradient directions therefore agree. -/
theorem centeredPotential_zero_pull_normal
    (hn : normalizedGradientRicciSoliton g f) {Q F : ℝ} (hQ : 0 < Q) (hF : 0 < F)
    (ψ : N → M) (hψ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) (y : N) :
    potentialUnitNormal G (localPullPotential (localSignCenteredPotential hn Q F 0) ψ hψ) y =
      potentialUnitNormal G (localPullPotential f ψ hψ) y := by
  unfold localSignCenteredPotential
  rw [zero_div, canonicalPotential_zero, sub_zero]
  exact potentialUnitNormal_positive_affine G (localPullPotential f ψ hψ)
    (div_pos hQ (Real.sqrt_pos.mpr (mul_pos hQ hF))) _ y

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The prescribed sequence attaining the minimum retains its limiting matrix
in the local Hamilton compactness chart, even after any further extraction. -/
theorem centeredChart_preserves_minimizing_frames
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : Tendsto (fun n => (p n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (p n).center) atTop atTop) {a t r R : ℝ} {hat : a ≤ t}
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (p n).scalar_pos)
      (fun n => (p n).center) a t hat r R) :
    let y := c.domain.basepoint
    let Q := fun n => metricScalarAt g (p (c.seq n)).center
    let G := fun n => localPullMetric (localSignScaledMetric hn (Q n) (p (c.seq n)).scalar_pos 0)
      (c.chartMap n) (c.localDiffeo n)
    let U := fun n => localPullPotential
      (localSignCenteredPotential hn (Q n) (f (p (c.seq n)).center) 0) (c.chartMap n)
      (c.localDiffeo n)
    ∃ b : ℕ → Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) y),
      (∀ n i j, (G n).inner y (b n i) (b n j) = if i = j then 1 else 0) ∧
      (∀ᶠ n in atTop, b n 0 = potentialUnitNormal (G n) (U n) y) ∧
      Tendsto (fun n => pointwiseHorizontalHodgeMatrix (G n) y (fun i => b n i.succ))
        atTop (𝓝 D) := by
  intro y Q G U
  choose b hb hnormal hmat using fun n => exists_pullback_of_scalarSectionalFrame
    (p (c.seq n)) (c.chartMap n) (c.localDiffeo n) y (c.center_eq n)
  have heq (n : ℕ) : G n = localPullMetric (scaleMetric _ (p (c.seq n)).scalar_pos g)
      (c.chartMap n) (c.localDiffeo n) := by
    simp only [G, Q, localSignScaledMetric, zero_div, scalarCanonicalMetric,
      canonicalMetricFamily_zero]
  refine ⟨b, fun n => heq n ▸ hb n, ?_, ?_⟩
  · filter_upwards [(hf.comp c.seq_strict.tendsto_atTop).eventually_gt_atTop 0] with n hF
    rw [show potentialUnitNormal (G n) (U n) y =
      potentialUnitNormal (G n) (localPullPotential f (c.chartMap n) (c.localDiffeo n)) y from
      centeredPotential_zero_pull_normal hn (p (c.seq n)).scalar_pos hF _ _ _ _, heq]
    exact hnormal n
  · exact (hD.comp c.seq_strict.tendsto_atTop).congr
      (fun n => (heq n ▸ hmat n).symm)

end RicciFlow.VolumeDichotomy
