/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry
import RicciFlow.VolumeDichotomy.TangentSliceTopology

/-! The general pointed-slice consequence of Chan--Ma--Zhang,
*Local smooth convergence of F-limit flows*, arXiv:2310.14007v1,
Theorem1.2 and Corollary1.3 (21 October2023). The inputs are genuine
noncollapsed closed-limit presentations with one uniform Nash lower bound,
and actual native F-convergence. The output is genuine pointed C∞ metric
convergence and compact-test convergence of the same distinguished kernels.
The published implication is explicit; no axiom or proof placeholder is used. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : BorelSpace P.M := ⟨rfl⟩

/-- The actual native smooth source manifolds, before choosing the CMZ
representatives of the prescribed target basepoint. -/
def realizedSliceSequence
    (F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) {s : ℝ}
    (hs : ∀ o, s ∈ (F o).times)
    (R : ∀ n, RiemannianSliceRealization (I := 𝓡 4) ((F (some n)).flow.Slice ⟨s, hs (some n)⟩)) :
    PointedRiemannianSeq (𝓡 4) where
  obj n := (R n).model

/-- Pull a compact target test through the actual pointed smooth convergence
map, extending by zero outside its genuine target. -/
def pointedPullTest
    {X : PointedRiemannianSeq.{u} (𝓡 4)} {P : PointedRiemannianManifold.{u} (𝓡 4)}
    {φ : ℕ → ℕ} (Φ : PointedRiemannianConvergenceMaps X P φ) (n : ℕ)
    (f : P.M → ℝ) (y : (X.obj (φ n)).M) : ℝ := by
  classical
  exact if y ∈ Φ.target n then f ((Φ.partialDiffeomorph n).symm y) else 0

/-- CMZ's actual pointed metric and compact kernel convergence at one strict
interior time. The source basepoints are constructed as part of the output;
no arbitrary chosen centers are assumed to carry positive kernel mass. -/
structure CMZPointedSliceComparison
    (F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) {s : ℝ}
    (hs : ∀ o, s ∈ (F o).times)
    (R : ∀ n, RiemannianSliceRealization (I := 𝓡 4) ((F (some n)).flow.Slice ⟨s, hs (some n)⟩))
    (R₀ : RiemannianSliceRealization (I := 𝓡 4) ((F none).flow.Slice ⟨s, hs none⟩)) where
  point : ∀ n, (R n).model.M
  subseq : ℕ → ℕ
  strict : StrictMono subseq
  maps : PointedRiemannianConvergenceMaps ((realizedSliceSequence F hs R).repoint point)
    R₀.model subseq
  metric : MetricConvergenceData maps
  canonical : ∀ n, metric.domain n = CanonicalMetricCompactness.canonicalSourceData maps n
  kernel_tests : ∀ f : R₀.model.M → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ y, pointedPullTest maps n f ((R (subseq n)).identify.symm y)
      ∂((F (some (subseq n))).conjugate.probability ⟨s, hs (some (subseq n))⟩ :
        Measure ((F (some (subseq n))).flow.Slice ⟨s, hs (some (subseq n))⟩))) atTop
      (𝓝 (∫ y, f (R₀.identify.symm y)
        ∂((F none).conjugate.probability ⟨s, hs none⟩ :
          Measure ((F none).flow.Slice ⟨s, hs none⟩))))

/-- The precisely named remaining CMZ implication, formulated for any genuine
uniformly noncollapsed closed-limit sequence, not a project-specific tangent
or smooth factor. Endpoint0 is excluded as in the published theorem. -/
def CMZPointedSliceComparisonStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N] : Prop :=
  Module.finrank ℝ E = 4 → ∀ (F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : Correspondence.{u,u} (fun o => (F o).flow) (Iic 0)) (J : Set ℝ),
    ConvergesWithinOnCompacts F C J →
    (∃ L : ℝ, ∀ᶠ n in atTop,
      Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl (0 : ℝ))
        L (F (some n)))) →
    (∃ L : ℝ, Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl (0 : ℝ)) L (F none))) →
    ∀ {s : ℝ}, s < 0 → ∀ hs : ∀ o, s ∈ (F o).times,
    (∀ x : (F none).flow.Slice ⟨s, hs none⟩, (F none).flow.IsRegularPoint ⟨⟨s, hs none⟩,x⟩) →
    ∀ (R : ∀ n, RiemannianSliceRealization (I := 𝓡 4)
      ((F (some n)).flow.Slice ⟨s, hs (some n)⟩))
      (R₀ : RiemannianSliceRealization (I := 𝓡 4) ((F none).flow.Slice ⟨s, hs none⟩)),
      Nonempty (CMZPointedSliceComparison F hs R R₀)

end RicciFlow.VolumeDichotomy
