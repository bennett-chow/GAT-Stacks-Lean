/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.NativeProductFactorFlow

/-! # Native Ricci flow of a fixed product factor on the whole open past -/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- A genuine fixed global product on an ordinary open past is itself a native
Ricci flow there, by actual closed windows around every compact slab and time. -/
theorem native_isRicciFlowOn_factor_of_global_product_on_past
    {τ : ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Iio τ))
    (q : ℝ → SmoothRiemannianMetric J N)
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (hprod : ∀ r < τ, Diffeomorph.pullbackMetricCross (g r) Φ =
      (q r).prod (euclideanMetric (E := ℝ))) :
    RicciFlow.Geometry.IsRicciFlowOn q (Iio τ) := by
  have hclosed (a d : ℝ) (had : a < d) (hd : d < τ) :
      RicciFlow.Geometry.IsRicciFlowOn q (Icc a d) := by
    have hsub : Icc a d ⊆ Iio τ := fun r hr => lt_of_le_of_lt hr.2 hd
    exact native_isRicciFlowOn_factor_of_global_product had g (hg.mono hsub) q Φ
      (fun r hr => hprod r (hsub hr))
  refine ⟨?_, ?_⟩
  · intro c hc d hd hcd
    have hcτ : c < τ := hc
    have hdτ : d < τ := hd
    let a := c-1
    let b := (d+τ)/2
    have hab : a < b := by dsimp [a, b]; linarith
    have hb : b < τ := by dsimp [b]; linarith
    have hcm : c ∈ Icc a b := by dsimp [a, b]; constructor <;> linarith
    have hdm : d ∈ Icc a b := by dsimp [a, b]; constructor <;> linarith
    exact (hclosed a b hab hb).locallySmooth c hcm d hdm hcd
  · intro t ht x v w
    have htτ : t < τ := ht
    let a := t-1
    let b := (t+τ)/2
    have hat : a < t := by dsimp [a]; linarith
    have htb : t < b := by dsimp [b]; linarith
    have hb : b < τ := by dsimp [b]; linarith
    have he := (hclosed a b (hat.trans htb) hb).equation t ⟨hat.le, htb.le⟩ x v w
    exact (he.hasDerivAt (Icc_mem_nhds hat htb)).hasDerivWithinAt
end RicciFlow.VolumeDichotomy
