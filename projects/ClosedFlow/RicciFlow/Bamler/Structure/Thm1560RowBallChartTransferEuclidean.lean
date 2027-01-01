/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowBallSharpProof
import RicciFlow.Geometry.ModelChangeTransport

/-! # Chart transfer data from a Euclidean-modelled source

Generic helper for `Thm1560RowBallChartTransferStatement` (Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864). The limit slices are manifolds
modelled on `ℝ^{dim E}`, while the rows are modelled on `E`. Reading the source in the model `E`
through the linear isometry `E ≃ ℝ^{dim E}` (`LinearModelChange`) and pulling the metric back
along the identity changes neither distances nor volumes.

* `BallChartTransfer.ofEuclidean`: transfer data whose source is a manifold modelled on
  `ℝ^{dim E}` (locally `(1 + δ)`-Lipschitz maps, nesting, volume bound) give
  `BallChartTransfer` data for targets modelled on `E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Manifold RicciFlow.Geometry.ModelChange
open scoped ENNReal Topology NNReal Manifold ContDiff
universe uE uN uM

namespace RicciFlow.Geometry.CheegerGromovVolume

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ → Type uN} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace E (N k)]
  [∀ k, IsManifold 𝓘(ℝ, E) ∞ (N k)] [∀ k, T2Space (N k)] [∀ k, SigmaCompactSpace (N k)]

omit [∀ k, T2Space (N k)] [∀ k, SigmaCompactSpace (N k)] in
/-- **Transfer data from a source modelled on `ℝ^{dim E}`.** If a manifold `(M, g)` modelled on
`ℝ^{dim E}`, a compact `K ⊆ M` with `|K|_g ≤ v` and continuous maps `f k : M → N k` satisfy the
eventual local `(1 + δ)`-Lipschitz bound on `K` and eventually `B k ⊆ f k (K)`, then
`BallChartTransfer` data exist: read `M` in the model `E` along the linear isometry
`ℝ^{dim E} ≃ E` and pull `g` back along the identity, which preserves distances and volumes. -/
theorem BallChartTransfer.ofEuclidean {h : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (N k)}
    {B : ∀ k, Set (N k)} {v : ℝ≥0∞} {M : Type uM} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M]
    [IsManifold (𝓡 (Module.finrank ℝ E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 (Module.finrank ℝ E)) M) {K : Set M} (hK : IsCompact K)
    (f : ∀ k, C(M, N k))
    (hlip : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ p ∈ K, ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
      riemannianEDistOf (h k) (f k y) (f k z) ≤ ENNReal.ofReal (1 + δ) * riemannianEDistOf g y z)
    (hnest : ∀ᶠ k in atTop, B k ⊆ f k '' K)
    (hvol : letI : MeasurableSpace M := borel M
      riemannianVolumeMeasure (𝓡 (Module.finrank ℝ E)) M g K ≤ v) :
    Nonempty (BallChartTransfer.{uE, uE, uM, uN} 𝓘(ℝ, E) h B v) := by
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E := (euclideanModelEquiv E).symm
  let M' := LinearModelChange M L
  have _ : IsManifold 𝓘(ℝ, E) ∞ M' := LinearModelChange.isManifold L
  have _ : SigmaCompactSpace M' := ‹SigmaCompactSpace M›
  let Φ : M' ≃ₘ⟮𝓘(ℝ, E), 𝓡 (Module.finrank ℝ E)⟯ M := LinearModelChange.diffeomorph L
  let e : M' ≃ₜ M := LinearModelChange.homeomorph L
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) M' := Diffeomorph.pullbackMetricCross g Φ
  have hd (y z : M') : riemannianEDistOf g' y z = riemannianEDistOf g (e y) (e z) :=
    DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g Φ y z
  refine ⟨{ M := M', g := g', K := e ⁻¹' K, isCompact := e.isCompact_preimage.2 hK
            f := fun k => (f k).comp ⟨e, e.continuous⟩
            lipschitz := ?_, nest := ?_, volume_le := ?_ }⟩
  · intro δ hδ
    filter_upwards [hlip δ hδ] with k hk p hp
    obtain ⟨V, hV, hV'⟩ := hk (e p) hp
    refine ⟨e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV, fun y hy z hz => ?_⟩
    rw [hd]
    exact hV' (e y) hy (e z) hz
  · filter_upwards [hnest] with k hk x hx
    obtain ⟨y, hy, rfl⟩ := hk hx
    exact ⟨e.symm y, by simpa using hy, by simp⟩
  · let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    let _ : MeasurableSpace M' := borel M'
    have _ : BorelSpace M' := ⟨rfl⟩
    have hmeas : MeasurableSet (e ⁻¹' K) := (e.isCompact_preimage.2 hK).isClosed.measurableSet
    have hvol' := riemannianVolumeMeasure_pullback_cross g Φ
    change riemannianVolumeMeasure 𝓘(ℝ, E) M' g' (e ⁻¹' K) ≤ v
    rw [hvol', Measure.map_apply Φ.symm.continuous.measurable hmeas]
    exact hvol

end RicciFlow.Geometry.CheegerGromovVolume
