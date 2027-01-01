/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedDissipationZero
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-!
# Vanishing W-entropy and integrated dissipation along actual flows

Original-reference Nash entropy at any larger admitted scale controls W at
the smaller scale. The doubled-scale interface remains a projection. The exact
zero-endpoint dissipation identity then gives convergence
of the actual dissipation integrals, without differentiating a limit.

This supplies the two source-sequence assertions in the proof of Theorem 10.2
of Bamler I, arXiv:2008.07093v3, lines 2283–2287. Passing the tensor square to
a geometric limit remains separate. The paper's tau-weighted square is
one half of `pointedDissipation`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Regularity

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- For actual changing compact Ricci flows and the same supplied kernels,
Nash entropy tending to zero at any larger admitted scale forces W and the
full dissipation integral from zero at the smaller scale to tend to zero.
The larger scale can equal the full physical age; integrability is produced. -/
theorem tendsto_pointedWEntropy_and_integral_dissipation_zero_of_nash_at_scale
    {X : PointedRiemannianSeq.{u, uE, uH} I} [∀ i, CompactSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T δ L : ℝ}
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (hδ : 0 < δ) (hδL : δ < L) (hL : L ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-L) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    Tendsto (fun i => densityWEntropy (g i (-δ)) δ
      (fun y => K i (X.obj i).basepoint 0 y (-δ))) atTop (𝓝 0) ∧
    (∀ i, IntervalIntegrable (pointedDissipation (g i) (K i) 0 (X.obj i).basepoint)
      volume 0 δ) ∧
    Tendsto (fun i => ∫ τ in 0..δ,
      pointedDissipation (g i) (K i) 0 (X.obj i).basepoint τ) atTop (𝓝 0) := by
  have hT : 0 < T := by linarith
  let S (i : ℕ) : SolutionOn (I := I) (M := (X.obj i).M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := g i }
  have hS (i : ℕ) : IsSolutionOn (S i) :=
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  have hbound (i : ℕ) :
      |densityWEntropy (g i (-δ)) δ (fun y => K i (X.obj i).basepoint 0 y (-δ))| ≤
        -(L / (L - δ)) * pointedNashEntropy (g i) (K i) (-L) 0 (X.obj i).basepoint := by
    have h := abs_pointedWEntropy_le_neg_scale_ratio_mul_pointedNashEntropy (S i) (hS i)
      (hK i) (hflow i).metric_local_extension le_rfl (Subset.refl _) (Subset.refl _)
      hδ hδL (show L ≤ 0 - -T by simpa only [zero_sub, neg_neg] using hL)
      (X.obj i).basepoint
    simpa only [S, SolutionOn.family, zero_sub] using h
  have hW : Tendsto (fun i => densityWEntropy (g i (-δ)) δ
      (fun y => K i (X.obj i).basepoint 0 y (-δ))) atTop (𝓝 0) := by
    have hNbound : Tendsto (fun i => -(L / (L - δ)) * pointedNashEntropy (g i) (K i)
        (-L) 0 (X.obj i).basepoint) atTop (𝓝 0) := by
      simpa only [mul_zero] using hN.const_mul (-(L / (L - δ)))
    apply squeeze_zero_norm' _ hNbound
    exact Filter.Eventually.of_forall fun i => by
      simpa only [Real.norm_eq_abs] using hbound i
  have hidentity (i : ℕ) :
      IntervalIntegrable (pointedDissipation (g i) (K i) 0 (X.obj i).basepoint)
        volume 0 δ ∧
      (∫ τ in 0..δ, pointedDissipation (g i) (K i) 0 (X.obj i).basepoint τ) =
        -densityWEntropy (g i (-δ)) δ
          (fun y => K i (X.obj i).basepoint 0 y (-δ)) := by
    have h := pointedDissipation_integrable_and_integral_from_zero (S i) (hS i)
      (hK i) (hflow i).metric_local_extension le_rfl (Subset.refl _) (Subset.refl _)
      hδ (show δ ≤ 0 - -T by linarith) (X.obj i).basepoint
    simpa only [S, SolutionOn.family, zero_sub] using h
  refine ⟨hW, fun i => (hidentity i).1, ?_⟩
  have he : (fun i => ∫ τ in 0..δ,
      pointedDissipation (g i) (K i) 0 (X.obj i).basepoint τ) =
      (fun i => -densityWEntropy (g i (-δ)) δ
        (fun y => K i (X.obj i).basepoint 0 y (-δ))) :=
    funext fun i => (hidentity i).2
  rw [he]
  simpa only [neg_zero] using hW.neg


/-- Legacy doubled-scale projection with its original public contract. -/
theorem tendsto_pointedWEntropy_and_integral_dissipation_zero_of_nash
    {X : PointedRiemannianSeq.{u, uE, uH} I} [∀ i, CompactSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T L : ℝ}
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (hL : 0 < L) (h2L : 2 * L ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-(2 * L)) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    Tendsto (fun i => densityWEntropy (g i (-L)) L
      (fun y => K i (X.obj i).basepoint 0 y (-L))) atTop (𝓝 0) ∧
    (∀ i, IntervalIntegrable (pointedDissipation (g i) (K i) 0 (X.obj i).basepoint)
      volume 0 L) ∧
    Tendsto (fun i => ∫ τ in 0..L,
      pointedDissipation (g i) (K i) 0 (X.obj i).basepoint τ) atTop (𝓝 0) := by
  exact tendsto_pointedWEntropy_and_integral_dissipation_zero_of_nash_at_scale
    hflow K hK hL (show L < 2 * L by linarith) h2L hN

end RicciFlow.Bamler.Regularity
