/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SelectedNash
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-!
# Original entropy convergence at transport-selected and rescaled poles

The original entropy lower bound at time one propagates to transport-selected
points in changing compact flows. The quantitative comparison error tends to
zero, while the actual entropy sign supplies the other side of the squeeze.
Exact parabolic scaling then gives entropy convergence at every fixed positive
normalized scale. No uniform small-time limit over changing flows is used.

This is a source-sequence step in Bamler I, arXiv:2008.07093v3, Theorem 10.2.
Point selection, curvature-radius normalization and geometric extraction are
separate dependencies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Almost zero original entropy persists at actual transport-selected
points and all eventually admitted smaller positive scales. The manifolds,
flows, poles and scales may vary. Only eventual selection and scale admission
are needed, so an arbitrary finite prefix is harmless. -/
theorem tendsto_pointedNashEntropy_selected
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (0 : ℝ) 1))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) 0 1 (K i))
    (x : ∀ i, (X.obj i).M) (q : ∀ i, SlabPoint (X.obj i).M 0 1)
    {δ ε σ : ℕ → ℝ} (hδnonneg : ∀ᶠ i in atTop, 0 ≤ δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hq : ∀ᶠ i in atTop, q i ∈ transportBackwardBall (g i) (K i) (hK i)
      (x i, ⟨1, by norm_num, le_rfl⟩) (δ i))
    (hN : ∀ᶠ i in atTop, -ε i ≤ pointedNashEntropy (g i) (K i) 0 1 (x i))
    (hσ : ∀ᶠ i in atTop, 0 < σ i ∧ σ i ≤ (q i).2.1 - 1 / 2) :
    Tendsto (fun i => pointedNashEntropy (g i) (K i)
      ((q i).2.1 - σ i) (q i).2.1 (q i).1) atTop (𝓝 0) := by
  let n : ℝ := Module.finrank ℝ E
  let S (i : ℕ) : SolutionOn (I := I) (M := (X.obj i).M)
      (RealTimeInterval.closed 0 1 (by norm_num)) := { base.metric := g i }
  have hS (i : ℕ) : IsSolutionOn (S i) :=
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
  have hsmall : ∀ᶠ i in atTop, δ i ≤ 1 / 2 :=
    (hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hi => hi.le
  have hbound : ∀ᶠ i in atTop,
      ‖pointedNashEntropy (g i) (K i) ((q i).2.1 - σ i) (q i).2.1 (q i).1‖ ≤
        ε i + Real.sqrt (3 * n) * δ i + 2 * n * (δ i) ^ 2 := by
    filter_upwards [hδnonneg, hsmall, hq, hN, hσ] with i hd hs hqi hNi hsi
    have hlo := pointedNashEntropy_lower_on_transportBackwardBall (S i) (hS i)
      (hK i) (hflow i).metric_local_extension (Subset.refl _) (Subset.refl _)
      (x i) hd hs (q i) hqi hsi.1 hsi.2
    have hsign := pointedNashEntropy_nonpos (S i) (hS i) (hK i)
      (hflow i).metric_local_extension (q i).2.2.2
      (fun t ht => show t ∈ Ioo (0 : ℝ) 1 from
        ⟨ht.1, ht.2.trans_le (q i).2.2.2⟩)
      (fun t ht => show t ∈ Icc (0 : ℝ) 1 from
        ⟨ht.1, ht.2.trans (q i).2.2.2⟩)
      (show σ i ∈ Ioc 0 ((q i).2.1 - 0) from ⟨hsi.1, by linarith [hsi.2]⟩)
      (q i).1
    change pointedNashEntropy (g i) (K i) 0 1 (x i) -
      Real.sqrt (3 * n) * δ i - 2 * n * (δ i) ^ 2 ≤
      pointedNashEntropy (g i) (K i) ((q i).2.1 - σ i) (q i).2.1 (q i).1 at hlo
    change pointedNashEntropy (g i) (K i)
      ((q i).2.1 - σ i) (q i).2.1 (q i).1 ≤ 0 at hsign
    rw [Real.norm_eq_abs, abs_of_nonpos hsign]
    linarith
  have herr : Tendsto (fun i =>
      ε i + Real.sqrt (3 * n) * δ i + 2 * n * (δ i) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hε.add (hδ.const_mul (Real.sqrt (3 * n)))).add
        ((hδ.pow 2).const_mul (2 * n))
  exact squeeze_zero_norm' hbound herr

/-- At every fixed positive normalized scale, the actual rescaled kernels
at transport-selected points have original Nash entropy tending to zero.
Admission of the unscaled scale `U * r_i^2` is produced from selection,
`δ_i -> 0` and `r_i -> 0`; it is not an additional premise. -/
theorem tendsto_pointedNashEntropy_rescaled_selected
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (0 : ℝ) 1))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) 0 1 (K i))
    (x : ∀ i, (X.obj i).M) (q : ∀ i, SlabPoint (X.obj i).M 0 1)
    {δ ε r : ℕ → ℝ} (hδnonneg : ∀ᶠ i in atTop, 0 ≤ δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hq : ∀ᶠ i in atTop, q i ∈ transportBackwardBall (g i) (K i) (hK i)
      (x i, ⟨1, by norm_num, le_rfl⟩) (δ i))
    (hN : ∀ᶠ i in atTop, -ε i ≤ pointedNashEntropy (g i) (K i) 0 1 (x i))
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r atTop (𝓝 0))
    {U : ℝ} (hU : 0 < U) :
    Tendsto (fun i => pointedNashEntropy
      (rescaledMetricFamily (g i) ((r i ^ 2)⁻¹)
        (inv_pos.mpr (sq_pos_of_pos (hrpos i))) (q i).2.1)
      (rescaledKernel (Module.finrank ℝ E) (K i) ((r i ^ 2)⁻¹) (q i).2.1)
      (-U) 0 (q i).1) atTop (𝓝 0) := by
  have hsmall : ∀ᶠ i in atTop, δ i ≤ 1 / 2 :=
    (hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hi => hi.le
  have hσzero : Tendsto (fun i => U * r i ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (hr.pow 2).const_mul U
  have hσsmall : ∀ᶠ i in atTop, U * r i ^ 2 ≤ 1 / 4 :=
    (hσzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
      fun _ hi => hi.le
  have hadmit : ∀ᶠ i in atTop,
      0 < U * r i ^ 2 ∧ U * r i ^ 2 ≤ (q i).2.1 - 1 / 2 := by
    filter_upwards [hδnonneg, hsmall, hq, hσsmall] with i hd hs hqi hsi
    rcases hqi with ⟨_, _, htime, _, _⟩
    change 1 - (δ i) ^ 2 ≤ (q i).2.1 at htime
    refine ⟨mul_pos hU (sq_pos_of_pos (hrpos i)), ?_⟩
    have hd2 : (δ i) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hsel := tendsto_pointedNashEntropy_selected hflow K hK x q
    hδnonneg hδ hε hq hN hadmit
  apply hsel.congr'
  filter_upwards [hadmit] with i hi
  have hc : 0 < (r i ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hrpos i))
  have he := pointedNashEntropy_parabolic_rescale (hK i)
    (show 0 ≤ (q i).2.1 - U * r i ^ 2 by linarith [hi.2])
    (show (q i).2.1 - U * r i ^ 2 < (q i).2.1 by linarith [hi.1])
    (q i).2.2.2 ((r i ^ 2)⁻¹) hc (q i).2.1 (q i).1
  have ht : (r i ^ 2)⁻¹ * ((q i).2.1 - U * r i ^ 2 - (q i).2.1) = -U := by
    calc
      _ = -(U * ((r i ^ 2)⁻¹ * r i ^ 2)) := by ring
      _ = -U := by rw [inv_mul_cancel₀ (sq_pos_of_pos (hrpos i)).ne', mul_one]
  simpa only [ht, sub_self, mul_zero] using he.symm

end RicciFlow.Bamler.Entropy
