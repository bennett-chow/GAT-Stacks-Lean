/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeAllOrderRegularization
import RicciFlow.Analysis.Sobolev.CovariantSmoothReconstruction

/-! Smooth spatial reconstruction at positive times for finite-order strong
Hodge data. Continuity holds in every integer Sobolev norm on each closed
slab separated from the initial time. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A strong Hodge solution from natural finite-order Sobolev data is
represented at every positive time by an actual smooth covariant tensor.
On each later closed slab this representative is continuous in every
Sobolev norm and agrees pointwise with the original evolution. -/
theorem IsStrongHodgeSolution.exists_smooth_positive_trace
    {g : ℝ → SmoothRiemannianMetric I M} {b : ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    {q : SmoothRiemannianMetric I M} {n : ℕ}
    {u0 : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 1 (n : ℝ)) b ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) b}
    (hp : IsStrongHodgeSolution q g n b u0 p)
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ F : ℝ → SmoothCcTensor q 0 1,
      (∀ k : ℕ, ContinuousOn (fun r => ccTensorToHs q 1 (k : ℝ) (F r)) (Icc a b)) ∧
      ∀ r ∈ Icc a b, ccTensorToHs q 1 (n : ℝ) (F r) = p.1.toFun r := by
  classical
  choose v hv hlink using fun k => hp.exists_continuous_trace_order hg hflow k ha hab
  let J (m : ℕ) := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by exact_mod_cast (show m ≤ n + m + 1 by omega) :
      (m : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ))
  let u (m : ℕ) (r : ℝ) := J m (v m r)
  have hu (m : ℕ) : ContinuousOn (u m) (Icc a b) :=
    (J m).continuous.comp_continuousOn (hv m)
  have hbase (m : ℕ) (r : ℝ) (hr : r ∈ Icc a b) :
      tensorHsInclusion (show (0 : ℝ) ≤ (m : ℝ) by positivity) (u m r) =
        tensorHsInclusion (show (0 : ℝ) ≤ (n : ℝ) by positivity) (p.1.toFun r) := by
    rw [← hlink m r hr]
    change tensorHsInclusion _ (tensorHsInclusion _ (v m r)) =
      tensorHsInclusion _ (tensorHsInclusion _ (v m r))
    rw [← tensorHsInclusion_trans_apply, ← tensorHsInclusion_trans_apply]
  have hex (r : ℝ) (hr : r ∈ Icc a b) :
      ∃ S : SmoothCcTensor q 0 1, ∀ m : ℕ, ccTensorToHs q 1 (m : ℝ) S = u m r := by
    apply exists_smooth_of_compatible_covariant_sobolev q 1 (fun m => u m r)
    intro i j hij
    apply tensorHsInclusion_injective (show (0 : ℝ) ≤ (i : ℝ) by positivity)
    rw [← tensorHsInclusion_trans_apply, hbase j r hr, hbase i r hr]
  let F : ℝ → SmoothCcTensor q 0 1 := fun r =>
    if hr : r ∈ Icc a b then (hex r hr).choose else 0
  have hF (m : ℕ) (r : ℝ) (hr : r ∈ Icc a b) :
      ccTensorToHs q 1 (m : ℝ) (F r) = u m r := by
    dsimp only [F]
    rw [dite_eq_left hr]
    exact (hex r hr).choose_spec m
  refine ⟨F, fun m => (hu m).congr (fun r hr => hF m r hr), ?_⟩
  intro r hr
  rw [hF n r hr]
  exact hlink n r hr

end RicciFlow.Analysis.Heat
