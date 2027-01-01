/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonTensorPullback
import RicciFlow.Bamler.MetricFlow.SliceMetric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict

/-! # The native soliton tensor at points covered by a comparison chart -/
noncomputable section
open Set Function TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy

/-- A chart equation on the actual open domain gives the native tensor identity
at its image, for the same potential and coefficient. -/
theorem nativeSlice_soliton_equation_at_chart_image {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) {t : ℝ} {n : ℕ} (ht : t ∈ φ.openTimes) (hd : φ.dim = n)
    (f : C^∞⟮𝓡 n, SliceManifold F t n; ℝ⟯) (W : Opens φ.Carrier)
    [SigmaCompactSpace W] [SigmaCompactSpace (SliceManifold F t n)] (x : W) (a : ℝ) :
    let e (y : W) := φ.toSliceManifold ht hd y.val
    let g := SliceManifold.metric F t n
    let m := (φ.metric t).restrictOpen W
    metricRicciAt m x + hessTensorAt m (f ∘ e) x = a • metricTensor0S m x →
      metricRicciAt g (e x) + hessTensorAt g f (e x) = a • metricTensor0S g (e x) := by
  intro e g m chartEq
  let inc := (Subtype.val : W → φ.Carrier)
  let emb := φ.toSliceManifold ht hd
  let hw := isLocalDiffeomorph_subtype_val (I := 𝓡 φ.dim) W
  let he := φ.isLocalDiffeomorph_toSliceManifold ht hd
  let hcomp := isLocalDiffeomorph_comp he hw
  have pull : localPullMetric g e hcomp = m := by
    change localPullMetric g (emb ∘ inc) hcomp = _
    rw [← localPullMetric_comp g emb inc he hw hcomp, φ.localPullMetric_sliceMetric ht hd,
      localPullMetric_subtype_val]
  have same := closedTangent_soliton_tensor_norm_localPull g e hcomp f x a
  dsimp only at same
  rw [pull, chartEq, sub_self] at same
  apply sub_eq_zero.mp
  apply (normSq0S_eq_zero_iff g (e x) 2 _).mp
  exact same.symm.trans ((normSq0S_eq_zero_iff m x 2 0).mpr rfl)

end RicciFlow.VolumeDichotomy
