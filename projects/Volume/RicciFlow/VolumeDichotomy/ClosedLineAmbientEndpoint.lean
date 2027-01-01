/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedHeightDistance
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison

/-! # Existence of ambient endpoints for the actual signed trajectories

The unit gradient calibrates its trajectory on the open submanifold. Inclusion
in the complete metric-flow slice decreases distance. Every convergent sequence
of finite parameters therefore determines an ambient limit.
-/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Tensor.Coordinates
open TopologicalSpace Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Every integral curve of the actual unit gradient has signed height with
slope one on its entire interval, with any reference parameter in it. -/
theorem closedLine_signed_height_on_gradient_interval
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M)
    (u : M → ℝ) (hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) (unit : ∀ x, normGradSqFun g u x = 1)
    {a b c : ℝ} (hc : c ∈ Ioo a b) (γ : ℝ → M)
    (curve : IsMIntegralCurveOn γ (gradientFun g u) (Ioo a b)) :
    ∀ t ∈ Ioo a b, u (γ t) = (u (γ c) - c) + t := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => u (γ s)) 1 t := by
    have H := (curve t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)
    have diff := hasDerivAt_comp_mfderiv_along (𝓡 n) u γ t
      (hu.mdifferentiable (by simp) _) H.mdifferentiableAt
    apply diff.congr_deriv
    change mvfderiv (𝓡 n) u (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) = 1
    rw [H.mfderiv]
    change mvfderiv (𝓡 n) u (γ t) ((1 : ℝ) • gradientFun g u (γ t)) = 1
    rw [one_smul]
    exact (inner_gradientFun g u (γ t) _).symm.trans (unit (γ t))
  have line (t : ℝ) : HasDerivAt (fun s => (u (γ c) - c) + s) 1 t := (hasDerivAt_id t).const_add _
  exact fun t ht => isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z _ => (line z).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv.trans (line z).deriv.symm) hc (by simp) ht

/-- The physical earlier/later regular slice can be incomplete. The complete
ambient slice contains a limit of every signed trajectory at finite parameter. -/
theorem closedRegularSlice_signed_trajectory_ambient_endpoint
    {I : Set ℝ} (F : MetricFlow I) (t : I) {n : ℕ} (V : Opens (SliceManifold F t n))
    (u : V → ℝ) (hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) :
    let e (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    let g := (SliceManifold.metric F t n).restrictOpen V
    (∀ x, normGradSqFun g u x = 1) → ∀ (a b : ℝ) (γ : ℝ → V),
      IsMIntegralCurveOn γ (gradientFun g u) (Ioo a b) → ∀ (s : ℕ → ℝ) (T : ℝ),
        (∀ j, s j ∈ Ioo a b) → Tendsto s atTop (𝓝 T) →
        ∃ p : F.Slice t, Tendsto (e ∘ γ ∘ s) atTop (𝓝 p) := by
  intro e g unit a b γ curve s T hs cv
  have height := closedLine_signed_height_on_gradient_interval g u hu unit (hs 0) γ curve
  have bound (i j : ℕ) : dist (e (γ (s i))) (e (γ (s j))) ≤ dist (s i) (s j) := by
    have le := (SliceManifold.edist_toSlice_le_riemannianEDistOf t.2
      (γ (s i)).val (γ (s j)).val).trans (riemannianEDistOf_le_restrictOpen _ V _ _)
    have eqn := closedLine_signed_translation_distance g u hu unit curve height
      ⟨s i,hs i⟩ ⟨s j,hs j⟩
    have ext : edist (e (γ (s i))) (e (γ (s j))) ≤ edist (s i) (s j) := le.trans_eq eqn
    simpa only [edist_dist,
      ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist (s i) (s j))] using ext
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε pos
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp cv.cauchySeq ε pos
  exact ⟨k,fun i hi j hj => (bound i j).trans_lt (hk i hi j hj)⟩

end RicciFlow.VolumeDichotomy
