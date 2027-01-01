/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedHeatSliceConvergence
import RicciFlow.VolumeDichotomy.ClosedSplittingDefectMetricJets

/-! # Intrinsic splitting defects of the extracted signed caloric limit -/
noncomputable section
open Set Filter TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
/-- Smooth chart convergence of the signed scalar and spatial convergence of the
Ricci metrics give both intrinsic defects at each physical point. The same
subsequence gives the two limits. -/
theorem closedLine_intrinsic_defects_of_smooth_signed_limit
    (W : Opens M) [SigmaCompactSpace W] {l h : ℝ} (hl : l < h)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := W) (RealTimeInterval.closed l h hl.le))
    (hS : IsSolutionOn S) (R : SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (hm : ∀ C : Set W, IsCompact C → ∀ k : ℕ, ∀ η > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc l h, metricDerivNormSupOn C k (g n t) (S.base.metric t) R < η)
    (F : ℕ → ℝ × M → ℝ) (u : ℝ × M → ℝ)
    (hF : ∀ n, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (F n) (Ioo l h ×ˢ (W : Set M)))
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ u (Ioo l h ×ˢ (W : Set M)))
    (hj : ∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ).prod 𝓘(ℝ, E))
        ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo l h ×ˢ (W : Set M)))
          (fun n z => F n (c.symm z)) (fun z => u (c.symm z)))
    {t : ℝ} (ht : t ∈ Ioo l h) (p : W) :
    let f (n : ℕ) (x : W) := F n (t, x.val)
    let v (x : W) := u (t, x.val)
    Tendsto (fun n => |normGradSqFun (g n t) (f n) p - 1|) atTop
        (𝓝 |normGradSqFun (S.base.metric t) v p - 1|) ∧
      Tendsto (fun n => normSq0S (g n t) p 2 (hessTensorAt (g n t) (f n) p))
        atTop (𝓝 (normSq0S (S.base.metric t) p 2 (hessTensorAt (S.base.metric t) v p))) := by
  intro f v
  have slice (U : ℝ × M → ℝ) (hU : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ U
      (Ioo l h ×ˢ (W : Set M))) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : W => U (t,x.val)) :=
    contMDiffOn_univ.mp (hU.comp (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn
      (fun x _ => ⟨ht, x.property⟩))
  have hf (n : ℕ) := slice _ (hF n)
  have hv := slice _ hu
  have H := closedLine_spatial_chart_of_joint_heat_limit W isOpen_Ioo F u hF hu hj ht p
  let V := (extChartAt 𝓘(ℝ, E) p).target
  have hV : IsOpen V := isOpen_extChartAt_target p
  let ξ := extChartAt 𝓘(ℝ, E) p p
  have hξ : ξ ∈ V := (extChartAt 𝓘(ℝ, E) p).map_source (mem_extChartAt_source p)
  let a n := scalarOnE (I := 𝓘(ℝ, E)) p (f n)
  let b := scalarOnE (I := 𝓘(ℝ, E)) p v
  have ha (n : ℕ) : ContDiffOn ℝ ∞ (a n) V := scalarOnE_contDiffOn p (hf n)
  have hb : ContDiffOn ℝ ∞ b V := scalarOnE_contDiffOn p hv
  have jet (k : ℕ) (e : Fin k → E) :
      Tendsto (fun n => iteratedFDeriv ℝ k (a n) ξ e) atTop (𝓝 (iteratedFDeriv ℝ k b ξ e)) := by
    have h := H.tendstoUniformlyOn_iteratedFDeriv hV (isCompact_singleton (x := ξ))
      (singleton_subset_iff.mpr hξ) ha hb k
    exact (continuous_eval_const e).continuousAt.tendsto.comp (h.tendsto_at (mem_singleton ξ))
  apply closedLine_defects_on_metric_slab hl g S hS R hm ht p f v (Eventually.of_forall hf) hv
  · intro i
    simpa only [partialDeriv, a, b, ξ, iteratedFDeriv_one_apply, Matrix.cons_val_zero] using
      jet 1 ![chartModelBasis E i]
  · intro i j
    let ei := chartModelBasis E i
    let ej := chartModelBasis E j
    have second (q : E → ℝ) (hq : ContDiffOn ℝ ∞ q V) :
        iteratedFDeriv ℝ 2 q ξ ![ei,ej] = fderiv ℝ (fun y => fderiv ℝ q y ej) ξ ei := by
      have hd := ((hq.contDiffAt (hV.mem_nhds hξ)).fderiv_right (m := ∞) le_rfl).differentiableAt
        (by simp)
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
      simp [ContinuousLinearMap.flip_apply]
    have H2 := jet 2 ![ei,ej]
    simp_rw [second _ (ha _), second _ hb] at H2
    exact H2

end RicciFlow.VolumeDichotomy
