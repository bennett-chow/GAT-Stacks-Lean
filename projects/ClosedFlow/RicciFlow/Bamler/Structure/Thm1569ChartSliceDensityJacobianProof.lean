/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ChartSliceWeightsProof
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchJacobianProof
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Theorem 15.69, (Sc-i-w): (w1) the limit density and (w2) the Jacobian limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613); Bamler II
(arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`,
l.5430–5445, (a)) and Theorem 9.12(f).

Two children of `thm1569ChartSliceWeights_of_children` (`Thm1569ChartSliceWeightsProof.lean`)
are proved here:

* (w1) `thm1569ChartSliceDensityLimit : Thm1569ChartSliceDensityLimitStatement E`. On the chart
  slice `c(·, s)`, `D.densityLimit` is continuous (the locally uniform limit `D.density_tendsto`
  of the row kernels read through `ψₖ`, continuous once a compact neighbourhood lies in `U_k`;
  every chart point is in `ℛ*` by `limitRowRegularStar`). `D.density_eq` and Theorem 9.12(f)
  (`comap_kernel_eq_withDensity_regularPartHeatKernel`, with `ν^∞_s = K(x₀, 0; ·, s)` from the
  singleton slice at `0`, `probability_eq_kernel_of_subsingleton`) give two continuous densities
  of one measure against `dg_s`, so their `ofReal` agree, and `K(x₀; ·) > 0` removes `ofReal`.
* (w2) `thm1569ChartSliceJacobianTendsto : Thm1569ChartSliceJacobianTendstoStatement E`.
  `D.slice_metric` at order `0` on `{chartAt p p}` gives entrywise convergence of the Gram matrix
  of `ψₖ^* g_k`; the limit Gram matrix of `g_s` in the basis `d(c'⁻¹)(eᵢ)` is positive definite,
  so the ratio of determinants tends to `1`.

With these, `thm1569ChartSliceWeights_of_jacobianMap` closes (Sc-i-w) over (w3) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(w1) The limit density is the limit kernel on chart slices**:
`v^∞(c(p, s)) = K(x₀; c(p, s))`. See the module docstring. -/
theorem thm1569ChartSliceDensityLimit : Thm1569ChartSliceDensityLimitStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hM hS hI hIn hcompat D x₀ hx₀ c s hs hsw p
  have hR : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by
    rw [hR]
    exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ r ∈ R.times, r < t := by
    intro t ht
    rw [hR] at ht ⊢
    exact ⟨t - 1, show t - 1 ≤ 0 by linarith [show t ≤ 0 from ht], by linarith⟩
  have hsx : s < (x₀.time : ℝ) := by
    rw [hx₀]
    exact hsw.2
  have hι : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs.1⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hstar : ∀ y : c.Carrier,
      c.toSpaceTime (y, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat := fun y =>
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat
      (c.isRegularPoint (y, ⟨s, hs.1⟩) hs.2) hsw
  have hev : ∀ᶠ k in atTop, (Z (φ k)).shiftStart < s := by
    refine eventually_atTop.2 ⟨M, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (hM j).trans hsw.1
  -- continuity of `v^∞` on the chart slice
  have hc1 : Continuous fun y : c.Carrier => D.densityLimit (c.toSpaceTime (y, ⟨s, hs.1⟩)) := by
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
    refine continuous_iff_continuousAt.2 fun y₀ => ?_
    obtain ⟨B, hBc, hB⟩ := exists_compact_mem_nhds y₀
    have hLc : IsCompact ((fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs.1⟩)) '' B) :=
      hBc.image hι
    have hLs : (fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs.1⟩)) '' B ⊆
        limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨y, -, rfl⟩
      exact hstar y
    have hcB : ContinuousOn (fun y : c.Carrier => D.densityLimit (c.toSpaceTime (y, ⟨s, hs.1⟩)))
        B := by
      refine TendstoUniformlyOn.continuousOn (p := atTop)
        (F := fun k y => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T
          (D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) ((Z (φ k)).T + s)) ?_
        (Eventually.frequently ?_)
      · rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [D.density_tendsto _ hLc hLs ε hε] with k hk y hy
        rw [Real.dist_eq, abs_sub_comm]
        exact hk _ ⟨y, hy, rfl⟩
      · filter_upwards [D.exhausts _ hLc hLs, hev] with k hk hks
        rw [LimitRow.shiftStart_eq] at hks
        have hK := (Z (φ k)).heatKernel.smooth.continuous_earlier (s := (Z (φ k)).T + s)
          (t := (Z (φ k)).T) (by linarith) (by linarith [hsw.2]) le_rfl (Z (φ k)).p
        have hm : ContinuousOn (fun y : c.Carrier => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) B :=
          (D.slice_smooth c k s hs.1).continuousOn.mono fun y hy => hk ⟨y, hy, rfl⟩
        exact hK.comp_continuousOn hm
    exact hcB.continuousAt hB
  have hc2 : Continuous (thm1569ChartKernel R.flow x₀ c hs.1) :=
    (thm1569ChartKernel_contMDiff hIo hIl x₀ c hs hsx).continuous
  -- `ν^∞_s` is the kernel from the singleton slice at `0`
  obtain ⟨h0, hsub⟩ := hZ.2.2.2.2.1
  have ht0 : x₀.time = ⟨0, h0⟩ := Subtype.ext hx₀
  have hsub' : Subsingleton (R.flow.Slice x₀.time) := by
    rw [ht0]
    exact hsub
  have hprob : (R.conjugate.probability ⟨s, c.times_subset hs.1⟩ :
        Measure (R.flow.Slice ⟨s, c.times_subset hs.1⟩)) =
      R.flow.kernel ⟨s, c.times_subset hs.1⟩ x₀.time hsx.le x₀.point :=
    R.conjugate.probability_eq_kernel_of_subsingleton x₀.time x₀.point _ hsx.le
  have e1 := D.density_eq c s hs hsw
  rw [hprob] at e1
  have e2 := comap_kernel_eq_withDensity_regularPartHeatKernel hIo hIl c x₀ hs hsx
  have hEq := e1.symm.trans e2
  have : BorelSpace c.Carrier := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 c.dim) (c.metric s)
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 c.dim) (c.metric s)
  have h := ofReal_comp_eq_of_withDensity_eq hc1 hc2 hEq p
  exact eq_of_ofReal_eq_of_pos h (thm1569ChartKernel_pos R hIo hIl x₀ c hs hsx p)

variable (E) in
/-- **(w2) The Jacobian of the chart slice maps tends to `1`.** See the module docstring. -/
theorem thm1569ChartSliceJacobianTendsto : Thm1569ChartSliceJacobianTendstoStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hM hS hI hIn hcompat D c s hs hsw p
  have hc' : chartAt (EuclideanSpace ℝ (Fin c.dim)) p ∈ atlas (EuclideanSpace ℝ (Fin c.dim))
      c.Carrier := chart_mem_atlas _ p
  have hzt : chartAt (EuclideanSpace ℝ (Fin c.dim)) p p ∈
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) p).target := mem_chart_target _ p
  have hstar : ∀ z ∈ ({chartAt (EuclideanSpace ℝ (Fin c.dim)) p p} :
        Set (EuclideanSpace ℝ (Fin c.dim))),
      c.toSpaceTime ((chartAt (EuclideanSpace ℝ (Fin c.dim)) p).symm z, ⟨s, hs.1⟩) ∈
        limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro z rfl
    rw [(chartAt (EuclideanSpace ℝ (Fin c.dim)) p).left_inv (mem_chart_source _ p)]
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat
      (c.isRegularPoint (p, ⟨s, hs.1⟩) hs.2) hsw
  have hconv := tendstoUniformlyOn_of_cPConvergence (D.slice_metric c s hs.1 _ hc' _
    (singleton_subset_iff.2 hzt) isCompact_singleton hstar 0)
  have he : ∀ i : Fin c.dim, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin c.dim)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 := fun i => by
    rw [mem_closedBall_zero_iff]
    simp
  set H : Matrix (Fin c.dim) (Fin c.dim) ℝ := Matrix.of fun i j => sliceMetricCoord (c.metric s)
    (chartAt (EuclideanSpace ℝ (Fin c.dim)) p)
    (chartAt (EuclideanSpace ℝ (Fin c.dim)) p p, EuclideanSpace.single i 1,
      EuclideanSpace.single j 1) with hHdef
  set G : ℕ → Matrix (Fin c.dim) (Fin c.dim) ℝ := fun k => Matrix.of fun i j =>
    rowSliceMetricCoord ((Z (φ k)).S.base.metric ((Z (φ k)).T + s))
      (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩)))
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) p)
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) p p, EuclideanSpace.single i 1,
        EuclideanSpace.single j 1) with hGdef
  have hG : Tendsto G atTop (𝓝 H) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    exact hconv.tendsto_at ⟨rfl, he i, he j⟩
  -- the limit Gram matrix is positive definite
  have hH : 0 < H.det := by
    have hinj := pinchJac_mfderiv_chart_symm_injective hc' hzt
    have hb : LinearIndependent ℝ (fun i : Fin c.dim =>
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin c.dim))) := by
      have h := (EuclideanSpace.basisFun (Fin c.dim) ℝ).toBasis.linearIndependent
      convert h using 1
      funext i
      simp
    have hli : LinearIndependent ℝ (fun i : Fin c.dim =>
        mfderiv (𝓡 c.dim) (𝓡 c.dim) (chartAt (EuclideanSpace ℝ (Fin c.dim)) p).symm
          (chartAt (EuclideanSpace ℝ (Fin c.dim)) p p) (EuclideanSpace.single i 1)) :=
      hb.map' _ (LinearMap.ker_eq_bot.mpr hinj)
    exact (RicciFlow.Analysis.Manifold.ParamDensityTransfer.gram_posDef
      ((c.metric s).inner _) ((c.metric s).symm _) ((c.metric s).pos _) hli).det_pos
  have hdet0 : Tendsto (fun k => (G k).det) atTop (𝓝 H.det) :=
    ((Continuous.matrix_det continuous_id).tendsto H).comp hG
  have hdet := hdet0.div_const H.det
  rw [div_self hH.ne'] at hdet
  have hfin := (ENNReal.continuous_ofReal.tendsto _).comp
    ((Real.continuous_sqrt.tendsto _).comp hdet)
  rw [Real.sqrt_one, ENNReal.ofReal_one] at hfin
  exact hfin

/-- **(Sc-i-w) over (w3) alone**: `Thm1569ChartSliceWeightsStatement` from the change of
variables child, with (w1) and (w2) proved here. -/
theorem thm1569ChartSliceWeights_of_jacobianMap
    (h3 : Thm1569ChartSliceJacobianMapStatement.{u} E) :
    Thm1569ChartSliceWeightsStatement.{u} E :=
  thm1569ChartSliceWeights_of_children (thm1569ChartSliceDensityLimit E)
    (thm1569ChartSliceJacobianTendsto E) h3

end RicciFlow.Bamler.Structure
