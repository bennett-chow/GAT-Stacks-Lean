/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastChartSliceFlowGenProof
import RicciFlow.Bamler.Structure.ParametricLinearFieldFlowEuclidProof
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBound
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient

/-! # (F2): the chart slice gradients are jointly `C¹` in coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

`pastChartSliceGradientChartC1Gen'` proves the frozen child (F2)
`PastChartSliceGradientChartC1StatementGen'` (`PastChartSliceFlowGenProof.lean:111`, job J121).

*Proof.* Choose `lo < τ₀ < hi` with `[lo, hi]` inside the open times
`interior c.times ∩ (-∞, -1/2)`. By the `HasDerivAt … 0` clause of `PastChartIdentitiesGen'`
and the mean value theorem on `(lo, hi)`, `y∞ₐ ∘ c_τ = y∞ₐ ∘ c_{τ₀} =: f₀` for `τ ∈ (lo, hi)`;
`f₀` is smooth (third clause). The chart metric is smooth on the slab `[lo, hi]`
(`RegularChart.metricFamilySmoothOn_of_mem`), so DifferentialGeometry's
`gradient_joint_contMDiffOn` makes `(τ, p) ↦ ∇^{g_τ} f₀(p)` a jointly smooth section of the
tangent bundle on `(lo, hi) × M`. Its fibre part in the trivialization at `b₀` is the
`tangentCoordChange` representation; composing with `(τ, x) ↦ (τ, χ⁻¹ x)` gives the claim.

With J147's `parametricLinearFieldFlow` this closes (b-i-1-Gen) `pastChartSliceFlowGen'`, and
(S3′-b-Gen) / (S3′-b) at `n = 4` rest on (b-i-2-Gen) `PastSliceActionChartCurveStatementGen'`
alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Manifold Bundle
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.Geometry.Curvature (MetricFamilySmoothOn RealTimeInterval)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

/-- **(F2) proved: the chart slice gradients are jointly `C¹` in coordinates** (Bamler III
Theorem 15.50, line 5343; line 7131). -/
theorem pastChartSliceGradientChartC1Gen' : PastChartSliceGradientChartC1StatementGen'.{u} := by
  intro k R H hconc htimes yinf hids c τ₀ hτ₀ hlt b₀ a
  set J₀ : Set ℝ := interior c.times ∩ Iio (-1 / 2) with hJ₀def
  have hJ₀ : IsOpen J₀ := isOpen_interior.inter isOpen_Iio
  have hnhds : 𝓝[R.times] τ₀ = 𝓝 τ₀ := by
    rw [htimes]
    exact nhdsWithin_eq_nhds.2 (Iic_mem_nhds (by linarith))
  have hτJ₀ : τ₀ ∈ J₀ := by
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, hlt⟩
    rw [← hnhds]
    exact hτ₀.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ₀ τ₀ hτJ₀
  set lo : ℝ := τ₀ - ε / 2 with hlo
  set hi : ℝ := τ₀ + ε / 2 with hhi
  have hIcc : Icc lo hi ⊆ J₀ := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2])
  have hlohi : lo ≤ hi := by linarith
  have hloT : lo ∈ c.times := interior_subset (hIcc ⟨le_rfl, hlohi⟩).1
  have hhiT : hi ∈ c.times := interior_subset (hIcc ⟨hlohi, le_rfl⟩).1
  have hsm : MetricFamilySmoothOn (RealTimeInterval.closed lo hi hlohi) c.metric :=
    c.metricFamilySmoothOn_of_mem hloT hhiT lo hi hlohi le_rfl le_rfl
  have hτ₀T : τ₀ ∈ c.times := hτ₀.1
  set f₀ : c.Carrier → ℝ := fun q => yinf a (c.toSpaceTime (q, ⟨τ₀, hτ₀T⟩)) with hf₀def
  have hf₀ : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ f₀ := hids.2.2 c τ₀ hτ₀T hlt a
  -- (a) time independence of `y∞ₐ ∘ c_τ` on `(lo, hi)`
  have hIoo : Ioo lo hi ⊆ J₀ := Ioo_subset_Icc_self.trans hIcc
  have hτ₀Ioo : τ₀ ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  have hconst : ∀ (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ Ioo lo hi →
      (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ⟩))) = f₀ := by
    intro τ hτ hτI
    funext p
    have hd : ∀ s ∈ Ioo lo hi, HasDerivAt (fun σ => c.chartValue (yinf a) σ p) 0 s :=
      fun s hs => hids.2.1 c s (hIoo hs).1 (hIoo hs).2 p a
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) hτI hτ₀Ioo
    rwa [c.chartValue_of_mem (yinf a) hτ p, c.chartValue_of_mem (yinf a) hτ₀T p] at h
  -- (b) joint smoothness of the gradient section of the tangent bundle
  have hfj : ContMDiffOn (𝓘(ℝ).prod (𝓡 c.dim)) 𝓘(ℝ) ∞ (fun p : ℝ × c.Carrier => f₀ p.2)
      ((RealTimeInterval.closed lo hi hlohi).regular ×ˢ (univ : Set c.Carrier)) :=
    (hf₀.comp contMDiff_snd).contMDiffOn
  have hjoint := hsm.gradient_joint_contMDiffOn hfj
  have hAt := hjoint.contMDiffAt (x := (τ₀, b₀))
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hτ₀Ioo, mem_univ _⟩)
  have h2 := (contMDiffAt_totalSpace.1 hAt).2
  have hχ : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ (extChartAt (𝓡 c.dim) b₀).symm
      (extChartAt (𝓡 c.dim) b₀ b₀) :=
    (contMDiffOn_extChartAt_symm b₀).contMDiffAt (extChartAt_target_mem_nhds b₀)
  have hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)))
      (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, (extChartAt (𝓡 c.dim) b₀).symm q.2))
      (τ₀, extChartAt (𝓡 c.dim) b₀ b₀) :=
    contMDiffAt_fst.prodMk (ContMDiffAt.comp (τ₀, extChartAt (𝓡 c.dim) b₀ b₀) hχ contMDiffAt_snd)
  have h3 := h2.comp_of_eq hψ (by simp only [extChartAt_to_inv])
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
  refine (h3.contDiffAt.of_le (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hτ₀Ioo)]
    with q hq
  have hqT : q.1 ∈ c.times := interior_subset (hIoo hq).1
  simp only [pastChartSliceGradGen, dite_eq_left hqT, hconst q.1 hqT hq]
  rfl

/-- **(b-i-1-Gen) proved: the chart slice fields have a jointly continuous local flow**, from
(F1) `parametricLinearFieldFlow` (J147) and (F2) `pastChartSliceGradientChartC1Gen'`. -/
theorem pastChartSliceFlowGen' : PastChartSliceFlowStatementGen'.{u} :=
  pastChartSliceFlowGen'_of_children parametricLinearFieldFlow pastChartSliceGradientChartC1Gen'

/-- **(S3′-b-Gen) over (b-i-2-Gen) alone**. -/
theorem pastSliceActionContinuityGen'_of_chartCurve
    (hI : PastSliceActionChartCurveStatementGen'.{u}) :
    PastSliceActionContinuityStatementGen'.{u} :=
  pastSliceActionContinuityGen'_of_flowChildren parametricLinearFieldFlow
    pastChartSliceGradientChartC1Gen' hI

/-- **(S3′-b) at `n = 4` over (b-i-2-Gen) alone**. -/
theorem pastSliceActionContinuity'_of_chartCurve
    (hI : PastSliceActionChartCurveStatementGen'.{u}) :
    PastSliceActionContinuityStatement'.{u} :=
  pastSliceActionContinuity'_of_flowChildren parametricLinearFieldFlow
    pastChartSliceGradientChartC1Gen' hI

end RicciFlow.Bamler.Structure
