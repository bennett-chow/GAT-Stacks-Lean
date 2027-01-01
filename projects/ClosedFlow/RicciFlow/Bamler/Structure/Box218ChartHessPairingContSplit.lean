/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartDefectLowerSemicontSplit
import RicciFlow.Geometry.Operator.Hessian.LocalC2Chart
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Box 2.18, child (Ls-2b): the chart Hessian pairing of the potential is continuous, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), (2.19)
(l.748–752), proof via Theorem 15.69 (l.5581), second paragraph (l.5607–5614).

`Box218ChartHessPairingContStatement` (`Box218ChartDefectLowerSemicontSplit.lean:102`, frozen) is
proved here (`box218ChartHessPairingCont`), as the glue `box218ChartHessPairingCont_of_children`
over the slab smoothness of the potential (Hp-3), which is proved too
(`box218ChartPotentialJointSmooth`).

*Proof.* Write `T_p = tangentCoordChange (𝓡 φ.dim) p₀ p p` and `e_i` for the chart model basis.
`T_p e_i` is the chart frame vector of the chart at `p₀` at `p`, so for `f` smooth near `p`
(Hp-1, `hessFun_tangentCoordChange_eq_sum`, generic)
`∇²f(T_p v, T_p w) = ∑ᵢⱼ vⁱ wʲ (∂ᵢ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f)(p)`,
the components being computed in the chart at `p₀` (`chartHessianTensor`). For a metric family
and a function family jointly smooth on a slab `J × M`, these components are jointly smooth in
`(t, y)` on `J × (chart target)` (Hp-2, `chartHessianTensor_family_contDiffOn`, generic). The
metric is jointly smooth on compact slabs of chart times (`IsRicciFlowOn.locallySmooth`), and
the potential `f = -log v - (n/2) log(4π|t|)` is jointly smooth on a slab around `s` (Hp-3,
`Box218ChartPotentialJointSmoothStatement`). The coordinates `vⁱ` of `a, b` are continuous
linear in `a, b`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric Bundle
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## Generic chart calculus -/

section Generic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coordinate change from the chart at `α` sends the model basis to the chart frame at `α`. -/
theorem tangentCoordChange_chartModelBasis {α p : M} (hp : p ∈ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    tangentCoordChange I α p p (chartModelBasis E i) = chartBasisVecFiber (I := I) α i p := by
  rw [chartBasisVecFiber, TangentBundle.symmL_trivializationAt_eq_core hp]
  rfl

/-- **(Hp-1) The Hessian in the chart at `α`.** For `f` that is `C²` near `p` and `p` in the
chart at `α`, `∇²f(T_p v, T_p w) = ∑ᵢⱼ vⁱ wʲ H_{ij}(p)`, `T_p` the coordinate change from the chart
at `α`, `vⁱ` the model-basis coordinates and `H_{ij} = ∂ᵢ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f` in the chart at `α`. -/
theorem hessFun_tangentCoordChange_eq_sum [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) {α p : M} (hpU : p ∈ U) (hp : p ∈ (chartAt H α).source)
    (v w : E) :
    hessFun g f p (tangentCoordChange I α p p v) (tangentCoordChange I α p p w) =
      ∑ i, ∑ j, (chartModelBasis E).repr v i * (chartModelBasis E).repr w j *
        chartHessianTensor g α f i j p := by
  have hdecomp : ∀ u : E, tangentCoordChange I α p p u =
      ∑ i, (chartModelBasis E).repr u i • chartBasisVecFiber (I := I) α i p := by
    intro u
    conv_lhs => rw [← (chartModelBasis E).sum_repr u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, tangentCoordChange_chartModelBasis hp]
    rfl
  rw [hdecomp v, hdecomp w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    RicciFlow.Geometry.HessianLocal.hessFun_chartBasisVecFiber_of_contMDiffOn g hU hf hpU hp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **(Hp-2) The chart Hessian components of a family are jointly smooth.** For a metric family
`g` and a function family `f` jointly smooth on `J × M`, `(t, y) ↦ H_{ij}(g_t, f_t)(φ_α⁻¹ y)` is
smooth on `J × int(target of the chart at α)`. -/
theorem chartHessianTensor_family_contDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartHessianTensor (g p.1) α (f p.1) i j
        ((extChartAt I α).symm p.2))
      (J ×ˢ interior (extChartAt I α).target) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hchart : ContDiffOn ℝ ∞
      (fun p : ℝ × E => scalarOnE (I := I) α (f p.1) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
    have harg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
        (J ×ˢ interior (extChartAt I α).target) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm α).comp
        (f := fun p : ℝ × E => p.2) contMDiffOn_snd
        (fun _ hp => (interior_subset hp.2 : _ ∈ (extChartAt I α).target)))
    have hh := hf.comp harg (fun _ hp => ⟨hp.1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  have hfirst (k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => partialDeriv k (scalarOnE (I := I) α (f p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun r z => scalarOnE (I := I) α (f r) z) hJ isOpen_interior
      hchart).clm_apply (contDiffOn_const (c := chartModelBasis E k))
  have hsecond : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartIteratedPartialDeriv (I := I) α (f p.1) i j p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun r z => partialDeriv j (scalarOnE (I := I) α (f r)) z)
      hJ isOpen_interior (hfirst j)).clm_apply
        (contDiffOn_const (c := chartModelBasis E i))
  have hh := hsecond.sub (ContDiffOn.sum (s := Finset.univ) fun k _ =>
    (chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ α i j k).mul (hfirst k))
  apply hh.congr
  intro p hp
  simp only [chartHessianTensor_def, (extChartAt I α).right_inv (interior_subset hp.2)]

end Generic

/-! ## The slab smoothness of the potential (Hp-3), statement -/

open scoped Classical in
/-- **Child (Hp-3): the potential is jointly smooth on a slab around each chart time.** For a
regular chart `φ` on which `v > 0` and a chart time `s`, there are `c < s < d` with
`[c, d] ⊆ φ.times` such that `(t, q) ↦ f(φ(q, t))` (extended by `0` off the chart times) is
smooth on `(c, d) × φ.Carrier`, `f = box218FlowPotential L`.
*Why true:* as in `box218ChartDensityLocalLower` (`Box218ChartDefectLocalLowerSplit.lean`), write
`φ = ψ.toRegularPartChart` and pick `δ > 0` with `(s - δ, s + δ) ⊆ φ.times`; then the chart
density `V` solves the conjugate heat equation on `[s - δ/2, s + δ/2]`
(`isConjugateHeatOn_regularPartConjugateDensity`), so it is jointly smooth on
`(s - δ/2, s + δ/2) × φ.Carrier` (`IsConjugateHeatOn.jointSmooth`). There `V = v ∘ φ > 0`
(hypothesis) and `t ≠ 0` (`L.times_eq`), so `f = -log V - (n/2) log(4π|t|)` is smooth
(`ContMDiffOn.log`, `Real.contDiffAt_log`, `contDiffAt_abs`). Take `c = s - δ/4`, `d = s + δ/4`.
*Size:* 50–80 lines. -/
def Box218ChartPotentialJointSmoothStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas,
      (∀ (q : φ.Carrier) (t : φ.times), 0 < box218FlowDensity L (φ (q, t)).val) →
      ∀ s : φ.times, ∃ c d : ℝ, c < s ∧ (s : ℝ) < d ∧ Icc c d ⊆ φ.times ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × φ.Carrier => if h : q.1 ∈ φ.times then
            box218FlowPotential L (φ (q.2, ⟨q.1, h⟩)).val else 0) (Ioo c d ×ˢ univ)

/-! ## The glue -/

/-- **(Ls-2b) `Box218ChartHessPairingContStatement`** over the joint smoothness of the potential
on a slab (Hp-3). -/
theorem box218ChartHessPairingCont_of_children
    (hpot : Box218ChartPotentialJointSmoothStatement) : Box218ChartHessPairingContStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L φ hφ hpos s p₀ a b ha hb
  obtain ⟨c, d, hcs, hsd, hcd, hU⟩ := hpot L φ hφ hpos s
  set U : ℝ → φ.Carrier → ℝ := fun t q => if h : t ∈ φ.times then
    box218FlowPotential L (φ (q, ⟨t, h⟩)).val else 0 with hUdef
  have hlt : c < d := hcs.trans hsd
  have hg := (φ.isRicciFlowOn.locallySmooth c (hcd ⟨le_rfl, hlt.le⟩) d (hcd ⟨hlt.le, le_rfl⟩)
    hlt.le).contMDiffOn.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hJ : UniqueDiffOn ℝ (Ioo c d) := isOpen_Ioo.uniqueDiffOn
  set B := chartModelBasis (EuclideanSpace ℝ (Fin φ.dim))
  have hint : extChartAt (𝓡 φ.dim) p₀ p₀ ∈ interior (extChartAt (𝓡 φ.dim) p₀).target := by
    rw [(isOpen_extChartAt_target (I := 𝓡 φ.dim) p₀).interior_eq]
    exact mem_extChartAt_target p₀
  have hcomp : ∀ i j, ContinuousAt (fun x : φ.Carrier × φ.times =>
      chartHessianTensor (φ.metric x.2) p₀ (U x.2) i j
        ((extChartAt (𝓡 φ.dim) p₀).symm (extChartAt (𝓡 φ.dim) p₀ x.1))) (p₀, s) := by
    intro i j
    have hca := (chartHessianTensor_family_contDiffOn φ.metric hJ hg U hU p₀ i j).continuousOn
      |>.continuousAt (prod_mem_nhds (Ioo_mem_nhds hcs hsd) (isOpen_interior.mem_nhds hint))
    exact hca.comp (f := fun x : φ.Carrier × φ.times => ((x.2 : ℝ), extChartAt (𝓡 φ.dim) p₀ x.1))
      ((continuous_subtype_val.comp continuous_snd).continuousAt.prodMk
        (ContinuousAt.comp (f := Prod.fst) (x := (p₀, s))
          (continuousAt_extChartAt (I := 𝓡 φ.dim) p₀) continuous_fst.continuousAt))
  have hrepr : ∀ e : φ.Carrier × φ.times → EuclideanSpace ℝ (Fin φ.dim),
      ContinuousAt e (p₀, s) → ∀ i, ContinuousAt (fun x => B.repr (e x) i) (p₀, s) :=
    fun e he i => (LinearMap.continuous_of_finiteDimensional (B.coord i)).continuousAt.comp he
  have hsum : ContinuousAt (fun x : φ.Carrier × φ.times => ∑ i, ∑ j,
      B.repr (a x) i * B.repr (b x) j * chartHessianTensor (φ.metric x.2) p₀ (U x.2) i j
        ((extChartAt (𝓡 φ.dim) p₀).symm (extChartAt (𝓡 φ.dim) p₀ x.1))) (p₀, s) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hrepr a ha i).mul (hrepr b hb j)).mul (hcomp i j)
  refine hsum.congr ?_
  have hev : ∀ᶠ x in 𝓝 (p₀, s), x.1 ∈ (chartAt (EuclideanSpace ℝ (Fin φ.dim)) p₀).source ∧
      (x.2 : ℝ) ∈ Ioo c d :=
    ((continuous_fst.tendsto (p₀, s)).eventually
      ((chartAt _ p₀).open_source.mem_nhds (mem_chart_source _ p₀))).and
      (((continuous_subtype_val.comp continuous_snd).tendsto (p₀, s)).eventually
        (Ioo_mem_nhds hcs hsd))
  filter_upwards [hev] with x hx
  have hUx : (fun q : φ.Carrier => box218FlowPotential L (φ (q, x.2)).val) = U x.2 := by
    funext q
    simp only [hUdef]
    rw [dite_eq_left x.2.2]
  have hslice : ContMDiffOn (𝓡 φ.dim) 𝓘(ℝ) 2 (U x.2) univ :=
    ((hU.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hx.2, mem_univ _⟩)).of_le (by simp))
  rw [hUx, hessFun_tangentCoordChange_eq_sum (φ.metric x.2) isOpen_univ hslice (mem_univ _) hx.1,
    (extChartAt (𝓡 φ.dim) p₀).left_inv (by rw [extChartAt_source]; exact hx.1)]

/-! ## (Hp-3): the potential is jointly smooth on a slab -/

/-- **(Hp-3) `Box218ChartPotentialJointSmoothStatement`.** The chart density solves the conjugate
heat equation on a slab around `s` (`isConjugateHeatOn_regularPartConjugateDensity`), hence is
jointly smooth there; it is positive, and `t ≠ 0`, so `-log v - (n/2) log(4π|t|)` is smooth. -/
theorem box218ChartPotentialJointSmooth : Box218ChartPotentialJointSmoothStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L φ hφ hpos s
  obtain ⟨ψ, rfl⟩ : φ ∈ range (RegularChart.toRegularPartChart (F := L.flow)) := hφ
  have hlim : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact box218_isOpen_limitTimes_ae2 Tinf
  have htimes : ψ.toRegularPartChart.times ∈ 𝓝 (s : ℝ) := by
    have h := ψ.toRegularPartChart.times_mem_nhdsWithin _ s.2
    rwa [nhdsWithin_eq_nhds.2 (hlim.mem_nhds (ψ.toRegularPartChart.times_subset s.2))] at h
  obtain ⟨δ, hδ0, hball⟩ := Metric.mem_nhds_iff.1 htimes
  have hmem : ∀ t : ℝ, |t - s| < δ → t ∈ L.limit.times ∧ t ∈ ψ.openTimes := fun t ht =>
    have h : t ∈ ψ.toRegularPartChart.times := hball (by rwa [mem_ball, Real.dist_eq])
    ⟨ψ.toRegularPartChart.times_subset h, h⟩
  have h1 := hmem ((s : ℝ) - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := hmem ((s : ℝ) + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h3 := hmem ((s : ℝ) + 3 * δ / 4) (by rw [abs_lt]; constructor <;> linarith)
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := L.flow) (J := L.limit.times)
    (subset_refl _) L.ordConnected
    (ConjugateHeatFlow.restrict L.flow L.limit.conjugate (subset_refl _)) ψ
    ((s : ℝ) - δ / 2) ((s : ℝ) + δ / 2) h1.1 h1.2 h2.1 h2.2
    ⟨(s : ℝ) + 3 * δ / 4, h3.1, h3.2, by linarith⟩ (by linarith)
  set V : ℝ → ψ.Carrier → ℝ := fun r p => if hr : r ∈ ψ.times then
    regularPartConjugateDensity (F := L.flow) (J := L.limit.times) (subset_refl _) L.ordConnected
      (ConjugateHeatFlow.restrict L.flow L.limit.conjugate (subset_refl _))
      (ψ.toSpaceTime (p, ⟨r, hr⟩)) else 0 with hV
  have hVeq : ∀ (p : ψ.Carrier) (t : ℝ) (ht : t ∈ ψ.toRegularPartChart.times),
      V t p = box218FlowDensity L (ψ.toRegularPartChart (p, ⟨t, ht⟩)).val := by
    intro p t ht
    simp only [hV]
    rw [dite_eq_left (ψ.openTimes_subset ht)]
    rfl
  have hslab : ∀ q ∈ Ioo ((s : ℝ) - δ / 4) ((s : ℝ) + δ / 4) ×ˢ (univ : Set ψ.Carrier),
      q.1 ∈ L.limit.times ∧ q.1 ∈ ψ.openTimes := fun q hq =>
    hmem q.1 (by rw [abs_lt]; constructor <;> linarith [hq.1.1, hq.1.2])
  refine ⟨(s : ℝ) - δ / 4, (s : ℝ) + δ / 4, by linarith, by linarith, fun t ht =>
    (hmem t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).2, ?_⟩
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ψ.Carrier => V q.1 q.2)
      (Ioo ((s : ℝ) - δ / 4) ((s : ℝ) + δ / 4) ×ˢ univ) :=
    hheat.jointSmooth.mono (prod_mono (Ioo_subset_Ioo
      (by linarith : (s : ℝ) - δ / 2 ≤ s - δ / 4) (by linarith : (s : ℝ) + δ / 4 ≤ s + δ / 2))
      subset_rfl)
  have hlog := hsm.log fun q hq => by
    rw [hVeq q.2 q.1 (hslab q hq).2]
    exact (hpos q.2 ⟨q.1, (hslab q hq).2⟩).ne'
  have htime : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ψ.Carrier => (n : ℝ) / 2 * Real.log (4 * Real.pi * |q.1|))
      (Ioo ((s : ℝ) - δ / 4) ((s : ℝ) + δ / 4) ×ˢ univ) := by
    intro q hq
    have h0 : q.1 ≠ 0 := (L.times_eq.subset (hslab q hq).1).1.ne
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (n : ℝ) / 2 * Real.log (4 * Real.pi * |t|)) q.1 :=
      contDiffAt_const.mul ((Real.contDiffAt_log.2
        (mul_ne_zero (by positivity) (abs_ne_zero.2 h0))).comp q.1
          (contDiffAt_const.mul (contDiffAt_abs h0)))
    exact (hc.comp_contMDiffAt contMDiffAt_fst).contMDiffWithinAt
  refine (hlog.neg.sub htime).congr fun q hq => ?_
  have ht : q.1 ∈ ψ.toRegularPartChart.times := (hslab q hq).2
  have hT : ((ψ.toRegularPartChart (q.2, ⟨q.1, ht⟩)).1.time : ℝ) = q.1 :=
    ψ.toRegularPartChart.time_apply _
  simp only [dite_eq_left ht, box218FlowPotential, ← hVeq q.2 q.1 ht, hT]

/-- **(Ls-2b) `Box218ChartHessPairingContStatement`**: on a regular chart with `v > 0`, the
Hessian pairing `(p, t) ↦ ∇²_{g_t} f_t(T_p a, T_p b)` is continuous at `(p₀, s)`. -/
theorem box218ChartHessPairingCont : Box218ChartHessPairingContStatement :=
  box218ChartHessPairingCont_of_children box218ChartPotentialJointSmooth

end RicciFlow.Bamler.Structure
