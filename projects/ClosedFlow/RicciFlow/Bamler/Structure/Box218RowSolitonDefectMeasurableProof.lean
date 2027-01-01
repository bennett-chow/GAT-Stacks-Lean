/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RowWEntropyProof
import RicciFlow.Bamler.Structure.Box218ChartHessPairingContSplit
import RicciFlow.Bamler.Structure.Box218ChartMetricRicciPairingContProof
import RicciFlow.Analysis.Manifold.OrthonormalFrameFamily

/-! # Box 2.18, child (F-m-D): the row soliton defect is jointly measurable

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), via Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5607–5614).

`Box218RowSolitonDefectJointMeasurableStatement` (`Box218RowSliceDefectContinuityProof.lean:83`,
frozen) is proved here (`box218RowSolitonDefectJointMeasurable`).

*Proof.* The defect is a supremum over `g_{i,t}`-orthonormal frames of
`∑ⱼₖ B_t(eⱼ, eₖ)²`, `B_t = Ric_{g_{i,t}} + ∇²fᵢ(t) - g_{i,t}/(2|t|)`. It is lower semicontinuous
at every point `(s, p₀)` of the open slab `(-T_i, 0) × M_i`: a frame `e₀` at `(s, p₀)` is moved
continuously to `g_{i,t}(p)`-orthonormal frames (continuous Gram–Schmidt,
`exists_orthonormalFrameFamily`, in the coordinates of the chart at `p₀`), and along them the frame
sum is continuous, since

* the metric pairing is (`continuousAt_inner_tangentCoordChange`, the metric being jointly smooth
  on compact time windows, `IsRicciFlowOn.locallySmooth`);
* the Ricci pairing is (`continuousAt_ricci_chartBasisVecFiber`: `Ric = -½ ∂_t g` in the chart);
* the Hessian pairing is (`hessFun_tangentCoordChange_eq_sum`,
  `chartHessianTensor_family_contDiffOn`), the potential `fᵢ = -log uᵢ(-t) - (n/2) log(4π|t|)`
  being jointly smooth on the slab (`box218RowDensityRegular`, `box218RowPotential_neg_eq`).

Cut off by the open slab, the defect stays lower semicontinuous (it is `≥ 0`), hence Borel
measurable on `ℝ × M_i`, whose product σ-algebra is Borel (`ℝ` is second countable).

With (F-m-ρ) `box218RowSliceMeasureDensity` (J498) this gives (F-m)
`box218RowSliceDefectMeasurable`, and with `box218RowWEntropy` (J522) the reduction of (Ae-1) to
(A1-lim) and (F-a) (`box218LimitPerelmanDefectBound_of_nash_pullback`).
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

section Row

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- `t ∈ (-T, 0)` gives `-t ∈ (0, T)`. -/
theorem neg_mem_box218RowTau_of_mem_limitTimes {T : ℝ≥0∞} {t : ℝ} (ht : t ∈ limitTimes T) :
    -t ∈ box218RowTau T :=
  ⟨neg_pos.mpr ht.1, ht.2⟩

/-- **The row potential is jointly smooth on the slab** `(-T_i, 0) × M_i`:
`fᵢ(t, z) = -log uᵢ(-t, z) - (n/2) log(4π(-t))` with `uᵢ` jointly smooth and positive. -/
theorem box218RowPotential_contMDiffOn (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × L.toSmoothSeq.M i => box218RowPotential L i q.1 q.2)
      (limitTimes (L.toSmoothSeq.T i) ×ˢ univ) := by
  have hreg := (box218RowDensityRegular L i).1
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun q : ℝ × L.toSmoothSeq.M i => (-q.1, q.2)) :=
    ((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × L.toSmoothSeq.M i => box218RowDensity L i (-q.1) q.2)
      (limitTimes (L.toSmoothSeq.T i) ×ˢ univ) :=
    hreg.comp hφ.contMDiffOn fun q hq =>
      ⟨neg_mem_box218RowTau_of_mem_limitTimes hq.1, mem_univ _⟩
  have hlog := hu.log fun q hq =>
    (box218RowDensity_pos L i (neg_mem_box218RowTau_of_mem_limitTimes hq.1) q.2).ne'
  have htime : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × L.toSmoothSeq.M i => (n : ℝ) / 2 * Real.log (4 * Real.pi * -q.1))
      (limitTimes (L.toSmoothSeq.T i) ×ˢ univ) := by
    intro q hq
    have h0 : 0 < -q.1 := neg_pos.mpr hq.1.1
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (n : ℝ) / 2 * Real.log (4 * Real.pi * -t)) q.1 :=
      contDiffAt_const.mul ((Real.contDiffAt_log.2 (mul_pos (by positivity) h0).ne').comp q.1
        (contDiffAt_const.mul (contDiff_neg (𝕜 := ℝ) (F := ℝ)).contDiffAt))
    exact (hc.comp_contMDiffAt contMDiffAt_fst).contMDiffWithinAt
  refine (hlog.neg.sub htime).congr fun q hq => ?_
  have hσ := neg_mem_box218RowTau_of_mem_limitTimes hq.1
  have h := box218RowPotential_neg_eq L i hσ
  rw [neg_neg, RicciFlow.Analysis.Entropy.perelmanPotential_eq_neg_log hσ.1
    (box218RowDensity_pos L i hσ)] at h
  exact congrFun h q.2

/-- **The row soliton defect is lower semicontinuous on the slab**, jointly in `(t, p)`. -/
theorem box218RowSolitonDefect_lowerSemicontinuousAt (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) {s : ℝ} (hs : s ∈ limitTimes (L.toSmoothSeq.T i)) (p₀ : L.toSmoothSeq.M i) :
    LowerSemicontinuousAt
      (fun q : ℝ × L.toSmoothSeq.M i => box218RowSolitonDefect L i q.1 q.2) (s, p₀) := by
  have hJ : limitTimes (L.toSmoothSeq.T i) ∈ 𝓝 s := (isOpen_limitTimes_fm _).mem_nhds hs
  have hsec := (L.toSmoothSeq.isRicciFlowOn i).metric_local_extension.contMDiffOn
  have hRF : RicciFlow.Geometry.IsRicciFlowOn (L.g i) (limitTimes (L.toSmoothSeq.T i)) :=
    { locallySmooth := fun c hc d hd _ =>
        (L.toSmoothSeq.isRicciFlowOn i).metric_local_extension.mono
          ((limitTimes_ordConnected _).out hc hd)
      equation := (L.toSmoothSeq.isRicciFlowOn i).equation }
  -- the metric pairing
  have hmet : ∀ a b : ℝ × L.toSmoothSeq.M i → EuclideanSpace ℝ (Fin n),
      ContinuousAt a (s, p₀) → ContinuousAt b (s, p₀) →
      ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i => (L.g i x.1).inner x.2
        (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (a x))
        (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (b x))) (s, p₀) := fun a b ha hb =>
    continuousAt_inner_tangentCoordChange (L.g i) hJ hsec p₀
      (τ := Prod.fst) (P := Prod.snd) continuousAt_fst continuousAt_snd rfl rfl ha hb
  -- the Ricci pairing
  have hco : ∀ (a : ℝ × L.toSmoothSeq.M i → EuclideanSpace ℝ (Fin n)),
      ContinuousAt a (s, p₀) → ∀ k, ContinuousAt (fun x =>
        (chartModelBasis (EuclideanSpace ℝ (Fin n))).coord k (a x)) (s, p₀) := fun a ha k =>
    (LinearMap.continuous_of_finiteDimensional
      ((chartModelBasis (EuclideanSpace ℝ (Fin n))).coord k)).continuousAt.comp ha
  have hric : ∀ a b : ℝ × L.toSmoothSeq.M i → EuclideanSpace ℝ (Fin n),
      ContinuousAt a (s, p₀) → ContinuousAt b (s, p₀) →
      ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i => ricciTensor (L.g i x.1) x.2
        (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (a x))
        (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (b x))) (s, p₀) := by
    intro a b ha hb
    have hent : ∀ k l, ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i =>
        ricciTensor (L.g i x.1) x.2 (chartBasisVecFiber (I := 𝓡 n) p₀ k x.2)
          (chartBasisVecFiber (I := 𝓡 n) p₀ l x.2)) (s, p₀) := fun k l =>
      continuousAt_ricci_chartBasisVecFiber (L.g i) hRF hJ p₀ k l
    have hcont : ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i =>
        ∑ l, (chartModelBasis (EuclideanSpace ℝ (Fin n))).coord l (b x) *
          ∑ k, (chartModelBasis (EuclideanSpace ℝ (Fin n))).coord k (a x) *
            ricciTensor (L.g i x.1) x.2 (chartBasisVecFiber (I := 𝓡 n) p₀ k x.2)
              (chartBasisVecFiber (I := 𝓡 n) p₀ l x.2)) (s, p₀) :=
      tendsto_finsetSum _ fun l _ => (hco b hb l).mul
        (tendsto_finsetSum _ fun k _ => (hco a ha k).mul (hent k l))
    refine hcont.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (chart_source_mem_nhds (EuclideanSpace ℝ (Fin n)) p₀)] with x hx
    exact (clm_tangentCoordChange_eq_sum_chartBasisVecFiber hx (ricciTensor (L.g i x.1) x.2)
      (a x) (b x)).symm
  -- the Hessian pairing
  have hpot := box218RowPotential_contMDiffOn L i
  have hUD : UniqueDiffOn ℝ (limitTimes (L.toSmoothSeq.T i)) :=
    (isOpen_limitTimes_fm _).uniqueDiffOn
  have hint : extChartAt (𝓡 n) p₀ p₀ ∈ interior (extChartAt (𝓡 n) p₀).target := by
    rw [(isOpen_extChartAt_target (I := 𝓡 n) p₀).interior_eq]
    exact mem_extChartAt_target p₀
  have hcomp : ∀ k l, ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i =>
      chartHessianTensor (L.g i x.1) p₀ (box218RowPotential L i x.1) k l
        ((extChartAt (𝓡 n) p₀).symm (extChartAt (𝓡 n) p₀ x.2))) (s, p₀) := by
    intro k l
    have hca := (chartHessianTensor_family_contDiffOn (L.g i) hUD hsec (box218RowPotential L i)
      hpot p₀ k l).continuousOn.continuousAt
        (prod_mem_nhds hJ (isOpen_interior.mem_nhds hint))
    exact hca.comp (f := fun x : ℝ × L.toSmoothSeq.M i => (x.1, extChartAt (𝓡 n) p₀ x.2))
      (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (s, p₀))
        (continuousAt_extChartAt (I := 𝓡 n) p₀) continuousAt_snd))
  have hhess : ∀ a b : ℝ × L.toSmoothSeq.M i → EuclideanSpace ℝ (Fin n),
      ContinuousAt a (s, p₀) → ContinuousAt b (s, p₀) →
      ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i =>
        hessFun (L.g i x.1) (box218RowPotential L i x.1) x.2
          (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (a x))
          (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (b x))) (s, p₀) := by
    intro a b ha hb
    have hsum : ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i => ∑ k, ∑ l,
        (chartModelBasis (EuclideanSpace ℝ (Fin n))).repr (a x) k *
          (chartModelBasis (EuclideanSpace ℝ (Fin n))).repr (b x) l *
          chartHessianTensor (L.g i x.1) p₀ (box218RowPotential L i x.1) k l
            ((extChartAt (𝓡 n) p₀).symm (extChartAt (𝓡 n) p₀ x.2))) (s, p₀) :=
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
        ((hco a ha k).mul (hco b hb l)).mul (hcomp k l)
    refine hsum.congr ?_
    have hev : ∀ᶠ x in 𝓝 (s, p₀), x.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p₀).source ∧
        x.1 ∈ limitTimes (L.toSmoothSeq.T i) :=
      ((continuous_snd.tendsto (s, p₀)).eventually
        ((chartAt _ p₀).open_source.mem_nhds (mem_chart_source _ p₀))).and
        ((continuous_fst.tendsto (s, p₀)).eventually hJ)
    filter_upwards [hev] with x hx
    have hslice : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 (box218RowPotential L i x.1) univ :=
      ((hpot.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨hx.2, mem_univ _⟩)).of_le (by simp))
    rw [hessFun_tangentCoordChange_eq_sum (L.g i x.1) isOpen_univ hslice (mem_univ _) hx.1,
      (extChartAt (𝓡 n) p₀).left_inv (by rw [extChartAt_source]; exact hx.1)]
  -- the frame family and the lower bound
  intro η hη
  change η < box218RowSolitonDefect L i s p₀ at hη
  rw [box218RowSolitonDefect] at hη
  have hT0 : ∀ v : TangentSpace (𝓡 n) p₀, tangentCoordChange (𝓡 n) p₀ p₀ p₀ v = v :=
    fun v => tangentCoordChange_self (mem_extChartAt_source p₀)
  obtain ⟨e₀, he₀⟩ := lt_iSup_iff.1 hη
  obtain ⟨horth, hlt⟩ := lt_iSup_iff.1 he₀
  have horth' : ∀ j k, (L.g i s).inner p₀ (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e₀ j))
      (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e₀ k)) = if j = k then 1 else 0 := by
    intro j k
    rw [hT0, hT0]
    exact horth j k
  obtain ⟨e, hec, he0, heorth⟩ := RicciFlow.Analysis.Manifold.exists_orthonormalFrameFamily
    (X := ℝ × L.toSmoothSeq.M i) (E := EuclideanSpace ℝ (Fin n))
    (fun x => ((L.g i x.1).inner x.2).bilinearComp (tangentCoordChange (𝓡 n) p₀ x.2 x.2)
      (tangentCoordChange (𝓡 n) p₀ x.2 x.2)) (s, p₀)
    (fun x u w => (L.g i x.1).symm x.2 _ _)
    (fun u w => hmet (fun _ => u) (fun _ => w) continuousAt_const continuousAt_const) e₀ horth'
  have hei : ∀ j, ContinuousAt (fun x => e x j) (s, p₀) := fun j =>
    (continuous_apply j).continuousAt.comp hec
  have hc : ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i => |x.1|⁻¹ / 2) (s, p₀) :=
    ((continuous_abs.comp continuous_fst).continuousAt.inv₀ (abs_ne_zero.2 hs.1.ne)).div_const 2
  have hFc : ContinuousAt (fun x : ℝ × L.toSmoothSeq.M i => ∑ j, ∑ k,
      (ricciTensor (L.g i x.1) x.2 (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (e x j))
          (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (e x k)) +
        hessFun (L.g i x.1) (box218RowPotential L i x.1) x.2
          (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (e x j))
          (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (e x k)) -
        (|x.1|⁻¹ / 2) * (L.g i x.1).inner x.2 (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (e x j))
          (tangentCoordChange (𝓡 n) p₀ x.2 x.2 (e x k))) ^ 2) (s, p₀) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
      (((hric _ _ (hei j) (hei k)).add (hhess _ _ (hei j) (hei k))).sub
        (hc.mul (hmet _ _ (hei j) (hei k)))).pow 2
  have hF0 : η < ENNReal.ofReal (∑ j, ∑ k,
      (ricciTensor (L.g i s) p₀ (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e (s, p₀) j))
          (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e (s, p₀) k)) +
        hessFun (L.g i s) (box218RowPotential L i s) p₀
          (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e (s, p₀) j))
          (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e (s, p₀) k)) -
        (|s|⁻¹ / 2) * (L.g i s).inner p₀ (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e (s, p₀) j))
          (tangentCoordChange (𝓡 n) p₀ p₀ p₀ (e (s, p₀) k))) ^ 2) := by
    rw [he0]
    simp only [hT0]
    exact hlt
  filter_upwards [(ENNReal.continuous_ofReal.continuousAt.comp hFc).eventually
    (lt_mem_nhds hF0), heorth] with x hx hxo
  exact hx.trans_le (le_iSup₂_of_le (f := fun (e' : Fin n → TangentSpace (𝓡 n) x.2)
    (_ : ∀ j k, (L.g i x.1).inner x.2 (e' j) (e' k) = if j = k then 1 else 0) =>
      ENNReal.ofReal (∑ j, ∑ k, (ricciTensor (L.g i x.1) x.2 (e' j) (e' k) +
        hessFun (L.g i x.1) (box218RowPotential L i x.1) x.2 (e' j) (e' k) -
          (|x.1|⁻¹ / 2) * (L.g i x.1).inner x.2 (e' j) (e' k)) ^ 2))
    (fun j => tangentCoordChange (𝓡 n) p₀ x.2 x.2 (e x j)) hxo le_rfl)

/-- The defect cut off by the open slab is lower semicontinuous on `ℝ × M_i`. -/
theorem box218RowSolitonDefect_indicator_lowerSemicontinuous
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) :
    LowerSemicontinuous ((limitTimes (L.toSmoothSeq.T i) ×ˢ
      (univ : Set (L.toSmoothSeq.M i))).indicator
        (fun q : ℝ × L.toSmoothSeq.M i => box218RowSolitonDefect L i q.1 q.2)) := by
  rintro ⟨t, p⟩ η hη
  by_cases hq : ((t, p) : ℝ × L.toSmoothSeq.M i) ∈
      limitTimes (L.toSmoothSeq.T i) ×ˢ (univ : Set (L.toSmoothSeq.M i))
  · rw [indicator_of_mem hq] at hη
    have hopen : IsOpen (limitTimes (L.toSmoothSeq.T i) ×ˢ (univ : Set (L.toSmoothSeq.M i))) :=
      (isOpen_limitTimes_fm _).prod isOpen_univ
    filter_upwards [box218RowSolitonDefect_lowerSemicontinuousAt L i hq.1 p η hη,
      hopen.mem_nhds hq] with x hx hxU
    rw [indicator_of_mem hxU]
    exact hx
  · rw [indicator_of_notMem hq] at hη
    exact absurd hη not_lt_zero

end Row

/-- **(F-m-D) `Box218RowSolitonDefectJointMeasurableStatement`**: the squared soliton defect of
row `i`, cut off by the slab `(-T_i, 0) × M_i`, is measurable on `ℝ × M_i`. -/
theorem box218RowSolitonDefectJointMeasurable :
    Box218RowSolitonDefectJointMeasurableStatement := by
  intro n _ Y₀ τ₀ Tinf L i
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf (L.toSmoothSeq.M i)
  exact (box218RowSolitonDefect_indicator_lowerSemicontinuous L i).measurable

/-- **(F-m) `Box218RowSliceDefectMeasurableStatement`**, unconditionally: (F-m-ρ)
`box218RowSliceMeasureDensity` (J498) and (F-m-D). -/
theorem box218RowSliceDefectMeasurable : Box218RowSliceDefectMeasurableStatement :=
  box218RowSliceDefectMeasurable_of_densityChildren box218RowSliceMeasureDensity
    box218RowSolitonDefectJointMeasurable

/-- **(Ae-1) `Box218LimitPerelmanDefectBoundStatement`** over (A1-lim) and (F-a) only:
(A1-row-W) is `box218RowWEntropy` (J522), (F-m-ρ) is J498, (F-m-D) is proved here. -/
theorem box218LimitPerelmanDefectBound_of_nash_pullback (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) : Box218LimitPerelmanDefectBoundStatement :=
  box218LimitPerelmanDefectBound_of_fatouLeaves_density box218RowWEntropy hN hF
    box218RowSliceMeasureDensity box218RowSolitonDefectJointMeasurable

end RicciFlow.Bamler.Structure
