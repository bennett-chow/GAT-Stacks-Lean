/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowConjugateParabolicRescaleSplit
import RicciFlow.Bamler.Structure.Box27RowRescaleSupport

/-! # (a2-iii): the support identification of the rescaled conjugate heat flow (J403)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the setting of Subsection 2.3 (l.640–671);
Bamler II, arXiv:2003.07708v2, Lemma 3.4 (parabolic rescaling of metric flows).

`RowRescaleSupportIdentStatement n` (`RowConjugateParabolicRescaleSplit.lean`, child (a2-iii) of
(a2)) is proved here over one implementational child, `SliceIsoValStatement n` (the slice
identification is the identity of points; true by `rfl` for the elaborator, but the kernel check
of that `rfl` timed out), as `rowRescaleSupportIdent_of_sliceIsoVal`. The identification of the
support pair of `μ'_t = μ_{i, λ⁻² t}` (`RowRescale.conj`) with `(S.pair i)^{λ, 0}` is the identity
of `M_i` at every time `t ∈ (-λ² T_i, 0)`:
* both supports are all of `M_i` (positivity of the heat kernel, `SmoothSeq.support_μ_eq_univ`,
  applied to `S` and to the rescaled rows `RowRescale.rowSeq`);
* the identity `(M_i, d_{λ² g_{i, λ⁻² t}}) → λ (M_i, d_{g_{i, λ⁻² t}})` is an isometry
  (`edistOf_scale`, `RowRescale.midIso`);
* read in `M_i`, both kernels are `K_i(x, λ⁻² t; ·, λ⁻² s) dg_{i, λ⁻² s}`
  (`RowRescale.kernel_apply`, `parabolicRescale_kernel_apply`), and both distinguished measures
  are `μ_{i, λ⁻² t}`.

With it, `noncollapsedSpacetimeStarCoverFinite_of_canonicalSplittingRegularityFour_of_sliceIsoVal`
is Minkowski (F) over CSR(n,4) and that child (J393's
`noncollapsedSpacetimeStarCoverFinite_of_supportIdent`).

No route through hstar, `NashTransferCoreStatement'`, `NashRowOriginalRadius*`, `Lem_tdrrm`(g),
SC / FX inputs or `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace SmoothSeq.RowRescale

open SmoothSeq.ParabolicRescaleRow

variable {n : ℕ} [NeZero n] (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ)

/-- The rescaled rows carrying the candidate flows `μ'_i = μ_{i, λ⁻² ·}`. -/
abbrev rowSeq : SmoothSeq n :=
  seq S lam (conj S lam) (tendsto_metricVariance_prob S lam)

/-- The candidate measures have full support. -/
theorem support_conj_eq_univ (t : limitTimes (lifespan S lam i)) :
    ((conj S lam i).probability t : Measure ((flow S lam i).Slice t)).support = univ :=
  (rowSeq S lam).support_μ_eq_univ i t

/-- `(-λ² T_i, 0) ⊆ λ² (-T_i, 0)`. -/
theorem times_subset :
    (ofConjugateHeatFlowSupport (conj S lam i)).times ⊆
      ((S.pair i).parabolicRescale lam 0).times :=
  limitTimes_ofReal_sq_mul_subset (S.T i) lam

/-- A time of `(-λ² T_i, 0)` as a time of the rescaled row flow. -/
abbrev post (t : limitTimes (lifespan S lam i)) : parabolicTimes (limitTimes (S.T i)) lam 0 :=
  ⟨t, times_subset S lam i t.2⟩

/-- The original time of `t` is `λ⁻² t`. -/
theorem parabolicPreTime_post (t : limitTimes (lifespan S lam i)) :
    parabolicPreTime (post S lam i t) = pre S lam i t := by
  apply Subtype.ext
  change ((t : ℝ) - 0) / (lam : ℝ) ^ 2 = (t : ℝ) / (lam : ℝ) ^ 2
  rw [sub_zero]

/-- A point of a slice, read as a point of `M_i`. -/
abbrev toM (x : S.M i) : S.M i :=
  x

/-- The identity of `M_i`, from the slice of the rescaled row at `t` to `λ` times the slice of the
row at the original time. -/
def midIso (t : limitTimes (lifespan S lam i)) :
    (flow S lam i).Slice t ≃ᵢ
      ScaledMetric lam ((S.rowFlow i).Slice (parabolicPreTime (post S lam i t))) where
  toFun x := ScaledMetric.mk (toM S i x)
  invFun y := toM S i (ScaledMetric.val y)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun x y := by
    have key : ∀ p q : S.M i, (lam : ℝ≥0∞) *
        riemannianEDistOf (S.g i (((t : ℝ) - 0) / (lam : ℝ) ^ 2)) p q =
          riemannianEDistOf (scaleMetric ((lam : ℝ) ^ 2) sq_scale_pos
            (S.g i (0 + (t : ℝ) / (lam : ℝ) ^ 2))) p q := by
      intro p q
      rw [edistOf_scale, zero_add, sub_zero, Real.sqrt_sq (NNReal.coe_nonneg lam),
        ENNReal.ofReal_coe_nnreal]
    exact key x y

/-- **The slice identification**: the identity of `M_i`, from the support of `μ'_t` to `λ` times
the support of `μ_{i, λ⁻² t}`; both supports are `M_i`. -/
def sliceIso (t : limitTimes (lifespan S lam i)) :
    (ofConjugateHeatFlowSupport (conj S lam i)).flow.Slice t ≃ᵢ
      ((S.pair i).flow.parabolicRescale lam 0).Slice (post S lam i t) :=
  (ofConjugateHeatFlowSupportSliceIsometry (conj S lam i) t (support_conj_eq_univ S lam i t)).trans
    ((midIso S lam i t).trans (ScaledMetric.congr lam
      (ofConjugateHeatFlowSupportSliceIsometry (S.μ i) _ (S.support_μ_eq_univ i _)).symm))

/-- The point of `M_i` under a point of the support pair of `μ'`. -/
def qval (t : limitTimes (lifespan S lam i))
    (x : (ofConjugateHeatFlowSupport (conj S lam i)).flow.Slice t) : S.M i :=
  toM S i x.val

/-- The point of `M_i` under a point of the rescaled row flow. -/
def rval (s : parabolicTimes (limitTimes (S.T i)) lam 0)
    (y : ((S.pair i).flow.parabolicRescale lam 0).Slice s) : S.M i :=
  toM S i (ScaledMetric.val y).val

theorem rval_measurableEmbedding (s : parabolicTimes (limitTimes (S.T i)) lam 0) :
    MeasurableEmbedding (rval S lam i s) :=
  ((S.μ i).restrictSupport_measurableEmbedding (parabolicPreTime s)).comp
    (ScaledMetric.measurableEquiv lam
      ((S.pair i).flow.Slice (parabolicPreTime s))).symm.measurableEmbedding

/-- The kernels of the rescaled row flow, read in `M_i`. -/
theorem rval_kernel {s t : parabolicTimes (limitTimes (S.T i)) lam 0} (hst : s ≤ t)
    (z : (S.pair i).flow.Slice (parabolicPreTime t)) :
    (((S.pair i).flow.parabolicRescale lam 0).kernel s t hst
        ((S.pair i).flow.parabolicRescaleEquiv lam 0 t z)).map (rval S lam i s) =
      conjugateKernelMeasure (S.g i) (S.K i) (parabolicPreTime t) (toM S i z.val)
        (parabolicPreTime s) := by
  have h1 := parabolicRescale_kernel_apply (S.pair i).flow lam 0 hst z
  have e3 : (((S.pair i).flow.kernel _ _ (parabolicPreTime_le_iff.mpr hst) z).map
      (rval S lam i s ∘ (S.pair i).flow.parabolicRescaleEquiv lam 0 s) : Measure (S.M i)) =
        ((S.rowFlow i).kernel _ _ (parabolicPreTime_le_iff.mpr hst) z.val : Measure (S.M i)) :=
    ofConjugateHeatFlowSupport_map_kernel (S.μ i) _ _ _ z
  have e4 : ((S.rowFlow i).kernel _ _ (parabolicPreTime_le_iff.mpr hst) z.val :
      Measure (S.M i)) = conjugateKernelMeasure (S.g i) (S.K i) (parabolicPreTime t)
        (toM S i z.val) (parabolicPreTime s) :=
    metricFlowOfRicciFlowOn_kernel _ _ _ _ _
  exact (congrArg (Measure.map (rval S lam i s)) h1).trans
    ((Measure.map_map (rval_measurableEmbedding S lam i s).measurable
      (MeasurableEquiv.measurable _)).trans (e3.trans e4))

/-- The kernels of the support pair of `μ'`, read in `M_i`. -/
theorem qval_kernel {s t : limitTimes (lifespan S lam i)} (hst : s ≤ t)
    (x : (ofConjugateHeatFlowSupport (conj S lam i)).flow.Slice t) :
    ((ofConjugateHeatFlowSupport (conj S lam i)).flow.kernel s t hst x).map (qval S lam i s) =
      conjugateKernelMeasure (S.g i) (S.K i) ((t : ℝ) / (lam : ℝ) ^ 2) (qval S lam i t x)
        ((s : ℝ) / (lam : ℝ) ^ 2) := by
  have hk : conjugateKernelMeasure (metric S lam i) (kernel S lam i) t (qval S lam i t x) s =
      conjugateKernelMeasure (S.g i) (S.K i) ((t : ℝ) / (lam : ℝ) ^ 2) (qval S lam i t x)
        ((s : ℝ) / (lam : ℝ) ^ 2) := by
    have h := conjugateKernelMeasure_rescaled (S.g i) (S.K i) (sq_scale_pos (c := lam)) 0
      ((t : ℝ) / (lam : ℝ) ^ 2) ((s : ℝ) / (lam : ℝ) ^ 2) (qval S lam i t x)
    simp only [sub_zero] at h
    rw [finrank_euclideanSpace_fin, mul_div_cancel₀ _ sq_scale_pos.ne',
      mul_div_cancel₀ _ sq_scale_pos.ne'] at h
    exact h
  have e1 : (((ofConjugateHeatFlowSupport (conj S lam i)).flow.kernel s t hst x).map
      (qval S lam i s) : Measure (S.M i)) =
        ((flow S lam i).kernel s t hst x.val : Measure (S.M i)) :=
    ofConjugateHeatFlowSupport_map_kernel (conj S lam i) s t hst x
  have e2 : ((flow S lam i).kernel s t hst x.val : Measure (S.M i)) =
      conjugateKernelMeasure (metric S lam i) (kernel S lam i) t (qval S lam i t x) s :=
    metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected _) (isRicciFlowOn_rescaled S lam i)
      (isKernel_rescaled S lam i) hst x.val
  exact e1.trans (e2.trans hk)

/-- The distinguished measures of the rescaled row pair, read in `M_i`. -/
theorem rval_probability (s : parabolicTimes (limitTimes (S.T i)) lam 0) :
    (((S.pair i).conjugate.parabolicRescale (S.pair i).flow lam 0).probability s :
        Measure (((S.pair i).flow.parabolicRescale lam 0).Slice s)).map (rval S lam i s) =
      (((S.μ i).probability (parabolicPreTime s) :
        Measure ((S.rowFlow i).Slice (parabolicPreTime s))) : Measure (S.M i)) := by
  have e1 : ((((S.pair i).conjugate.probability (parabolicPreTime s) :
      Measure ((S.pair i).flow.Slice (parabolicPreTime s)))).map
        (rval S lam i s ∘ (S.pair i).flow.parabolicRescaleEquiv lam 0 s) : Measure (S.M i)) =
      (((S.μ i).probability (parabolicPreTime s) :
        Measure ((S.rowFlow i).Slice (parabolicPreTime s))) : Measure (S.M i)) :=
    ofConjugateHeatFlowSupport_map_probability (S.μ i) _
  exact (Measure.map_map (rval_measurableEmbedding S lam i s).measurable
    (MeasurableEquiv.measurable ((S.pair i).flow.parabolicRescaleEquiv lam 0 s))).trans e1

/-- The distinguished measures of the support pair of `μ'`, read in `M_i`. -/
theorem qval_probability (t : limitTimes (lifespan S lam i)) :
    (((ofConjugateHeatFlowSupport (conj S lam i)).conjugate.probability t :
        Measure ((ofConjugateHeatFlowSupport (conj S lam i)).flow.Slice t))).map
        (qval S lam i t) =
      (((S.μ i).probability (pre S lam i t) :
        Measure ((S.rowFlow i).Slice (pre S lam i t))) : Measure (S.M i)) := by
  have e1 : ((((ofConjugateHeatFlowSupport (conj S lam i)).conjugate.probability t :
      Measure ((ofConjugateHeatFlowSupport (conj S lam i)).flow.Slice t))).map
        (qval S lam i t) : Measure (S.M i)) =
      (((conj S lam i).probability t : Measure ((flow S lam i).Slice t)) : Measure (S.M i)) :=
    ofConjugateHeatFlowSupport_map_probability (conj S lam i) t
  have e2 : (((conj S lam i).probability t : Measure ((flow S lam i).Slice t)) :
      Measure (S.M i)) = (((S.μ i).probability (pre S lam i t) :
        Measure ((S.rowFlow i).Slice (pre S lam i t))) : Measure (S.M i)) := by
    ext A hA
    change ((((S.μ i).probability (pre S lam i t)).map (sliceEquiv S lam i t) :
      ProbabilityMeasure ((flow S lam i).Slice t)) : Measure ((flow S lam i).Slice t)) A = _
    rw [ProbabilityMeasure.toMeasure_map, MeasurableEquiv.map_apply]
    rfl
  exact e1.trans e2

/-- The conjugate heat flow of a row at equal times, read in `M_i`. -/
theorem probability_congr {v w : limitTimes (S.T i)} (h : v = w) :
    (((S.μ i).probability v : Measure ((S.rowFlow i).Slice v)) : Measure (S.M i)) =
      (((S.μ i).probability w : Measure ((S.rowFlow i).Slice w)) : Measure (S.M i)) := by
  subst h
  rfl

end SmoothSeq.RowRescale

open SmoothSeq.ParabolicRescaleRow SmoothSeq.RowRescale

/-- **Child (a2-iii-v) of (a2-iii): the slice identification is the identity of `M_i`.** For
`t ∈ (-λ² T_i, 0)` and `x ∈ supp μ'_t`, the point of `M_i` under `sliceIso t x ∈
λ (supp μ_{i, λ⁻² t})` is the point of `M_i` under `x`.

In TeX: $\phi_t(x) = x$ as points of $M_i$.

*Why true:* by definition. `sliceIso t x` is `ScaledMetric.mk ⟨x, _⟩` (the inclusion of
`supp μ'_t` into `M_i`, the identity `midIso`, and the inverse of the inclusion of `supp
μ_{i, λ⁻² t} = M_i`), so `rval` of it is `x`; the elaborator accepts `rfl`, but the kernel check
of that `rfl` timed out (J403, it compares the projections out of the two different support
subtypes before unfolding). A proof should avoid that comparison, e.g. by building `sliceIso`
with an explicit `toFun x := ScaledMetric.mk ⟨qval t x, _⟩`.
*Size:* 5–30 lines (implementational, no mathematics). -/
def SliceIsoValStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ) (t : limitTimes (lifespan S lam i))
    (x : (ofConjugateHeatFlowSupport (conj S lam i)).flow.Slice t),
    rval S lam i (post S lam i t) (sliceIso S lam i t x) = qval S lam i t x

namespace SmoothSeq.RowRescale

open SmoothSeq.ParabolicRescaleRow

variable {n : ℕ} [NeZero n] (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ)

/-- **The support identification (a2-iii)** for the row `i` of `S` at scale `λ`, over child
(a2-iii-v). -/
def supportIdent (hval : SliceIsoValStatement n) :
    PairParabolicIdent (ofConjugateHeatFlowSupport (conj S lam i)) (S.pair i) lam where
  subset_rescale := times_subset S lam i
  iso :=
    { slice := fun t => sliceIso S lam i t
      map_kernel := fun s t hst x => by
        apply (rval_measurableEmbedding S lam i (post S lam i s)).map_injective
        refine (Measure.map_map (rval_measurableEmbedding S lam i _).measurable
          (sliceIso S lam i s).continuous.measurable).trans ?_
        refine (congrArg (fun f => Measure.map f _) (funext (hval S lam i s))).trans ?_
        refine (qval_kernel S lam i hst x).trans ?_
        refine Eq.trans ?_ (rval_kernel S lam i (s := post S lam i s) (t := post S lam i t) hst
          (ScaledMetric.val (sliceIso S lam i t x))).symm
        have ht : ((parabolicPreTime (post S lam i t) : limitTimes (S.T i)) : ℝ) =
            (t : ℝ) / (lam : ℝ) ^ 2 :=
          congrArg Subtype.val (parabolicPreTime_post S lam i t)
        have hs : ((parabolicPreTime (post S lam i s) : limitTimes (S.T i)) : ℝ) =
            (s : ℝ) / (lam : ℝ) ^ 2 :=
          congrArg Subtype.val (parabolicPreTime_post S lam i s)
        have hp : toM S i (ScaledMetric.val (sliceIso S lam i t x)).val = qval S lam i t x :=
          hval S lam i t x
        have key : ∀ {a a' : ℝ} {p p' : S.M i} {b b' : ℝ}, a = a' → p = p' → b = b' →
            conjugateKernelMeasure (S.g i) (S.K i) a p b =
              conjugateKernelMeasure (S.g i) (S.K i) a' p' b' := by
          rintro a a' p p' b b' rfl rfl rfl
          rfl
        exact key ht.symm hp.symm hs.symm }
  map_probability t := by
    apply (rval_measurableEmbedding S lam i (post S lam i t)).map_injective
    refine (Measure.map_map (rval_measurableEmbedding S lam i _).measurable
      (sliceIso S lam i t).continuous.measurable).trans ?_
    refine (congrArg (fun f => Measure.map f _) (funext (hval S lam i t))).trans ?_
    refine (qval_probability S lam i t).trans ?_
    refine Eq.trans ?_ (rval_probability S lam i (post S lam i t)).symm
    exact probability_congr S i (parabolicPreTime_post S lam i t).symm

end SmoothSeq.RowRescale

open SmoothSeq.RowRescale

/-- **(a2-iii) over its child (a2-iii-v)** (`RowRescaleSupportIdentStatement`): the support pair
of `μ'_t = μ_{i, λ⁻² t}` is parabolically identified with `S.pair i` by the identity of `M_i`. -/
theorem rowRescaleSupportIdent_of_sliceIsoVal (n : ℕ) [NeZero n]
    (hval : SliceIsoValStatement n) : RowRescaleSupportIdentStatement n := by
  intro S lam _ i
  exact ⟨supportIdent S lam i hval⟩

/-- **Minkowski (F) over CSR(n,4) and (a2-iii-v)** (the ConeALE 2.16′ / 2.18 Minkowski input). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_canonicalSplittingRegularityFour_of_sliceIsoVal
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hval : ∀ (n : ℕ) [NeZero n], SliceIsoValStatement n) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_supportIdent hcsr fun n _ =>
    rowRescaleSupportIdent_of_sliceIsoVal n (hval n)

end RicciFlow.Bamler.Structure
