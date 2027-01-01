/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.ChartGram
import RicciFlow.Analysis.Calculus.BilinearConvergence
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Coordinate forms of metrics in a manifold chart and their convergence

Generic support for `LimitRowGlueSliceMetric` (Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
`Thm_smooth_convergence`, Theorem 9.31; journal Theorem 9.21(a), metric line): intrinsic
`C^∞` convergence of metrics (`MetricCInfConvergenceOnCompacts`, the form of
`MetricTendsto`) gives `C^∞` convergence of their coordinate forms in a fixed chart.

* `lrsmForm h α u`: the bilinear form `Σ_{ij} h_{ij}(u) e^i ⊗ e^j` on the model space, with
  `h_{ij} = chartGramOnE h α i j` the Gram coefficients of `h` in the chart at `α` and `e^i`
  the dual basis of `chartModelBasis`;
* `inner_mfderiv_extChartAt_symm`: on the chart target, `h(D e⁻¹ v, D e⁻¹ w) = lrsmForm h α u v w`;
* `lrsmForm_convergence`: intrinsic convergence gives `C^∞` convergence of `lrsmForm`
  (`metric_convergence_chartGram`, `mapCInf_bilinear_of_basis_entries`);
* `mapCInf_eval_prod`: convergence of bilinear-form valued maps gives convergence of their
  evaluations `(z, v, w) ↦ Φ z v w`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Bamler.Structure

/-! ## Evaluation of bilinear-form valued maps -/

section Eval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Evaluation of a bilinear form at a pair of vectors. -/
def lrsmEval (r : (F →L[ℝ] F →L[ℝ] ℝ) × (F × F)) : ℝ := r.1 r.2.1 r.2.2

/-- **Evaluation of convergent bilinear-form valued maps**: if `Φ k → Φ∞` in `C^∞` on compacta
of `U`, then `(z, v, w) ↦ Φ k z v w → Φ∞ z v w` in `C^∞` on compacta of `U × F × F`. -/
theorem mapCInf_eval_prod {U : Set F} (hU : IsOpen U) {Φ : ℕ → F → F →L[ℝ] F →L[ℝ] ℝ}
    {Φinf : F → F →L[ℝ] F →L[ℝ] ℝ} (h : MapCInfConvergenceOnCompacts U Φ Φinf)
    (hc : ∀ k, ContDiffOn ℝ ∞ (Φ k) U) (hinf : ContDiffOn ℝ ∞ Φinf U) :
    MapCInfConvergenceOnCompacts (U ×ˢ (univ ×ˢ univ))
      (fun k (q : F × F × F) => Φ k q.1 q.2.1 q.2.2) (fun q => Φinf q.1 q.2.1 q.2.2) := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have hU' : IsOpen (U ×ˢ (univ ×ˢ univ) : Set (F × F × F)) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hfst : ContDiffOn ℝ ∞ (fun q : F × F × F => q.1) (U ×ˢ (univ ×ˢ univ)) := contDiffOn_fst
  have hmfst : MapsTo (fun q : F × F × F => q.1) (U ×ˢ (univ ×ˢ univ)) U := fun q hq => hq.1
  have h1 := h.precomp hU' hU hfst hmfst hc hinf
  have h2 := mapCInfConvergence_prodMk hU' h1
    (mapCInfConvergence_const (U := U ×ˢ (univ ×ˢ univ)) (fun q : F × F × F => q.2))
    (fun k => (hc k).comp hfst hmfst) (hinf.comp hfst hmfst) (fun _ => contDiffOn_snd)
    contDiffOn_snd
  have hev : ContDiff ℝ ∞ (lrsmEval (F := F)) :=
    (contDiff_fst.clm_apply (contDiff_fst.comp contDiff_snd)).clm_apply
      (contDiff_snd.comp contDiff_snd)
  have : FiniteDimensional ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
  have : FiniteDimensional ℝ ((F →L[ℝ] F →L[ℝ] ℝ) × (F × F)) := inferInstance
  have hB0 : MapCInfConvergenceOnCompacts (univ : Set ((F →L[ℝ] F →L[ℝ] ℝ) × (F × F)))
      (fun _ => lrsmEval (F := F)) lrsmEval := mapCInfConvergence_const _
  have h3 : MapCInfConvergenceOnCompacts (U ×ˢ (univ ×ˢ univ))
      (fun k (q : F × F × F) => lrsmEval (Φ k q.1, q.2))
      (fun q => lrsmEval (Φinf q.1, q.2)) :=
    MapCInfConvergenceOnCompacts.comp_of_finiteDimensional hU' isOpen_univ h2 hB0
      (fun k => ((hc k).comp hfst hmfst).prodMk contDiffOn_snd)
      ((hinf.comp hfst hmfst).prodMk contDiffOn_snd) (fun _ => hev.contDiffOn) hev.contDiffOn
      (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  exact h3

end Eval

/-! ## Coordinate forms in a chart -/

section Form

variable {d : ℕ} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M'] [IsManifold (𝓡 d) ∞ M']

/-- The coordinate dual functional `v ↦ (chartModelBasis F).repr v i`. -/
def lrsmCoord (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((chartModelBasis (EuclideanSpace ℝ (Fin d))).coord i)

theorem lrsmCoord_apply (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))
    (v : EuclideanSpace ℝ (Fin d)) :
    lrsmCoord i v = (chartModelBasis (EuclideanSpace ℝ (Fin d))).repr v i := rfl

/-- **The coordinate form of a metric in the chart at `α`**:
`Σ_{ij} h_{ij}(u) e^i ⊗ e^j`, `h_{ij} = chartGramOnE h α i j`. -/
def lrsmForm (h : SmoothRiemannianMetric (𝓡 d) M') (α : M') (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i, ∑ j, chartGramOnE h α i j u • (lrsmCoord i).smulRight (lrsmCoord j)

theorem lrsmForm_apply (h : SmoothRiemannianMetric (𝓡 d) M') (α : M')
    (u v w : EuclideanSpace ℝ (Fin d)) :
    lrsmForm h α u v w = ∑ i, ∑ j, chartGramOnE h α i j u *
      ((chartModelBasis (EuclideanSpace ℝ (Fin d))).repr v i *
        (chartModelBasis (EuclideanSpace ℝ (Fin d))).repr w j) := by
  simp only [lrsmForm, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, lrsmCoord_apply]

theorem lrsmForm_basis (h : SmoothRiemannianMetric (𝓡 d) M') (α : M')
    (u : EuclideanSpace ℝ (Fin d)) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    lrsmForm h α u (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
      (chartModelBasis (EuclideanSpace ℝ (Fin d)) j) = chartGramOnE h α i j u := by
  rw [lrsmForm_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem lrsmForm_contDiffOn (h : SmoothRiemannianMetric (𝓡 d) M') (α : M') :
    ContDiffOn ℝ ∞ (lrsmForm h α) (extChartAt (𝓡 d) α).target := by
  unfold lrsmForm
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact (chartGramOnE_contDiffOn h α i j).smul contDiffOn_const

/-- The chart basis vectors are the images of the model basis under the differential of the
inverse chart. -/
theorem chartBasisVecFiber_eq_mfderiv_extChartAt_symm (α : M')
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ (extChartAt (𝓡 d) α).target)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    chartBasisVecFiber (I := 𝓡 d) α i ((extChartAt (𝓡 d) α).symm u) =
      mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) α).symm u
        (chartModelBasis (EuclideanSpace ℝ (Fin d)) i) := by
  have hrange : Set.range (𝓡 d) ∈ 𝓝 u := by simp
  have hsource : (extChartAt (𝓡 d) α).symm u ∈ (chartAt (EuclideanSpace ℝ (Fin d)) α).source :=
    by simpa only [extChartAt_source] using (extChartAt (𝓡 d) α).map_target hu
  rw [chartBasisVecFiber, TangentBundle.symmL_trivializationAt hsource,
    (extChartAt (𝓡 d) α).right_inv hu, mfderivWithin_of_mem_nhds hrange]
  rfl

/-- Expansion of a bilinear form composed with a linear map in a basis. -/
theorem bilin_expand {ι : Type*} [Fintype ι]
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d))) (v w : EuclideanSpace ℝ (Fin d)) :
    B (L v) (L w) = ∑ i, ∑ j, B (L (b i)) (L (b j)) * (b.repr v i * b.repr w j) := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **A metric in the chart at `α`**: on the chart target,
`h(D e⁻¹ v, D e⁻¹ w) = lrsmForm h α u v w`. -/
theorem inner_mfderiv_extChartAt_symm (h : SmoothRiemannianMetric (𝓡 d) M') (α : M')
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ (extChartAt (𝓡 d) α).target)
    (v w : EuclideanSpace ℝ (Fin d)) :
    h.inner ((extChartAt (𝓡 d) α).symm u)
      (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) α).symm u v)
      (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) α).symm u w) = lrsmForm h α u v w := by
  rw [lrsmForm_apply]
  refine (bilin_expand (h.inner ((extChartAt (𝓡 d) α).symm u))
    (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) α).symm u)
    (chartModelBasis (EuclideanSpace ℝ (Fin d))) v w).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chartGramOnE_def, chartGramMatrix_apply, chartBasisVecFiber_eq_mfderiv_extChartAt_symm α hu i,
    chartBasisVecFiber_eq_mfderiv_extChartAt_symm α hu j]
  rfl

/-- **The coordinate form of a metric read through a map**: if `f = e⁻¹ ∘ θ` near `z`, then
`h(Df v, Df w) = lrsmForm h α (θ z) (Dθ v) (Dθ w)`. -/
theorem inner_mfderiv_eq_lrsmForm {d' : ℕ} (h : SmoothRiemannianMetric (𝓡 d) M') (α : M')
    (f : EuclideanSpace ℝ (Fin d') → M')
    (θ : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin d')} (hf : f =ᶠ[𝓝 z] fun z' => (extChartAt (𝓡 d) α).symm (θ z'))
    (hθ : DifferentiableAt ℝ θ z) (hθt : θ z ∈ (extChartAt (𝓡 d) α).target)
    (v w : EuclideanSpace ℝ (Fin d')) :
    h.inner (f z) (mfderiv (𝓡 d') (𝓡 d) f z v) (mfderiv (𝓡 d') (𝓡 d) f z w) =
      lrsmForm h α (θ z) (fderiv ℝ θ z v) (fderiv ℝ θ z w) := by
  have hrange : Set.range (𝓡 d) ∈ 𝓝 (θ z) := by simp
  have hsymm : MDifferentiableAt (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) α).symm (θ z) :=
    (mdifferentiableWithinAt_extChartAt_symm hθt).mdifferentiableAt hrange
  have hmf : mfderiv (𝓡 d') (𝓡 d) f z =
      (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) α).symm (θ z)).comp (fderiv ℝ θ z) := by
    rw [hf.mfderiv_eq]
    change mfderiv (𝓡 d') (𝓡 d) ((extChartAt (𝓡 d) α).symm ∘ θ) z = _
    rw [mfderiv_comp z hsymm (mdifferentiableAt_iff_differentiableAt.mpr hθ),
      mfderiv_eq_fderiv]
    rfl
  rw [hmf, hf.self_of_nhds]
  exact inner_mfderiv_extChartAt_symm h α hθt _ _

/-- **Intrinsic convergence gives convergence of the coordinate forms** in the chart at `α`. -/
theorem lrsmForm_convergence [T2Space M'] [SigmaCompactSpace M']
    (G : ℕ → SmoothRiemannianMetric (𝓡 d) M') (g₀ R : SmoothRiemannianMetric (𝓡 d) M')
    (hconv : MetricCInfConvergenceOnCompacts G g₀ R) (α : M') :
    MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) α).target (fun n => lrsmForm (G n) α)
      (lrsmForm g₀ α) := by
  apply RicciFlow.Analysis.mapCInf_bilinear_of_basis_entries
    (chartModelBasis (EuclideanSpace ℝ (Fin d))) (isOpen_extChartAt_target α)
    _ _ (fun n => lrsmForm_contDiffOn (G n) α) (lrsmForm_contDiffOn g₀ α)
  intro i j
  have hc := RicciFlow.Geometry.Metric.metric_convergence_chartGram G g₀ R hconv α i j
  simpa only [lrsmForm_basis] using hc

/-- **Pull-backs of convergent coordinate forms by a fixed smooth map** `θ : W₀ → e.target`. -/
theorem mapCInf_lrsmForm_pullback [T2Space M'] [SigmaCompactSpace M'] {d' : ℕ}
    (G : ℕ → SmoothRiemannianMetric (𝓡 d) M') (g₀ : SmoothRiemannianMetric (𝓡 d) M')
    (hconv : MetricCInfConvergenceOnCompacts G g₀ g₀) (α : M')
    {W0 : Set (EuclideanSpace ℝ (Fin d'))} (hW0 : IsOpen W0)
    {θ : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)} (hθc : ContDiffOn ℝ ∞ θ W0)
    (hθmap : MapsTo θ W0 (extChartAt (𝓡 d) α).target) :
    MapCInfConvergenceOnCompacts W0
      (fun k z => pullbackForm (lrsmForm (G k) α (θ z), fderiv ℝ θ z))
      (fun z => pullbackForm (lrsmForm g₀ α (θ z), fderiv ℝ θ z)) := by
  have hB := lrsmForm_convergence G g₀ g₀ hconv α
  have : ProperSpace ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))) :=
    FiniteDimensional.proper ℝ _
  have : ProperSpace (EuclideanSpace ℝ (Fin d)) := FiniteDimensional.proper ℝ _
  exact (mapCInfConvergence_const (U := W0) θ).pullbackForm_comp_fderiv hW0
    (isOpen_extChartAt_target α) hB (fun _ => hθc) hθc (fun n => lrsmForm_contDiffOn (G n) α)
    (lrsmForm_contDiffOn _ α) hθmap (fun _ => hθmap)

theorem contDiffOn_lrsmForm_pullback {d' : ℕ} (h : SmoothRiemannianMetric (𝓡 d) M') (α : M')
    {W0 : Set (EuclideanSpace ℝ (Fin d'))} (hW0 : IsOpen W0)
    {θ : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)} (hθc : ContDiffOn ℝ ∞ θ W0)
    (hθmap : MapsTo θ W0 (extChartAt (𝓡 d) α).target) :
    ContDiffOn ℝ ∞ (fun z => pullbackForm (lrsmForm h α (θ z), fderiv ℝ θ z)) W0 :=
  pullbackForm.contDiff.comp_contDiffOn
    (((lrsmForm_contDiffOn h α).comp hθc hθmap).prodMk (hθc.fderiv_of_isOpen hW0 (by simp)))

/-- **Convergence of coordinate forms read through a fixed smooth map** `θ : W₀ → e.target`:
`(z, v, w) ↦ h^k(θ z)(Dθ v, Dθ w)` converges in `C^∞` on compacta of `W₀ × F × F`. -/
theorem mapCInf_lrsmForm_comp [T2Space M'] [SigmaCompactSpace M'] {d' : ℕ}
    (G : ℕ → SmoothRiemannianMetric (𝓡 d) M') (g₀ : SmoothRiemannianMetric (𝓡 d) M')
    (hconv : MetricCInfConvergenceOnCompacts G g₀ g₀) (α : M')
    {W0 : Set (EuclideanSpace ℝ (Fin d'))} (hW0 : IsOpen W0)
    {θ : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)} (hθc : ContDiffOn ℝ ∞ θ W0)
    (hθmap : MapsTo θ W0 (extChartAt (𝓡 d) α).target) :
    MapCInfConvergenceOnCompacts (W0 ×ˢ (univ ×ˢ univ))
      (fun k q => lrsmForm (G k) α (θ q.1) (fderiv ℝ θ q.1 q.2.1) (fderiv ℝ θ q.1 q.2.2))
      (fun q => lrsmForm g₀ α (θ q.1) (fderiv ℝ θ q.1 q.2.1) (fderiv ℝ θ q.1 q.2.2)) := by
  have hR := mapCInf_eval_prod hW0 (mapCInf_lrsmForm_pullback G g₀ hconv α hW0 hθc hθmap)
    (fun n => contDiffOn_lrsmForm_pullback (G n) α hW0 hθc hθmap)
    (contDiffOn_lrsmForm_pullback g₀ α hW0 hθc hθmap)
  exact hR.congr (hW0.prod (isOpen_univ.prod isOpen_univ))
    (fun k q _ => (pullbackForm_apply _ _ _ _).symm) (fun q _ => (pullbackForm_apply _ _ _ _).symm)

end Form

end RicciFlow.Bamler.Structure
