/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBoundProof
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CurvatureFromJet

/-! # The curvature tensor as a function of the coordinate `2`-jet

## Main results

* `rm04JetFormula d`: the `4`-form on `ℝ^d` whose value on the basis tuple
  `(f_i, f_j, f_k, f_l)` of `chartModelBasis` is the classical coordinate expression
  `∑_{l'} G_{l l'} R^{l'}_{k i j}` (the pinned `jetRiemann`) of a `2`-jet `(G, ∂G, ∂²G)`;
  smooth on `jetDomain d` (`contDiffOn_rm04JetFormula`).
* `chartRm04JetFormula`: `ChartRm04JetFormulaStatement E`, proved. For `Φ` smooth and
  immersive on an open `U` (`d = dim M`), `Φ^* Rm_h (y) = rm04JetFormula d (j²_y Φ^* h)`.
  As for the Ricci tensor (`ricciTensor_pull_eq_ricciJetFormula`): `Rm` is natural under the
  local diffeomorphism `Φ|_U` (`curvCovDeriv_localPull` at order `0`), and in the identity chart
  of `U` the components of `Rm` of the pulled back metric are the jet expression
  (`metricRm04StandardAt_centeredChartBasis_eq_jet`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.HamiltonChart

open _root_.Manifold DifferentialGeometry Bundle DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.ChartRicciGrowth RicciFlow.Analysis.Heat.ChartCurvature
open RicciFlow.Analysis.Heat.ParabolicInterior (MetricJet2)
open RicciFlow.Bamler.Structure.ChartScalar (chartBasisVecFiber_opens_model'
  extChartAt_opens_model_symm' gramPi_smooth')

universe u uE

section Formula

variable (d : ℕ)

/-- The coordinate expression `∑_{l'} G_{s₃ l'} R^{l'}_{s₂ s₀ s₁}` of `Rm(f_{s₀}, f_{s₁}, f_{s₂},
f_{s₃})` in terms of a `2`-jet, in `chartModelBasis`. -/
def rm04JetCoeff (p : MetricJet2 d)
    (s : Fin (0 + 4) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  ∑ l', (toMatJet d p).1 (s 3) l' *
    jetRiemann (chartModelBasis (EuclideanSpace ℝ (Fin d))) (toMatJet d p) (s 2) (s 0) (s 1) l'

/-- The curvature `4`-form as a function of a `2`-jet of bilinear forms on `ℝ^d`. -/
def rm04JetFormula (p : MetricJet2 d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (0 + 4) => EuclideanSpace ℝ (Fin d)) ℝ :=
  ∑ s, rm04JetCoeff d p s • basisProd (chartModelBasis (EuclideanSpace ℝ (Fin d))) s

variable {d}

theorem rm04JetFormula_apply_basis (p : MetricJet2 d)
    (t : Fin (0 + 4) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    rm04JetFormula d p (fun r => chartModelBasis (EuclideanSpace ℝ (Fin d)) (t r)) =
      rm04JetCoeff d p t := by
  classical
  rw [rm04JetFormula, _root_.sum_apply, Finset.sum_eq_single t]
  · rw [_root_.smul_apply, basisProd_apply_basis, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro s' _ hs'
    rw [_root_.smul_apply, basisProd_apply_basis, ite_eq_right hs', smul_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

variable (d)

theorem contDiffOn_rm04JetFormula : ContDiffOn ℝ ∞ (rm04JetFormula d) (jetDomain d) := by
  intro p hp
  have hc : ∀ s, ContDiffAt ℝ ∞ (fun x => rm04JetCoeff d x s) p := by
    intro s
    unfold rm04JetCoeff
    refine ContDiffAt.sum fun l' _ => ContDiffAt.mul ?_ ?_
    · exact ((contDiff_jetVal (E := EuclideanSpace ℝ (Fin d)) (s 3) l').comp
        (contDiff_toMatJet d)).contDiffAt
    · exact (contDiffAt_jetRiemann _ hp _ _ _ _).comp p (contDiff_toMatJet d).contDiffAt
  refine ContDiffAt.contDiffWithinAt ?_
  unfold rm04JetFormula
  exact ContDiffAt.sum fun s _ => (hc s).smul contDiffAt_const

end Formula

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The curvature tensor as a function of the coordinate `2`-jet**
(`ChartRm04JetFormulaStatement E`), proved with `F = rm04JetFormula d`. -/
theorem chartRm04JetFormula : ChartRm04JetFormulaStatement.{u} E := by
  intro d
  refine ⟨rm04JetFormula d, contDiffOn_rm04JetFormula d, ?_⟩
  intro M _ _ _ _ _ h Φ U hd hU hΦ hinj y hy
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  refine cmm_ext_basis (chartModelBasis (EuclideanSpace ℝ (Fin d))) fun s => ?_
  rw [rm04JetFormula_apply_basis]
  set f := chartModelBasis (EuclideanSpace ℝ (Fin d)) with hf
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU⟩
  have : LocallyCompactSpace W := hU.locallyCompactSpace
  let Ψ : W → M := fun x => Φ x
  have hΨ : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    hΦ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (v : EuclideanSpace ℝ (Fin d)) :
      mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ x v = mfderiv (𝓡 d) 𝓘(ℝ, E) Φ x v := by
    have hΦx : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Φ (x : EuclideanSpace ℝ (Fin d)) :=
      ((hΦ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡 d) (𝓡 d)
        (Subtype.val : W → EuclideanSpace ℝ (Fin d)) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hΦx hval
    change mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ ∘ Subtype.val) x v = _
    rw [hc]
    change mfderiv (𝓡 d) 𝓘(ℝ, E) Φ x (mfderiv (𝓡 d) (𝓡 d) Subtype.val x v) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 d) W x v]
  have hloc : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x v v' hvv => hinj x x.2 ((hdΨ x v).symm.trans (hvv.trans (hdΨ x v')))) hdim
  let h' := DifferentialGeometry.localPullMetric h Ψ hloc
  let p : W := ⟨y, hy⟩
  set G := pullbackMetricCoefficients h Φ with hGdef
  -- naturality at order `0`
  have hnat : ∀ m : Fin (0 + 4) → EuclideanSpace ℝ (Fin d),
      curvCovDeriv (I := 𝓡 d) h' 0 p m = chartCurv h Φ 0 y m := by
    intro m
    rw [curvCovDeriv_localPull h Ψ hloc 0 p m]
    change _ = curvCovDeriv (I := 𝓘(ℝ, E)) h 0 (Φ y)
      fun i => mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y (m i)
    simp only [hdΨ]
    rfl
  have h0 := hnat (fun r => f (s r))
  -- `Rm` of the pulled back metric in the identity chart
  have hv : (fun r => f (s r)) =
      vec4 (I := 𝓡 d) (x := p) (f (s 0)) (f (s 1)) (f (s 2)) (f (s 3)) := by
    funext r
    fin_cases r <;> simp [vec4]
  have h1 : curvCovDeriv (I := 𝓡 d) h' 0 p (fun r => f (s r)) =
      metricRm04StandardAt (I := 𝓡 d) h' p (f (s 0)) (f (s 1)) (f (s 2)) (f (s 3)) := by
    rw [hv]
    exact curvCovDeriv_zero_eq_metricRm04StandardAt (I := 𝓡 d) h' p _ _ _ _
  have hcb : ∀ i, centeredChartTangentBasis (I := 𝓡 d) p i = f i := fun i => by
    simp [centeredChartTangentBasis, hf]
    rfl
  have hc := gramPi_smooth' h' p
  have ho := isOpen_extChartAt_target (I := 𝓡 d) p
  have hd2 := hc.fderiv_of_isOpen ho (m := ∞) (by simp)
  have hmem := mem_extChartAt_target (I := 𝓡 d) p
  have h2 := metricRm04StandardAt_centeredChartBasis_eq_jet (I := 𝓡 d) h' p
    ((hc.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp))
    (Filter.eventually_of_mem (ho.mem_nhds hmem) fun z hz =>
      (hc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
    ((hd2.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp)) (s 0) (s 1) (s 2) (s 3)
  simp only [hcb] at h2
  -- the chart Gram matrix is the coefficient Gram matrix of `G`
  have hpe : extChartAt (𝓡 d) p p = y := rfl
  have hgram (z : W) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      chartGramMatrix h' p z l m = G (z : EuclideanSpace ℝ (Fin d)) (f l) (f m) := by
    rw [chartGramMatrix_apply, chartBasisVecFiber_opens_model' W p z l,
      chartBasisVecFiber_opens_model' W p z m]
    refine (DifferentialGeometry.localPullMetric_inner h Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hev : chartGramPi h' p =ᶠ[𝓝 y] coefficientGram G := by
    have ht := extChartAt_target_mem_nhds (I := 𝓡 d) p
    rw [hpe] at ht
    filter_upwards [ht] with y' hy'
    funext l m
    rw [chartGramPi_apply, DifferentialGeometry.Geometry.Operator.chartGramOnE_def, hgram,
      extChartAt_opens_model_symm' W p hy', coefficientGram_apply]
  have hP := contDiffOn_pullback_metric_coefficients h hU hΦ
  have hdiff : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ G y' :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun y' hy' =>
      (hP.contDiffAt (hU.mem_nhds hy')).differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ G) y :=
    ((hP.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)
  have hjet : jet2 (chartGramPi h' p) (extChartAt (𝓡 d) p p) = toMatJet d (jet2 G y) := by
    rw [hpe, jet2_congr_of_eventuallyEq hev, jet2_coefficientGram_eq hdiff hdiff2]
  rw [← h0, h1, h2, hjet]
  unfold rm04JetCoeff
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [hgram p]
  rfl

end RicciFlow.Analysis.Heat.HamiltonChart
