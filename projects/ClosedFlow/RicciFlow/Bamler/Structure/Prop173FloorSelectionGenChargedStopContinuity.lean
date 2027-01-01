/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartup
import Mathlib.Topology.Order.Lattice

/-! # Continuity of the `k`-coordinate stopping defect in the radius

Bamler III, arXiv:2009.03243v2, the stopping radius (line 6766). The defect
`splitStoppingDefectGen` of an original row is continuous in the radius on every compact
positive range whose windows lie in the smooth band of the coordinates (as
`IsSolutionOn.continuousOn_twoCoordinateStoppingDefect` for `Fin 2`). A positive value at a
small radius then gives a last nonnegative radius, with strict passage above it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- A moving interval integral of a function continuous on a fixed band is continuous. -/
private theorem chargedStop_moving_integral {s d : ℝ} (hsd : s ≤ d) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc s d)) (l w : ℝ → ℝ) (hl : Continuous l) (hw : Continuous w)
    {S : Set ℝ} (he : ∀ r ∈ S, l r ∈ Icc s d ∧ w r ∈ Icc s d) :
    ContinuousOn (fun r => ∫ v in l r..w r, f v) S := by
  let c : ℝ → ℝ := fun v => (projIcc s d hsd v).val
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  let F : ℝ → ℝ → ℝ := fun _ v => f (c v)
  have hF : Continuous (Function.uncurry F) :=
    hf.comp_continuous (hc.comp continuous_snd) (fun q => (projIcc s d hsd q.2).property)
  have hupper := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := s) hF hw
  have hlower := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := s) hF hl
  apply (hupper.sub hlower).continuousOn.congr
  intro r hr
  dsimp only [Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left
    ((hF.uncurry_left r).intervalIntegrable _ _)
    ((hF.uncurry_left r).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv' : v ∈ Icc s d := (uIcc_subset_Icc (he r hr).1 (he r hr).2) hv
  simp only [F, c, projIcc_of_mem hsd hv']

/-- **Continuity of the defect.** On an original row, the `k`-coordinate stopping defect at
`(q, T)` is continuous on `[rlo, rhi]` when the coordinates are smooth on the window band
`[T - rhi², T - σ rlo²]`. -/
theorem ClosedUnitRicciSource.continuousOn_splitStoppingDefectGen {k : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (y : Fin k → ℝ → X.data.M → ℝ) (htime : X.time = 0)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) {T σ rlo rhi : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hrlo : 0 < rlo) (hrange : rlo ≤ rhi)
    (ha : X.kernelStart ≤ T - rhi ^ 2) (hT : T ≤ 0)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (Icc (T - rhi ^ 2) (T - σ * rlo ^ 2) ×ˢ univ))
    (q : X.data.M) :
    ContinuousOn (splitStoppingDefectGen X y T q σ) (Icc rlo rhi) := by
  classical
  let g := X.data.S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let c := T - rhi ^ 2
  let e := T - σ * rlo ^ 2
  let J := Icc c e
  let ν := fun v => conjugateKernelMeasure g K T q v
  have hrhi : 0 < rhi := hrlo.trans_le hrange
  have hsqlo : rlo ^ 2 ≤ rhi ^ 2 := (sq_le_sq₀ hrlo.le hrhi.le).2 hrange
  have hσr : σ * rlo ^ 2 < rlo ^ 2 := by
    have := sq_pos_of_pos hrlo
    nlinarith only [this, hσ.2]
  have hσ0 : 0 < σ * rlo ^ 2 := mul_pos hσ.1 (sq_pos_of_pos hrlo)
  have hce : c < e := by dsimp only [c, e]; linarith only [hσr, hsqlo]
  have heT : e < T := by dsimp only [e]; linarith only [hσ0]
  have hJa : J ⊆ Icc a 0 := Icc_subset_Icc ha (heT.le.trans hT)
  have hJT : J ⊆ Icc a T := Icc_subset_Icc ha heT.le
  have haT : a < T := ha.trans_lt (hce.trans heT)
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, a, K, htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hmetricJ := hg.contMDiffOn.mono (prod_mono hJa Subset.rfl)
  have hpair (i j : Fin k) : ContinuousOn (fun z : ℝ × X.data.M => (g z.1).inner z.2
      (gradientFun (g z.1) (y i z.1) z.2) (gradientFun (g z.1) (y j z.1) z.2)) (J ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetricJ (y i) (y j) (hy i) (hy j)
  have hωc (l : Fin (k + 1)) :
      ContinuousOn (Function.uncurry (splitPrefixJacobianGen X y l)) (J ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => Real.sqrt (Matrix.of (fun i j : Fin l.val =>
      (g z.1).inner z.2
        (gradientFun (g z.1) (splitPrefixCoordinatesGen y l i z.1) z.2)
        (gradientFun (g z.1) (splitPrefixCoordinatesGen y l j z.1) z.2))).det) (J ×ˢ univ)
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact (continuousOn_finsetSum _ fun σ' _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hpair _ _)).sqrt
  have hhess (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M => normSq0S (g z.1) z.2 2
      (hessTensorAt (g z.1) (y i z.1) z.2)) (J ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hce) hmetricJ
      (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hJa.trans hcarrier)) (y i)
      (hy i)
  have hgrad (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2)) (J ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetricJ
      (hy i)).continuousOn.sqrt
  have hHc : ContinuousOn (Function.uncurry (splitHessianWeightGen X y)) (J ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => ∑ l : Fin (k + 1), if 2 ≤ l.val then
      (∑ i : Fin k, if i.val < l.val then
        normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2) else 0) *
      (∑ i : Fin k, if i.val < l.val then
        Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2) ^ (l.val - 2) else 0)
      else 0) (J ×ˢ univ)
    refine continuousOn_finsetSum _ fun l _ => continuousOn_ite_zero _ fun _ => ?_
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact hhess i
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact (hgrad i).pow _
  have hRc : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (g z.1) z.2)
      (J ×ˢ univ) := (contMDiffOn_scalar_of_joint_metric_normed g hmetricJ).continuousOn
  have hAc : ContinuousOn (Function.uncurry (fun v x => |metricScalarAt (g v) x| *
      splitPrefixJacobianGen X y (Fin.last k) v x)) (J ×ˢ univ) :=
    hRc.abs.mul (hωc (Fin.last k))
  have hFc (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (J ×ˢ univ)) :
      ContinuousOn (fun v => ∫ x, F v x ∂ν v) J :=
    hK.continuousOn_conjugate_moving_integral hg haT hT q hJT F hF
  have hmap (factor : ℝ) (hfactor : factor ∈ Icc σ 1) (r : ℝ) (hr : r ∈ Icc rlo rhi) :
      T - factor * r ^ 2 ∈ J := by
    have hsq1 := (sq_le_sq₀ hrlo.le (hrlo.trans_le hr.1).le).2 hr.1
    have hsq2 := (sq_le_sq₀ (hrlo.trans_le hr.1).le hrhi.le).2 hr.2
    have hb1 := mul_le_mul_of_nonneg_right hfactor.2 (sq_nonneg r)
    have hb2 := mul_le_mul_of_nonneg_left hsq1 hσ.1.le
    have hb3 := mul_le_mul_of_nonneg_right hfactor.1 (sq_nonneg r)
    dsimp only [J, c, e]
    constructor <;> nlinarith only [hb1, hb2, hb3, hsq2]
  have hσ1 : σ ∈ Icc σ 1 := ⟨le_rfl, by linarith only [hσ.2]⟩
  have h1 : (1 : ℝ) ∈ Icc σ 1 := ⟨by linarith only [hσ.2], le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc σ 1 := ⟨hσ.2, by norm_num⟩
  let lo := fun r : ℝ => T - r ^ 2
  let up := fun r : ℝ => T - σ * r ^ 2
  let md := fun r : ℝ => T - r ^ 2 / 2
  have hmapl (r : ℝ) (hr : r ∈ Icc rlo rhi) : lo r ∈ J := by
    simpa only [lo, one_mul] using hmap 1 h1 r hr
  have hmapu (r : ℝ) (hr : r ∈ Icc rlo rhi) : up r ∈ J := hmap σ hσ1 r hr
  have hmapm (r : ℝ) (hr : r ∈ Icc rlo rhi) : md r ∈ J := by
    have h := hmap (1 / 2) hhalf r hr
    have e2 : T - 1 / 2 * r ^ 2 = md r := by dsimp only [md]; ring
    rwa [e2] at h
  have hlo : Continuous lo := by dsimp only [lo]; fun_prop
  have hup : Continuous up := by dsimp only [up]; fun_prop
  have hmd : Continuous md := by dsimp only [md]; fun_prop
  have hmoving (F : ℝ → ℝ) (hF : ContinuousOn F J) (v w : ℝ → ℝ) (hv : Continuous v)
      (hw : Continuous w) (hvm : ∀ r ∈ Icc rlo rhi, v r ∈ J)
      (hwm : ∀ r ∈ Icc rlo rhi, w r ∈ J) :
      ContinuousOn (fun r => ∫ t in v r..w r, F t) (Icc rlo rhi) :=
    chargedStop_moving_integral hce.le F hF v w hv hw (fun r hr => ⟨hvm r hr, hwm r hr⟩)
  have hIA := hmoving _ (hFc _ hAc) lo up hlo hup hmapl hmapu
  have hIH := hmoving _ (hFc _ hHc) lo up hlo hup hmapl hmapu
  have hdrop (l : Fin (k + 1)) := ((hFc _ (hωc l)).comp hlo.continuousOn hmapl).sub
    ((hFc _ (hωc l)).comp hup.continuousOn hmapu)
  have hden (l : Fin (k + 1)) := hmoving _ (hFc _ (hωc l)) lo md hlo hmd hmapl hmapm
  have hinf : ContinuousOn (fun r => ⨅ l : Fin (k + 1), ∫ v in lo r..md r,
      ∫ x, splitPrefixJacobianGen X y l v x ∂ν v) (Icc rlo rhi) := by
    have h := ContinuousOn.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
      (fun l _ => hden l)
    refine h.congr fun r _ => ?_
    exact (Finset.inf'_univ_eq_ciInf _).symm
  have hratio : ContinuousOn (fun r : ℝ => σ / r ^ 2) (Icc rlo rhi) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero 2 (ne_of_gt (hrlo.trans_le hr.1)))
  have hsum : ContinuousOn (fun r => ∑ l : Fin (k + 1),
      ((∫ x, splitPrefixJacobianGen X y l (lo r) x ∂ν (lo r)) -
        ∫ x, splitPrefixJacobianGen X y l (up r) x ∂ν (up r))) (Icc rlo rhi) :=
    continuousOn_finsetSum _ fun l _ => hdrop l
  exact (((hIA.add (hIH.const_mul 4)).add hsum).sub (hratio.mul hinf))

/-- **The last nonnegative radius.** A function continuous on `[a, b]` and positive at `a`
has a largest point of `[a, b]` where it is `≥ 0`; it is negative above that point. -/
theorem exists_last_nonneg_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : 0 < f a) :
    ∃ r ∈ Icc a b, 0 ≤ f r ∧ ∀ s ∈ Ioc r b, f s < 0 := by
  let Z := Icc a b ∩ f ⁻¹' Ici 0
  have hZc : IsClosed Z := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset hZc inter_subset_left
  have hne : Z.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha.le⟩
  obtain ⟨r, hrZ, hgreat⟩ := hZ.exists_isGreatest hne
  refine ⟨r, hrZ.1, hrZ.2, fun s hs => ?_⟩
  by_contra hnot
  have hsZ : s ∈ Z := ⟨⟨hrZ.1.1.trans hs.1.le, hs.2⟩, le_of_not_gt hnot⟩
  exact absurd (hgreat hsZ) (not_le_of_gt hs.1)

end RicciFlow.Bamler.Structure
