/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartLiftSplit
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-! # Child (L1) of the chart lift, proved: local inverses of the almost Euclidean charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The statement is `WeakBckwdsDevChartInverseStatement`
(`WeakBckwdsDevChartLiftSplit.lean`).

* `weakBckwdsDev_injective_of_coeff`: a linear map whose Gram coefficients in the standard
  basis are within `ε` of `δ`, with `n ε < 1`, is injective;
* `weakBckwdsDevChartInverse` proves (L1): on `B(0, ρ) ⊆ Uⱼ` (eventually) the order-`0` part of
  `EuclideanChartsConverge` with `ε = 1/(2(n + 1))` makes `dψⱼ` injective, hence invertible
  (`finrank E = n`); the manifold inverse function theorem and injectivity on `Uⱼ` give a
  partial diffeomorphism from `B(0, ρ)` onto `ψⱼ(B(0, ρ))`, whose inverse is `invFunOn`.

`weakBckwdsDevChartLift` is then (L), proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Injectivity from almost orthonormal coefficients.** If the coefficients
`G(L eₐ, L e_b)` are within `ε` of `δ_ab` and `n ε < 1`, then `L` is injective: `L v = 0` gives
`∑_b v_b G(L e_b, L eₐ) = 0`, so `|vₐ| ≤ ε ∑_b |v_b|`, and summing, `∑ |vₐ| ≤ n ε ∑ |vₐ|`. -/
theorem weakBckwdsDev_injective_of_coeff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (G : F →L[ℝ] F →L[ℝ] ℝ)
    {ε : ℝ} (hε : (n : ℝ) * ε < 1)
    (hcoef : ∀ a b : Fin n, |G (L (EuclideanSpace.single a 1)) (L (EuclideanSpace.single b 1)) -
      if a = b then 1 else 0| ≤ ε) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have hv' : v = ∑ b, v b • EuclideanSpace.single b (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hsum : ∀ a : Fin n,
      ∑ b, v b * G (L (EuclideanSpace.single b 1)) (L (EuclideanSpace.single a 1)) = 0 := by
    intro a
    have h := congrArg (fun w => G w (L (EuclideanSpace.single a 1))) hv
    simp only [map_zero, _root_.zero_apply] at h
    rw [hv', map_sum, map_sum, _root_.sum_apply] at h
    simpa only [map_smul, _root_.smul_apply, smul_eq_mul] using h
  have hle : ∀ a, |v a| ≤ ε * ∑ b, |v b| := by
    intro a
    have h1 : v a = ∑ b, v b * ((if b = a then 1 else 0) -
        G (L (EuclideanSpace.single b 1)) (L (EuclideanSpace.single a 1))) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsum a, sub_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_sub_comm]
    exact hcoef b a
  have hs : ∑ a, |v a| ≤ n * ε * ∑ b, |v b| := by
    calc ∑ a, |v a| ≤ ∑ _a : Fin n, ε * ∑ b, |v b| := Finset.sum_le_sum fun a _ => hle a
      _ = n * ε * ∑ b, |v b| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hnn : 0 ≤ ∑ a, |v a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have h0 : ∑ a, |v a| = 0 := by nlinarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg (v a)).1 h0
  ext a
  simpa using hz a (Finset.mem_univ a)

/-- **(L1) holds.** See the module docstring. -/
theorem weakBckwdsDevChartInverse : WeakBckwdsDevChartInverseStatement.{u} E := by
  intro n hdim Z T p U ψ hch ρ
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hnε : (n : ℝ) * ε < 1 := by
    rw [hεdef, mul_one_div, div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ),
    hch.2.2.2 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) 0 ε hε] with j hU hcoef
  have hS : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := Metric.isOpen_ball
  have hSU : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ U j :=
    Metric.ball_subset_closedBall.trans hU
  have hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (ψ j)
      (Metric.ball 0 ρ) := (hch.2.2.1 j).1.mono hSU
  have hinj : InjOn (ψ j) (Metric.ball 0 ρ) := (hch.2.2.1 j).2.1.mono hSU
  have hinv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ j) x).IsInvertible := by
    intro x hx
    have hi : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ j) x) := by
      refine weakBckwdsDev_injective_of_coeff _
        (((Z j).data.S.base.metric (T j)).inner (ψ j x)) hnε fun a b => ?_
      have h := hcoef x (Metric.ball_subset_closedBall hx) a b
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
      rw [finrank_euclideanSpace_fin, hdim]
    exact ⟨((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ j)
      x).toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩
  have hloc := hsm.isLocalDiffeomorphOn_of_isInvertible_mfderiv hS (by simp) hinv
  obtain ⟨d, hds, hdt, hdf⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn hS hloc hinj
  refine ⟨hdt ▸ d.open_target, ?_⟩
  have h1 := d.contMDiffOn_invFun
  rw [hdt] at h1
  refine h1.congr fun y hy => ?_
  have hy' : y ∈ d.target := by rw [hdt]; exact hy
  have hmem : d.invFun y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    rw [← hds]
    exact d.map_target' hy'
  have hright : ψ j (d.invFun y) = y := by
    have h2 := d.right_inv' hy'
    rwa [show d.toFun = ψ j from hdf] at h2
  have hex : ∃ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ψ j a = y :=
    ⟨_, hmem, hright⟩
  exact hinj (Function.invFunOn_mem hex) hmem ((Function.invFunOn_eq hex).trans hright.symm)

/-- **(L) holds**, over the proved (L1). -/
theorem weakBckwdsDevChartLift : WeakBckwdsDevChartLiftStatement.{u} E :=
  weakBckwdsDevChartLift_of_inverse weakBckwdsDevChartInverse

/-- **(B5-core) over (T) alone.** -/
theorem weakBckwdsDevChartTransferCore_of_varyingTarget
    (hT : WeakBckwdsDevVaryingTargetTransferStatement) :
    WeakBckwdsDevChartTransferCoreStatement.{u} E :=
  weakBckwdsDevChartTransferCore_of_children weakBckwdsDevChartLift hT

/-- **(B5) over (T) alone.** -/
theorem weakBckwdsDevChartTransfer_of_varyingTarget
    (hT : WeakBckwdsDevVaryingTargetTransferStatement) :
    WeakBckwdsDevChartTransferStatement.{u} E :=
  weakBckwdsDevChartTransfer_of_core (weakBckwdsDevChartTransferCore_of_varyingTarget hT)

end RicciFlow.Bamler.Structure
