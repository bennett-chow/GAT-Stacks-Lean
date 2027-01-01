/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FrozenMetricLieSplit
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # (A-i-1b-sym) the symmetry lemma along the gradient flow (Theorem 15.69), proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
`Thm1569FlowSymmetryLemmaStatement` (`Thm1569FrozenMetricLieSplit.lean`) is proved here
(`thm1569FlowSymmetryLemma`), hence `hmass′` (Theorem 15.69 backward cutoff mass) holds
unconditionally (`thm1569BackwardCutoffMass'_proved`).

Proof. Let `c` be the chart line through `y` with velocity `w` and `f(u, v) = Φ((s, c u), v)`.
The library commutation lemma `covDerivAlong_commute_transverse_longitudinal_of_variation`
(for the frozen metric `h = g_{s+t}`) identifies `D_v ∂_u f |_{(0,t)}` (our `D_r V |_t`) with
`D_u ∂_v f |_{(0,t)}`. Near `u = 0` the longitudinal velocity is
`∂_v f(u, t) = X(f(u, t))`, `X = -∇_h F_{s+t}` (the time `s + t` field: the flow field is
`X_{s+v}` but only `v = t` enters), so `covDerivAlong_eq_leviCivita_of_eventuallyEq` gives
`∇^h_{∂_u f(0,t)} X`, and `∂_u f(0, v) = d_y Φ_v w` by the chain rule.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The chart line `u ↦ φ_y⁻¹(φ_y(y) + u w₀)` is a smooth curve through `y` with velocity `w`. -/
theorem thm1569_exists_chartLine {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (y : M) (w : TangentSpace (𝓡 d) y) :
    ∃ c : ℝ → M, c 0 = y ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) ∞ c 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
  set φ := extChartAt (𝓡 d) y
  set e := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) y
  have hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) y).source := mem_chart_source _ y
  have hyb : y ∈ e.baseSet := mem_baseSet_trivializationAt _ _ y
  set w₀ : EuclideanSpace ℝ (Fin d) := e.continuousLinearMapAt ℝ y w
  have hsymmS : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞ φ.symm (φ y + (0 : ℝ) • w₀) := by
    rw [zero_smul, add_zero]
    exact (contMDiffOn_extChartAt_symm (I := 𝓡 d) (n := ∞) y).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 d) y).mem_nhds (mem_extChartAt_target y))
  have hl : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun t : ℝ => φ y + t • w₀) 0 :=
    contMDiffAt_const.add (contMDiffAt_id.smul contMDiffAt_const)
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun t : ℝ => φ y + t • w₀) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w₀) := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w₀).const_add (φ y)
    rw [one_smul] at this
    exact this.hasFDerivAt
  have hmd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) φ.symm (φ y + (0 : ℝ) • w₀) =
      e.symmL ℝ y := by
    have h := TangentBundle.symmL_trivializationAt (I := 𝓡 d) hy
    rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h
    rw [zero_smul, add_zero]
    exact h.symm
  refine ⟨fun t => φ.symm (φ y + t • w₀), ?_, hsymmS.comp 0 hl, ?_⟩
  · simp only [zero_smul, add_zero]
    exact φ.left_inv (mem_extChartAt_source y)
  · refine ((hsymmS.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hline).congr_mfderiv ?_
    ext1
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) φ.symm (φ y + (0 : ℝ) • w₀)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w₀) 1) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) 1
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, one_smul, hmd]
    exact e.symmL_continuousLinearMapAt hyb w

/-- **(A-i-1b-sym) proved**: the symmetry lemma along the gradient flow. -/
theorem thm1569FlowSymmetryLemma : Thm1569FlowSymmetryLemmaStatement.{u} := by
  intro d M _ _ _ _ _ g J F hJo _hRF hFs W ε Φ hWo _hΦ0 hΦ hΦs s y hy w t ht
  obtain ⟨c, hc0, hcS, hcD⟩ := thm1569_exists_chartLine y w
  subst hc0
  have hst : s + t ∈ J := (hΦ (s, c 0) hy t ht).1.1
  have hFat : ∀ x : M, ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ (F (s + t)) x := fun x =>
    ContMDiffAt.comp (g := fun z : ℝ × M => F z.1 z.2) (f := fun x : M => (s + t, x)) x
      (hFs.contMDiffAt ((hJo.prod isOpen_univ).mem_nhds ⟨hst, mem_univ x⟩))
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hXd : ∀ x : M,
      MDiffAt (T% fun x : M => -gradientFun (g (s + t)) (F (s + t)) x) x := fun x =>
    mdifferentiableAt_neg_section
      ((gradientFun_contMDiffAt (g (s + t)) (hFat x)).mdifferentiableAt (by simp))
  -- the two-parameter variation `(u, v) ↦ Φ((s, c u), v)`
  have hΦsAt : ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun v : (ℝ × M) × ℝ => Φ v.1 v.2) ((s, c 0), t) :=
    hΦs.contMDiffAt ((hWo.prod isOpen_Ioo).mem_nhds ⟨hy, ht⟩)
  have hΨ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun p : ℝ × ℝ => Φ (s, c p.1) p.2) (0, t) :=
    ContMDiffAt.comp (g := fun v : (ℝ × M) × ℝ => Φ v.1 v.2)
      (f := fun p : ℝ × ℝ => ((s, c p.1), p.2)) (0, t) hΦsAt
      ((contMDiffAt_const.prodMk (hcS.comp (0, t) contMDiffAt_fst)).prodMk contMDiffAt_snd)
  have hΨ2 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 d) 2
      (fun p : ℝ × ℝ => Φ (s, c p.1) p.2) p :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hΨ.of_le (by simp))
  have hslice_u : ∀ᶠ s' in 𝓝 (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) 2 (fun v : ℝ => Φ (s, c s') v) t := by
    have h1 : Tendsto (fun s' : ℝ => (s', t)) (𝓝 0) (𝓝 ((0 : ℝ), t)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [h1.eventually hΨ2] with s' hs'
    exact ContMDiffAt.comp (g := fun p : ℝ × ℝ => Φ (s, c p.1) p.2)
      (f := fun v : ℝ => (s', v)) t hs' (contMDiffAt_const.prodMk contMDiffAt_id)
  have hslice_v : ∀ᶠ v in 𝓝 t,
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) 2 (fun u : ℝ => Φ (s, c u) v) 0 := by
    have h1 : Tendsto (fun v : ℝ => ((0 : ℝ), v)) (𝓝 t) (𝓝 ((0 : ℝ), t)) :=
      (continuous_const.prodMk continuous_id).tendsto t
    filter_upwards [h1.eventually hΨ2] with v hv
    exact ContMDiffAt.comp (g := fun p : ℝ × ℝ => Φ (s, c p.1) p.2)
      (f := fun u : ℝ => (u, v)) 0 hv (contMDiffAt_id.prodMk contMDiffAt_const)
  have hF2 : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => extChartAt (𝓡 d) (Φ (s, c 0) t) (Φ (s, c p.1) p.2)) (0, t) := by
    have hext : ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2
        (extChartAt (𝓡 d) (Φ (s, c 0) t)) (Φ (s, c 0) t) := contMDiffAt_extChartAt
    have hcomp := hext.comp (0, t) hΨ2.self_of_nhds
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcomp
  have hcomm := covDerivAlong_commute_transverse_longitudinal_of_variation (I := 𝓡 d) (g (s + t))
    (fun u v => Φ (s, c u) v) t hF2 hslice_u hslice_v
    (hslice_v.self_of_nhds.continuousAt) (hslice_u.self_of_nhds.continuousAt)
  beta_reduce at hcomm
  -- the transverse velocity is `d_y Φ_v w`
  have hvel : ∀ v ∈ Ioo (-ε) ε, mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun u => Φ (s, c u) v) 0 (1 : ℝ) =
      mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) v) (c 0) w := by
    intro v hv
    have hq : MDifferentiableAt (𝓡 d) (𝓡 d) (fun q => Φ (s, q) v) (c 0) :=
      (ContMDiffAt.comp (g := fun v : (ℝ × M) × ℝ => Φ v.1 v.2) (f := fun q : M => ((s, q), v))
        (c 0) (hΦs.contMDiffAt ((hWo.prod isOpen_Ioo).mem_nhds ⟨hy, hv⟩))
        ((contMDiffAt_const.prodMk contMDiffAt_id).prodMk contMDiffAt_const)).mdifferentiableAt
        (by simp)
    have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun u => Φ (s, c u) v) 0 =
        (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) v) (c 0)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
      (hq.hasMFDerivAt.comp 0 hcD).mfderiv
    rw [h]
    exact congrArg (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) v) (c 0)) (one_smul ℝ w)
  have hA : covDerivAlong (I := 𝓡 d) (g (s + t)) (fun v => Φ (s, c 0) v)
        (fun v => mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun u => Φ (s, c u) v) 0 (1 : ℝ)) t =
      covDerivAlong (I := 𝓡 d) (g (s + t)) (Φ (s, c 0))
        (fun r => mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) (c 0) w) t := by
    apply covDerivAlong_congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
    exact hvel v hv
  -- the longitudinal velocity is the time-`(s + t)` field `X` along the transverse curve
  have hB : covDerivAlong (I := 𝓡 d) (g (s + t)) (fun u => Φ (s, c u) t)
        (fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun v => Φ (s, c u) v) t (1 : ℝ)) 0 =
      covDerivAlong (I := 𝓡 d) (g (s + t)) (fun u => Φ (s, c u) t)
        (fun u => -gradientFun (g (s + t)) (F (s + t)) (Φ (s, c u) t)) 0 := by
    apply covDerivAlong_congr_of_eventuallyEq
    have hcW : ∀ᶠ u in 𝓝 (0 : ℝ), (s, c u) ∈ W :=
      (continuousAt_const.prodMk hcS.continuousAt).preimage_mem_nhds (hWo.mem_nhds hy)
    filter_upwards [hcW] with u hu
    have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun v => Φ (s, c u) v) t =
        (1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g (s + t)) (F (s + t)) (Φ (s, c u) t)) :=
      (hΦ (s, c u) hu t ht).2.mfderiv
    rw [h]
    exact one_smul ℝ _
  have hC := covDerivAlong_eq_leviCivita_of_eventuallyEq (I := 𝓡 d) (g (s + t))
    (fun u => Φ (s, c u) t) 0 (hslice_v.self_of_nhds.of_le (by norm_num))
    (X := fun x : M => -gradientFun (g (s + t)) (F (s + t)) x) (hXd _) (EventuallyEq.refl _ _)
  rw [← hA, ← hcomm, hB, hC, hvel t ht]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`hmass′` (Theorem 15.69 backward cutoff mass), unconditional**: (A-i-1b-sym) is proved. -/
theorem thm1569BackwardCutoffMass'_proved {n Δ : ℕ} :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_flowSymmetryLemma E thm1569FlowSymmetryLemma

end RicciFlow.Bamler.Structure
