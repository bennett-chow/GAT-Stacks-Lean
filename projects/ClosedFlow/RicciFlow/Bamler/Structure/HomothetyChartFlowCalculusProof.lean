/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyChartVariationalProof
import RicciFlow.Bamler.Structure.HomothetyChartLieIdentityProof
import RicciFlow.Bamler.Structure.HomothetyFlowCurveLipschitzProof
import RicciFlow.Bamler.Structure.HomothetyFlowCurveUniqueProof
import RicciFlow.Bamler.Structure.ConformalChartGramProof

/-! # Box 2.18: the homothety-flow chain over the chart-flow calculus

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
Chain: (Hv-2) `HomothetyFlowConformalStatement` ⇐ (Cf-2) `HomothetyFlowJacobiInnerStatement` ⇐
(Jc-L) `HomothetyMaxFlowLieDerivStatement` ⇐ (L1) + (L2m) + (L3), with (L2m)
`homothetyChartMetricDiff` (J542) and (L3) over (L2m) (J543) proved, and (L1) over
`HomothetyChartFlowCalculusStatement` (`HomothetyChartVariationalProof.lean`).

* (L3, PROVED) `homothetyChartLieIdentity_proved`.
* Closers over `HomothetyChartFlowCalculusStatement` alone: (L1), (Jc-L), (Cf-2), (Hv-2) and the
  consumers (HD-2), (Sw-cap), (Cp-3), (Dn-2a).
* (PROVED) `homothetyChartFlowCalculus`: (a) `homothetyChartFlow_contDiffAt` (the TauCeti flow is
  smooth on its open domain; compose with `e`, `e⁻¹`);
  (b) `homothetyChartJacobi_eventuallyEq_fderiv` (chain rule for `e ∘ Ψ_σ ∘ e⁻¹`,
  `D e⁻¹(x̃) = id`, `D e(p) = T_{p → y}`); (c)
  `homothetyChartFlow_hasDerivAt_time` (velocity of `σ ↦ Ψ_σ(e⁻¹ u)` read in the chart at `y`).
* Unconditional: `homothetyChartVariational` (L1), `homothetyMaxFlowLieDeriv` (Jc-L),
  `homothetyFlowJacobiInner` (Cf-2), `homothetyFlowConformal` (Hv-2), `coneRadialFlowLocalHalf`
  (HD-2), `homothetyFlowCurveLipschitz` (Cp-3), `coneRadialSweepCapture` (Sw-cap),
  `homothetyFlowVolume` (Dn-2a).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## Links -/

/-- **(L3) `HomothetyChartLieIdentityStatement`, PROVED**: J543's proof over (L2m), with (L2m)
proved by J542. -/
theorem homothetyChartLieIdentity_proved : HomothetyChartLieIdentityStatement :=
  homothetyChartLieIdentity_of_metricDiff homothetyChartMetricDiff

/-- **(Jc-L) over the chart-flow calculus.** -/
theorem homothetyMaxFlowLieDeriv_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    HomothetyMaxFlowLieDerivStatement :=
  homothetyMaxFlowLieDeriv_of_variational_metricDiff
    (homothetyChartVariational_of_flowCalculus h) homothetyChartMetricDiff

/-- **(Cf-2) over the chart-flow calculus.** -/
theorem homothetyFlowJacobiInner_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    HomothetyFlowJacobiInnerStatement :=
  homothetyFlowJacobiInner_of_children (homothetyMaxFlowLieDeriv_of_flowCalculus h)

/-- **(Hv-2) over the chart-flow calculus.** (Cf-1) `homothetyFlowDomainSmooth` is proved. -/
theorem homothetyFlowConformal_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    HomothetyFlowConformalStatement :=
  homothetyFlowConformal_of_children homothetyFlowDomainSmooth
    (homothetyFlowJacobiInner_of_flowCalculus h)

/-- **(HD-2) over the chart-flow calculus.** -/
theorem coneRadialFlowLocalHalf_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    ConeRadialFlowLocalHalfStatement :=
  coneRadialFlowLocalHalf_of_jacobiInner (homothetyFlowJacobiInner_of_flowCalculus h)

/-- **(Cp-3) over the chart-flow calculus.** -/
theorem homothetyFlowCurveLipschitz_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    HomothetyFlowCurveLipschitzStatement :=
  homothetyFlowCurveLipschitz_of_jacobiInner (homothetyFlowJacobiInner_of_flowCalculus h)

/-- **(Sw-cap) over the chart-flow calculus.** -/
theorem coneRadialSweepCapture_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    ConeRadialSweepCaptureStatement :=
  coneRadialSweepCapture_of_jacobiInner (homothetyFlowJacobiInner_of_flowCalculus h)

/-- **(Dn-2a) over the chart-flow calculus.** (Hv-1) `homothetyFlowCurveUnique` and (Hv-3)
`riemannianVolumeConformalImage` are proved. -/
theorem homothetyFlowVolume_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    HomothetyFlowVolumeStatement :=
  homothetyFlowVolume_of_children homothetyFlowCurveUnique
    (homothetyFlowConformal_of_flowCalculus h) riemannianVolumeConformalImage

/-! ## The chart-flow calculus -/

section Calculus

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The derivative of the extended chart at `y`, at a point `p` of its source, is the coordinate
change `T_{p → y}`. -/
theorem mfderiv_extChartAt_apply_eq_tangentCoordChange {y p : M}
    (hp : p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) y) p w =
      tangentCoordChange (𝓡 n) p y p w := by
  have h₁ := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 n) hp
  have h₂ := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := 𝓡 n) hp
  exact congrArg (fun L => L w) (h₁.symm.trans h₂)

/-- **(a)** The chart flow is `C²` (indeed `C^∞`) at `(x̃, 0)`. -/
theorem homothetyChartFlow_contDiffAt [T2Space M] (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M) :
    ContDiffAt ℝ 2 (homothetyChartFlow g f y) (extChartAt (𝓡 n) y y, 0) := by
  have hv := contMDiff_coneRadialHomothetyField g f
  have hsm := TauCeti.contMDiffOn_maximalIntegralCurve (n := (⊤ : ℕ∞)) le_top hv
  have hopen := TauCeti.isOpen_maximalIntegralCurveFlowDomain
    (hv.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
  have hmem : (y, (0 : ℝ)) ∈ TauCeti.maximalIntegralCurveFlowDomain
      (coneRadialHomothetyField g f) := zero_mem_homothetyMaxFlowInterval g f y
  have hflow := hsm.contMDiffAt (hopen.mem_nhds hmem)
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (extChartAt (𝓡 n) y).symm
      (extChartAt (𝓡 n) y y) :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds y)
  have hin : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => ((extChartAt (𝓡 n) y).symm q.1, q.2))
      (extChartAt (𝓡 n) y y, 0) :=
    (hsymm.comp (extChartAt (𝓡 n) y y, (0 : ℝ)) contDiff_fst.contMDiff.contMDiffAt).prodMk
      contDiff_snd.contMDiff.contMDiffAt
  have hmid := hflow.comp_of_eq hin (by simp only [extChartAt_to_inv])
  have hout : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (extChartAt (𝓡 n) y) y :=
    contMDiffAt_extChartAt
  have hall := hout.comp_of_eq hmid
    (show maximalIntegralCurve (coneRadialHomothetyField g f)
        ((extChartAt (𝓡 n) y).symm (extChartAt (𝓡 n) y y)) 0 = y by
      rw [extChartAt_to_inv, homothetyMaxFlow_zero])
  have hcd : ContDiffAt ℝ ∞ (homothetyChartFlow g f y) (extChartAt (𝓡 n) y y, 0) :=
    hall.contDiffAt
  exact contDiffAt_infty.1 hcd 2

/-- `fderiv` and `mfderiv` agree on the model space. -/
theorem fderiv_apply_eq_mfderiv_apply_euclidean
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ F x w = mfderiv (𝓡 n) (𝓡 n) F x w := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- **(b)** Near `σ = 0`, `J_v(σ) = D_u Ψ̃(x̃, σ) v`. -/
theorem homothetyChartJacobi_eventuallyEq_fderiv [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M)
    (v : TangentSpace (𝓡 n) y) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), homothetyChartJacobi g f y v σ =
      fderiv ℝ (fun u => homothetyChartFlow g f y (u, σ)) (extChartAt (𝓡 n) y y) v := by
  have hc := (isMIntegralCurveAt_homothetyMaxFlow_zero g f y).continuousAt
  have hsrc : ∀ᶠ σ in 𝓝 (0 : ℝ), maximalIntegralCurve (coneRadialHomothetyField g f) y σ ∈
      (extChartAt (𝓡 n) y).source := by
    apply hc.preimage_mem_nhds
    rw [homothetyMaxFlow_zero g f y]
    exact extChartAt_source_mem_nhds y
  have hint : ∀ᶠ σ in 𝓝 (0 : ℝ),
      σ ∈ maximalIntegralCurveInterval (coneRadialHomothetyField g f) y :=
    isOpen_maximalIntegralCurveInterval.mem_nhds (zero_mem_homothetyMaxFlowInterval g f y)
  have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) y).symm
      (extChartAt (𝓡 n) y y) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) (mem_extChartAt_target y)
    rwa [ModelWithCorners.range_eq_univ (𝓡 n), mdifferentiableWithinAt_univ] at h
  have hD1 : ∀ w : EuclideanSpace ℝ (Fin n), mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (extChartAt (𝓡 n) y).symm (extChartAt (𝓡 n) y y) w = w := by
    intro w
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := y)
    rw [ModelWithCorners.range_eq_univ (𝓡 n), mfderivWithin_univ] at h
    rw [h]
    rfl
  filter_upwards [hsrc, hint] with σ hσ hI
  have hσ' : maximalIntegralCurve (coneRadialHomothetyField g f) y σ ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    rwa [extChartAt_source] at hσ
  have hd2 := mdifferentiableAt_homothetyMaxFlow g f hI
  have hd3 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) y)
      (maximalIntegralCurve (coneRadialHomothetyField g f) y σ) :=
    mdifferentiableAt_extChartAt hσ'
  have hd32 := MDifferentiableAt.comp
    (f := fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) y hd3 hd2
  have key : ∀ w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ ((extChartAt (𝓡 n) y ∘
        fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) ∘
        (extChartAt (𝓡 n) y).symm) (extChartAt (𝓡 n) y y) w =
      tangentCoordChange (𝓡 n) (maximalIntegralCurve (coneRadialHomothetyField g f) y σ) y
        (maximalIntegralCurve (coneRadialHomothetyField g f) y σ)
        (mfderiv (𝓡 n) (𝓡 n) (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ)
          y w) := by
    intro w
    refine (fderiv_apply_eq_mfderiv_apply_euclidean w).trans
      ((mfderiv_comp_apply_of_eq (x := extChartAt (𝓡 n) y y) hd32 hd1
        (extChartAt_to_inv y) w).trans ?_)
    rw [hD1]
    exact (mfderiv_comp_apply (x := y) hd3 hd2 w).trans
      (mfderiv_extChartAt_apply_eq_tangentCoordChange hσ' _)
  exact (key v).symm

set_option backward.isDefEq.respectTransparency false in
/-- A curve with velocity `w` at `t`, read in the chart at `y` (as in
`IsMIntegralCurveAt.eventually_hasDerivAt`, with the chart at an arbitrary `y`). -/
theorem hasDerivAt_extChartAt_comp_of_hasMFDerivAt {y : M} {γ : ℝ → M} {t : ℝ}
    {w : TangentSpace (𝓡 n) (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight w))
    (hsrc : γ t ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) :
    HasDerivAt ((extChartAt (𝓡 n) y) ∘ γ) (tangentCoordChange (𝓡 n) (γ t) y (γ t) w) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply (HasMFDerivAt.comp t (hasMFDerivAt_extChartAt (I := 𝓡 n) hsrc) hγ).congr_mfderiv
  rw [ContinuousLinearMap.ext_iff]
  intro a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    ← one_apply_eq_self (F := TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t) a,
    ← ContinuousLinearMap.smulRight_apply,
    mfderiv_chartAt_eq_tangentCoordChange hsrc]
  rfl

/-- **(c)** Near `x̃`, `∂_σ Ψ̃(u, 0) = W̃(u)`. -/
theorem homothetyChartFlow_hasDerivAt_time [T2Space M] (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M) :
    ∀ᶠ u in 𝓝 (extChartAt (𝓡 n) y y),
      HasDerivAt (fun σ => homothetyChartFlow g f y (u, σ)) (homothetyChartField g f y u) 0 := by
  filter_upwards [extChartAt_target_mem_nhds y] with u hu
  have hqs : (extChartAt (𝓡 n) y).symm u ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    have := (extChartAt (𝓡 n) y).map_target hu
    rwa [extChartAt_source] at this
  have hγ :=
    (isMIntegralCurveAt_homothetyMaxFlow_zero g f ((extChartAt (𝓡 n) y).symm u)).self_of_nhds
  have hγ0 : maximalIntegralCurve (coneRadialHomothetyField g f) ((extChartAt (𝓡 n) y).symm u) 0 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    rw [homothetyMaxFlow_zero g f]
    exact hqs
  refine (hasDerivAt_extChartAt_comp_of_hasMFDerivAt hγ hγ0).congr_deriv ?_
  rw [homothetyMaxFlow_zero g f]
  rfl

/-- **`HomothetyChartFlowCalculusStatement`, PROVED.** -/
theorem homothetyChartFlowCalculus : HomothetyChartFlowCalculusStatement := by
  intro n M _ _ _ _ g f y v
  exact ⟨homothetyChartFlow_contDiffAt g f y, homothetyChartJacobi_eventuallyEq_fderiv g f y v,
    homothetyChartFlow_hasDerivAt_time g f y⟩

end Calculus

/-! ## Unconditional consequences -/

/-- **(L1) `HomothetyChartVariationalStatement`, PROVED.** -/
theorem homothetyChartVariational : HomothetyChartVariationalStatement :=
  homothetyChartVariational_of_flowCalculus homothetyChartFlowCalculus

/-- **(Jc-L) `HomothetyMaxFlowLieDerivStatement`, PROVED.** -/
theorem homothetyMaxFlowLieDeriv : HomothetyMaxFlowLieDerivStatement :=
  homothetyMaxFlowLieDeriv_of_flowCalculus homothetyChartFlowCalculus

/-- **(Cf-2) `HomothetyFlowJacobiInnerStatement`, PROVED.** -/
theorem homothetyFlowJacobiInner : HomothetyFlowJacobiInnerStatement :=
  homothetyFlowJacobiInner_of_flowCalculus homothetyChartFlowCalculus

/-- **(Hv-2) `HomothetyFlowConformalStatement`, PROVED.** -/
theorem homothetyFlowConformal : HomothetyFlowConformalStatement :=
  homothetyFlowConformal_of_flowCalculus homothetyChartFlowCalculus

/-- **(HD-2) `ConeRadialFlowLocalHalfStatement`, PROVED.** -/
theorem coneRadialFlowLocalHalf : ConeRadialFlowLocalHalfStatement :=
  coneRadialFlowLocalHalf_of_flowCalculus homothetyChartFlowCalculus

/-- **(Cp-3) `HomothetyFlowCurveLipschitzStatement`, PROVED.** -/
theorem homothetyFlowCurveLipschitz : HomothetyFlowCurveLipschitzStatement :=
  homothetyFlowCurveLipschitz_of_flowCalculus homothetyChartFlowCalculus

/-- **(Sw-cap) `ConeRadialSweepCaptureStatement`, PROVED.** -/
theorem coneRadialSweepCapture : ConeRadialSweepCaptureStatement :=
  coneRadialSweepCapture_of_flowCalculus homothetyChartFlowCalculus

/-- **(Dn-2a) `HomothetyFlowVolumeStatement`, PROVED.** -/
theorem homothetyFlowVolume : HomothetyFlowVolumeStatement :=
  homothetyFlowVolume_of_flowCalculus homothetyChartFlowCalculus

end RicciFlow.Bamler.Structure
