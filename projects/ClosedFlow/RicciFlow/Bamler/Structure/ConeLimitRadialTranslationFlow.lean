/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitHessianConeChart
import RicciFlow.Bamler.Structure.ConeLimitUnitLink
import RicciFlow.Analysis.Manifold.CommutingFlowAction
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal

/-! # The radial translation flow, closed over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830), last step. On a static split limit with
the radial identities and compact shells, the fields `V₀ = ∇q / 2` and `Vₐ = ∇yₐ` generate
the joint flow `Φ` of `RadialTranslationFlow`.

`radialTranslationFlow_of_children` proves `RadialTranslationFlowStatement` over:

1. `RicciFlow.Analysis.Manifold.CommutingFlowActionStatement` (generic): smooth fields with
   vanishing brackets on an open set `U`, each complete in `U`, generate a smooth action of
   `ι → ℝ` on `U` with `∂ᵥΦ · b = Σ bᵢ Vᵢ`;
2. `RadialFieldsCommuteStatement`: on `{q > 0}` the brackets `[∇q / 2, ∇yₐ]` and
   `[∇yₐ, ∇y_b]` vanish (in a local splitting chart `ψ` the field `∇yₐ` is `∂/∂zₐ`, and,
   since `dq(∇yₐ) = 0` and the metric of the first factor does not depend on `z`, the field
   `∇q` has no `z`-component and does not depend on `z`).

Proved here: the pairings `dq(∇q / 2) = 2q`, `dq(∇yₐ) = 0`, `dy_b(∇q / 2) = 0` and
`dy_b(∇yₐ) = δₐ_b`; completeness of every field in `{q > 0}` (along an integral curve
`q = e^{ct} q(x)` and `y = y(x) + d t`, so the maximal curve stays in a compact shell over
bounded times and cannot escape); and the translation of the action of `Option (Fin k) → ℝ`
into the fields of `RadialTranslationFlow` (`q ∘ Φ = e^{2s} q` and `y ∘ Φ = y + v` by
integrating along the flow lines).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-! ## Scalar ODE facts -/

/-- A solution of `g' = c g` on an open interval around `0` is `e^{ct} g(0)`. -/
theorem eq_exp_mul_of_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (h0 : (0 : ℝ) ∈ J) {g : ℝ → ℝ} {c : ℝ} (hg : ∀ t ∈ J, HasDerivAt g (c * g t) t) :
    ∀ t ∈ J, g t = Real.exp (c * t) * g 0 := by
  let h : ℝ → ℝ := fun τ => Real.exp (-(c * τ)) * g τ
  have hd : ∀ t ∈ J, HasDerivAt h 0 t := by
    intro t ht
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-(c * τ))) (Real.exp (-(c * t)) * (-(c * 1))) t :=
      (Real.hasDerivAt_exp _).comp t (((hasDerivAt_id t).const_mul c).neg)
    convert he.mul (hg t ht) using 1
    ring
  intro t ht
  have hc := hJ.is_const_of_deriv_eq_zero hJc
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) ht h0
  have hc' : Real.exp (-(c * t)) * g t = g 0 := by simpa [h] using hc
  calc g t = Real.exp (c * t) * (Real.exp (-(c * t)) * g t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (c * t) * g 0 := by rw [hc']

/-- A solution of `g' = d` on an open interval around `0` is `g(0) + d t`. -/
theorem eq_add_mul_of_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (h0 : (0 : ℝ) ∈ J) {g : ℝ → ℝ} {d : ℝ} (hg : ∀ t ∈ J, HasDerivAt g d t) :
    ∀ t ∈ J, g t = g 0 + d * t := by
  let h : ℝ → ℝ := fun τ => g τ - d * τ
  have hd : ∀ t ∈ J, HasDerivAt h 0 t := by
    intro t ht
    have h2 : HasDerivAt h (d - d * 1) t := (hg t ht).sub ((hasDerivAt_id' t).const_mul d)
    simpa using h2
  intro t ht
  have hc := hJ.is_const_of_deriv_eq_zero hJc
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) ht h0
  have hc' : g t - d * t = g 0 := by simpa [h] using hc
  linarith

/-- The chain rule along a curve: `(f ∘ c)'(τ) = df(c'(τ) 1)`. -/
theorem hasDerivAt_comp_of_hasMFDerivAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (𝔼 4) M] {c : ℝ → M} {τ : ℝ}
    {c' : TangentSpace 𝓘(ℝ, ℝ) τ →L[ℝ] TangentSpace (𝓡 4) (c τ)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) c τ c') {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f (c τ)) :
    HasDerivAt (f ∘ c) (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (c τ) (c' 1)) τ := by
  have h := hf.hasMFDerivAt.comp τ hc
  have h'' : HasFDerivAt (f ∘ c) (ContinuousLinearMap.toSpanSingleton ℝ
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (c τ) (c' 1) : ℝ)) τ := by
    refine (hasMFDerivAt_iff_hasFDerivAt.mp h).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change _ = (1 : ℝ) • (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (c τ) (c' 1) : ℝ)
    rw [one_smul]
    rfl
  exact h''

/-- The chain rule along an integral curve: `(f ∘ c)'(τ) = df(w)` when `c'(τ) = w`. -/
theorem hasDerivAt_comp_of_smulRight {M : Type*} [TopologicalSpace M]
    [ChartedSpace (𝔼 4) M] {c : ℝ → M} {τ : ℝ} {w : TangentSpace (𝓡 4) (c τ)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) c τ ((1 : ℝ →L[ℝ] ℝ).smulRight w)) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f (c τ)) :
    HasDerivAt (f ∘ c) (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (c τ) w) τ := by
  have h := hf.hasMFDerivAt.comp τ hc
  have h'' : HasFDerivAt (f ∘ c) (ContinuousLinearMap.toSpanSingleton ℝ
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (c τ) w : ℝ)) τ := by
    refine (hasMFDerivAt_iff_hasFDerivAt.mp h).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (c τ) ((1 : ℝ) • w) =
      (1 : ℝ) • (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (c τ) w : ℝ)
    rw [one_smul, one_smul]
  exact h''

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-! ## The fields and their pairings -/

/-- The joint fields: `none ↦ ∇q / 2` and `some a ↦ ∇yₐ`. -/
def jointField (L : SplitStaticLimit k X y t) :
    Option (Fin k) → (x : L.Limit) → TangentSpace (𝓡 4) x
  | none => fun x => (1 / 2 : ℝ) • gradFun L.metric L.radialPotential x
  | some a => gradFun L.metric (L.coordinate a)

/-- The rate of `q` along the joint fields. -/
def jointRate : Option (Fin k) → ℝ
  | none => 2
  | some _ => 0

/-- The rate of `y_b` along the joint fields. -/
def jointShift : Option (Fin k) → Fin k → ℝ
  | none => fun _ => 0
  | some a => fun b => if b = a then 1 else 0

/-- The joint fields are smooth sections. -/
theorem jointField_contMDiff (L : SplitStaticLimit k X y t) (o : Option (Fin k)) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, L.jointField o x⟩ : TangentBundle (𝓡 4) L.Limit) := by
  cases o with
  | none =>
    exact (gradFun_contMDiff_total_section L.metric L.radialPotential_contMDiff).const_smul_section
      (a := (1 / 2 : ℝ))
  | some a => exact gradFun_contMDiff_total_section L.metric (L.coordinate_smooth a)

/-- The coordinate gradients are orthonormal: in the local isometric splitting chart `ψ`,
`∇yₐ = dψ (0, eₐ)`. -/
theorem inner_gradFun_coordinate (L : SplitStaticLimit k X y t) (x : L.Limit) (a b : Fin k) :
    L.metric.inner x (gradFun L.metric (L.coordinate a) x) (gradFun L.metric (L.coordinate b) x)
      = if a = b then 1 else 0 := by
  obtain ⟨V, hV, ψ, hψ, -, -, ⟨z, hz, rfl⟩, hdinj, hcoord, hmetric, -⟩ := L.local_split x
  let D : (𝔼 (4 - k) × 𝔼 k) →L[ℝ] 𝔼 4 := mfderiv 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ z
  have hψd : MDifferentiableAt 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ z :=
    ((hψ z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  have hderiv (c : Fin k) (w : 𝔼 (4 - k) × 𝔼 k) :
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate c) (ψ z) (D w) = w.2 c := by
    have hyd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate c) (ψ z) :=
      ((L.coordinate_smooth c) (ψ z)).mdifferentiableAt (by simp)
    let ℓ : (𝔼 (4 - k) × 𝔼 k) →L[ℝ] ℝ :=
      (EuclideanSpace.proj c).comp (ContinuousLinearMap.snd ℝ (𝔼 (4 - k)) (𝔼 k))
    have hev : (L.coordinate c ∘ ψ) =ᶠ[𝓝 z] ℓ :=
      Filter.eventually_of_mem (hV.mem_nhds hz) fun p hp => hcoord p hp c
    have hℓ : mfderiv 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) 𝓘(ℝ, ℝ) (L.coordinate c ∘ ψ) z = ℓ := by
      rw [hev.mfderiv_eq]
      exact ℓ.mfderiv_eq
    have hc := mfderiv_comp z hyd hψd
    rw [hℓ] at hc
    exact (congrArg (fun T => T w) hc).symm
  have hsurj : Function.Surjective D := by
    have hinj := hdinj z hz
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (D : (𝔼 (4 - k) × 𝔼 k) →ₗ[ℝ] 𝔼 4)) hinj
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin] at hle
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]; omega)).mp
      hinj
  have hgrad (c : Fin k) :
      D (0, EuclideanSpace.single c 1) = gradFun L.metric (L.coordinate c) (ψ z) := by
    refine gradFun_unique L.metric (L.coordinate c) fun v => ?_
    obtain ⟨w, rfl⟩ := hsurj v
    have hw : D w = D (w.1, 0) + D (0, w.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hadd : L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1))
        (D (w.1, 0) + D (0, w.2)) =
        L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (w.1, 0)) +
          L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (0, w.2)) :=
      map_add _ _ _
    rw [hderiv c w, hw, hadd]
    have h1 := (hmetric z hz (w.1, 0) (0, EuclideanSpace.single c 1)).2
    have h2 := (hmetric z hz (0, EuclideanSpace.single c 1) (0, w.2)).1
    rw [L.metric.symm] at h1
    change L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (w.1, 0)) = 0 at h1
    change L.metric.inner (ψ z) (D (0, EuclideanSpace.single c 1)) (D (0, w.2)) =
      inner ℝ (EuclideanSpace.single c (1 : ℝ)) w.2 at h2
    rw [h1, h2, EuclideanSpace.inner_single_left]
    simp
  rw [← hgrad a, ← hgrad b]
  have h2 := (hmetric z hz (0, EuclideanSpace.single a 1) (0, EuclideanSpace.single b 1)).1
  change L.metric.inner (ψ z) (D (0, EuclideanSpace.single a 1))
    (D (0, EuclideanSpace.single b 1)) =
      inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b 1) at h2
  rw [h2, EuclideanSpace.inner_single_left]
  simp

/-- `∇q ⊥ ∇yₐ`, from `|∇(q + yₐ)|² = |∇q|² + 1` and `|∇yₐ| = 1`. -/
theorem inner_gradFun_radialPotential_coordinate (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (x : L.Limit) (a : Fin k) :
    L.metric.inner x (gradFun L.metric L.radialPotential x)
      (gradFun L.metric (L.coordinate a) x) = 0 := by
  have hq := (L.radialPotential_contMDiff x).mdifferentiableAt (by simp)
  have hw := ((L.coordinate_smooth a) x).mdifferentiableAt (by simp)
  have h := (hR x).2.2.2 a 1
  rw [L.normGradSqFun_add_const_mul x hq hw 1, L.normGradSqFun_coordinate] at h
  linarith

/-- The rate of `q` along the joint fields: `dq(Vₒ) = cₒ q`. -/
theorem mfderiv_radialPotential_jointField (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (o : Option (Fin k)) (x : L.Limit) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x (L.jointField o x) =
      jointRate o * L.radialPotential x := by
  cases o with
  | none =>
    change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x
      ((1 / 2 : ℝ) • gradFun L.metric L.radialPotential x) = 2 * L.radialPotential x
    rw [map_smul, ← inner_gradFun_right L.metric, ← normGradSqFun_def, (hR x).2.2.1]
    change (1 / 2 : ℝ) * (4 * L.radialPotential x) = 2 * L.radialPotential x
    ring
  | some a =>
    change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x (gradFun L.metric (L.coordinate a) x) =
      0 * L.radialPotential x
    rw [← inner_gradFun_right L.metric, L.metric.symm,
      inner_gradFun_radialPotential_coordinate L hR]
    change (0 : ℝ) = 0 * L.radialPotential x
    ring

/-- The rate of `y_b` along the joint fields: `dy_b(Vₒ) = dₒ b`. -/
theorem mfderiv_coordinate_jointField (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (o : Option (Fin k)) (x : L.Limit) (b : Fin k) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate b) x (L.jointField o x) = jointShift o b := by
  cases o with
  | none =>
    change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate b) x
      ((1 / 2 : ℝ) • gradFun L.metric L.radialPotential x) = 0
    rw [map_smul, ← inner_gradFun_right L.metric,
      inner_gradFun_radialPotential_coordinate L hR]
    change (1 / 2 : ℝ) * 0 = 0
    ring
  | some a =>
    change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate b) x (gradFun L.metric (L.coordinate a) x) =
      if b = a then 1 else 0
    rw [← inner_gradFun_right L.metric, L.inner_gradFun_coordinate]
    split_ifs with h1 h2 <;> first | rfl | simp_all

/-- `dq` vanishes on the translation fields: `dq(Σ bₐ ∇yₐ) = 0`. -/
theorem mfderiv_radialPotential_shift (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (z : L.Limit) (b : 𝔼 k) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential z (∑ a, b a • L.jointField (some a) z) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul, L.mfderiv_radialPotential_jointField hR]
  change b a * (0 * L.radialPotential z) = 0
  ring

/-- `dy_c(Σ bₐ ∇yₐ) = b_c`. -/
theorem mfderiv_coordinate_shift (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (z : L.Limit) (b : 𝔼 k) (c : Fin k) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate c) z (∑ a, b a • L.jointField (some a) z) = b c := by
  rw [map_sum]
  simp_rw [map_smul, L.mfderiv_coordinate_jointField hR]
  change ∑ a, b a * jointShift (some a) c = b c
  simp [jointShift]

/-! ## Completeness in `{q > 0}` -/

/-- **Completeness in `{q > 0}`.** A smooth field `W` with `dq(W) = c q` and `dy_b(W) = d_b`
(`|c| ≤ 2`, `|d_b| ≤ 1`) has a global integral curve through every point of `{q > 0}`, which
stays in `{q > 0}`: along the maximal curve `q = e^{ct} q(x)` and `y = y(x) + d t`, so over
bounded times it stays in a compact shell, and it cannot escape at a finite endpoint. -/
theorem exists_isMIntegralCurve_of_rates (L : SplitStaticLimit k X y t)
    (hS : L.HasProperShells) {W : (x : L.Limit) → TangentSpace (𝓡 4) x}
    (hW : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 4) L.Limit))
    {c : ℝ} (hc : |c| ≤ 2) {d : Fin k → ℝ} (hd : ∀ b, |d b| ≤ 1)
    (hq : ∀ z, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential z (W z) = c * L.radialPotential z)
    (hy : ∀ z b, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate b) z (W z) = d b)
    {x : L.Limit} (hx : 0 < L.radialPotential x) :
    ∃ γ : ℝ → L.Limit, γ 0 = x ∧ IsMIntegralCurve γ W ∧ ∀ s, 0 < L.radialPotential (γ s) := by
  have hv1 : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      fun x => (⟨x, W x⟩ : TangentBundle (𝓡 4) L.Limit) :=
    hW.of_le (WithTop.coe_le_coe.mpr le_top)
  set J := maximalIntegralCurveInterval W x with hJdef
  set γ := maximalIntegralCurve W x with hγdef
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv1 x)
  have hγ : IsMIntegralCurveOn γ W J := isMIntegralCurveOn_maximalIntegralCurve hv1
  have hJo : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJc : IsPreconnected J := isPreconnected_maximalIntegralCurveInterval
  have hγ0 : γ 0 = x := maximalIntegralCurve_zero h0
  have hder : ∀ s ∈ J,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ s))) :=
    fun s hs => (hγ.isMIntegralCurveAt (hJo.mem_nhds hs)).hasMFDerivAt
  have hqd : ∀ s ∈ J,
      HasDerivAt (fun τ => L.radialPotential (γ τ)) (c * L.radialPotential (γ s)) s := by
    intro s hs
    have h := hasDerivAt_comp_of_smulRight (hder s hs)
      ((L.radialPotential_contMDiff (γ s)).mdifferentiableAt (by simp))
    rw [hq] at h
    exact h
  have hyd : ∀ b, ∀ s ∈ J, HasDerivAt (fun τ => L.coordinate b (γ τ)) (d b) s := by
    intro b s hs
    have h := hasDerivAt_comp_of_smulRight (hder s hs)
      (((L.coordinate_smooth b) (γ s)).mdifferentiableAt (by simp))
    rw [hy] at h
    exact h
  have hqf : ∀ s ∈ J, L.radialPotential (γ s) = Real.exp (c * s) * L.radialPotential x := by
    intro s hs
    have h := eq_exp_mul_of_hasDerivAt hJo hJc h0 hqd s hs
    rw [hγ0] at h
    exact h
  have hyf : ∀ b, ∀ s ∈ J, L.coordinate b (γ s) = L.coordinate b x + d b * s := by
    intro b s hs
    have h := eq_add_mul_of_hasDerivAt hJo hJc h0 (hyd b) s hs
    rw [hγ0] at h
    exact h
  let R : ℝ := ∑ b, |L.coordinate b x|
  let K : ℝ → Set L.Limit := fun T => {z | L.radialPotential z ∈
      Icc (L.radialPotential x * Real.exp (-(2 * T))) (L.radialPotential x * Real.exp (2 * T)) ∧
      ∀ b, |L.coordinate b z| ≤ R + T}
  have hK : ∀ T, IsCompact (K T) := fun T => hS.2 _ _ _ (by positivity)
  have hmem : ∀ T, ∀ s ∈ J, |s| ≤ T → γ s ∈ K T := by
    intro T s hs hsT
    refine ⟨?_, fun b => ?_⟩
    · rw [hqf s hs]
      have hcs : |c * s| ≤ 2 * T := by
        rw [abs_mul]
        exact mul_le_mul hc hsT (abs_nonneg _) (by norm_num)
      have h1 := Real.exp_le_exp.mpr (neg_le_of_abs_le hcs)
      have h2 := Real.exp_le_exp.mpr (le_of_abs_le hcs)
      constructor
      · calc L.radialPotential x * Real.exp (-(2 * T))
            = Real.exp (-(2 * T)) * L.radialPotential x := mul_comm _ _
          _ ≤ Real.exp (c * s) * L.radialPotential x := mul_le_mul_of_nonneg_right h1 hx.le
      · calc Real.exp (c * s) * L.radialPotential x
            ≤ Real.exp (2 * T) * L.radialPotential x := mul_le_mul_of_nonneg_right h2 hx.le
          _ = L.radialPotential x * Real.exp (2 * T) := mul_comm _ _
    · rw [hyf b s hs]
      have hb : |L.coordinate b x| ≤ R :=
        Finset.single_le_sum (f := fun b => |L.coordinate b x|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ b)
      have hds : |d b * s| ≤ T := by
        rw [abs_mul]
        calc |d b| * |s| ≤ 1 * T := mul_le_mul (hd b) hsT (abs_nonneg _) zero_le_one
          _ = T := one_mul T
      calc |L.coordinate b x + d b * s| ≤ |L.coordinate b x| + |d b * s| := abs_add_le _ _
        _ ≤ R + T := add_le_add hb hds
  have hup : ¬ BddAbove J := by
    intro hbdd
    have hlub := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hlub
    have hev1 : ∀ᶠ s in 𝓝[<] (sSup J), s ∈ Ioo (max a (sSup J - 1)) (sSup J) :=
      Ioo_mem_nhdsLT (max_lt (ha.trans hb0) (by linarith))
    have hev2 := eventually_notMem_nhdsLT_maximalIntegralCurve hv1 h0 hlub (hK (|sSup J| + 1))
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    apply hs2
    have hsJ : s ∈ J := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hs1.1, hs1.2⟩
    refine hmem _ s hsJ (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [le_max_right a (sSup J - 1), neg_abs_le (sSup J), hs1.1]
    · linarith [le_abs_self (sSup J), hs1.2]
  have hlow : ¬ BddBelow J := by
    intro hbdd
    have hglb := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB h0 hglb
    have hev1 : ∀ᶠ s in 𝓝[>] (sInf J), s ∈ Ioo (sInf J) (min b (sInf J + 1)) :=
      Ioo_mem_nhdsGT (lt_min (ha0.trans hb) (by linarith))
    have hev2 := eventually_notMem_nhdsGT_maximalIntegralCurve hv1 h0 hglb (hK (|sInf J| + 1))
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    apply hs2
    have hsJ : s ∈ J := hsub ⟨hs1.1, lt_of_lt_of_le hs1.2 (min_le_left _ _)⟩
    refine hmem _ s hsJ (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [neg_abs_le (sInf J), hs1.1]
    · linarith [min_le_right b (sInf J + 1), le_abs_self (sInf J), hs1.2]
  have hJu : J = univ :=
    maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow h0 hup hlow
  have hJs : ∀ s, s ∈ J := fun s => by rw [hJu]; exact mem_univ s
  refine ⟨γ, hγ0, fun s => hder s (hJs s), fun s => ?_⟩
  rw [hqf s (hJs s)]
  positivity

end SplitStaticLimit

/-- **Child (the fields commute).** On `{q > 0}` of a static split limit with the radial
identities, the brackets `[∇q / 2, ∇yₐ]` and `[∇yₐ, ∇y_b]` vanish. In a local splitting chart
`ψ(w, z)` the field `∇yₐ` is `dψ(0, eₐ)`, a coordinate field; since `dq(∇yₐ) = 0`, `q ∘ ψ`
depends on `w` only, and the metric on the first factor does not depend on `z`, so `∇q` has
no `z`-component and does not depend on `z`. -/
def RadialFieldsCommuteStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t), L.HasRadialIdentities →
  ∀ x : L.Limit, 0 < L.radialPotential x →
    (∀ a : Fin k, VectorField.mlieBracket (𝓡 4)
      (fun z => (1 / 2 : ℝ) • gradFun L.metric L.radialPotential z)
      (gradFun L.metric (L.coordinate a)) x = 0) ∧
    ∀ a b : Fin k, VectorField.mlieBracket (𝓡 4) (gradFun L.metric (L.coordinate a))
      (gradFun L.metric (L.coordinate b)) x = 0

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- All brackets of the joint fields vanish on `{q > 0}`. -/
theorem jointField_bracket (hB : RadialFieldsCommuteStatement.{u} E k)
    (L : SplitStaticLimit k X y t) (hR : L.HasRadialIdentities) (o o' : Option (Fin k))
    (x : L.Limit) (hx : 0 < L.radialPotential x) :
    VectorField.mlieBracket (𝓡 4) (L.jointField o) (L.jointField o') x = 0 := by
  obtain ⟨h1, h2⟩ := hB X y t L hR x hx
  cases o with
  | none =>
    cases o' with
    | none => rw [VectorField.mlieBracket_self]; rfl
    | some a => exact h1 a
  | some a =>
    cases o' with
    | none =>
      rw [VectorField.mlieBracket_swap_apply]
      change -VectorField.mlieBracket (𝓡 4)
        (fun z => (1 / 2 : ℝ) • gradFun L.metric L.radialPotential z)
        (gradFun L.metric (L.coordinate a)) x = 0
      rw [h1 a, neg_zero]
    | some b => exact h2 a b

end SplitStaticLimit

/-- **The radial translation flow, closed over its two children**: the generic commuting
flow action and the vanishing of the brackets of `∇q / 2` and the `∇yₐ` on `{q > 0}`. -/
theorem radialTranslationFlow_of_children {k m : ℕ}
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u})
    (hB : RadialFieldsCommuteStatement.{u} E k) :
    RadialTranslationFlowStatement.{u} E k m := by
  intro _ X y t L hR hS
  let U : Set L.Limit := {x | 0 < L.radialPotential x}
  have hUo : IsOpen U := isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hcomplete : ∀ o, ∀ x ∈ U, ∃ γ : ℝ → L.Limit, γ 0 = x ∧
      IsMIntegralCurve γ (L.jointField o) ∧ ∀ s, γ s ∈ U := by
    intro o x hx
    refine L.exists_isMIntegralCurve_of_rates hS (L.jointField_contMDiff o) ?_ ?_
      (L.mfderiv_radialPotential_jointField hR o)
      (fun z b => L.mfderiv_coordinate_jointField hR o z b) hx
    · cases o <;> norm_num [SplitStaticLimit.jointRate]
    · intro b
      cases o with
      | none => simp [SplitStaticLimit.jointShift]
      | some a => by_cases h : b = a <;> simp [SplitStaticLimit.jointShift, h]
  obtain ⟨Ψ, hΨ0, -, hΨadd, hΨs, hΨd⟩ := hG (𝔼 4) (𝔼 4) (𝓡 4) L.Limit (Option (Fin k))
    L.jointField U hUo L.jointField_contMDiff
    (fun o o' x hx => L.jointField_bracket hB hR o o' x hx) hcomplete
  let e : (ℝ × 𝔼 k) →L[ℝ] (Option (Fin k) → ℝ) := ContinuousLinearMap.pi fun o =>
    Option.elim o (ContinuousLinearMap.fst ℝ ℝ (𝔼 k)) fun a =>
      (EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 k))
  have hΨmd : ∀ x ∈ U, ∀ w, MDifferentiableAt 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 4) (Ψ x) w := by
    intro x hx w
    have h1 : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Option (Fin k) → ℝ)) (𝓡 4) ∞
        (fun p : L.Limit × (Option (Fin k) → ℝ) => Ψ p.1 p.2) (x, w) :=
      hΨs.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
    have h2 : ContMDiffAt 𝓘(ℝ, Option (Fin k) → ℝ) ((𝓡 4).prod 𝓘(ℝ, Option (Fin k) → ℝ)) ∞
        (fun w' => (x, w')) w := contMDiffAt_const.prodMk contMDiffAt_id
    exact (h1.comp w h2).mdifferentiableAt (by simp)
  have htime : ∀ x ∈ U, ∀ (s : ℝ) (v : 𝔼 k),
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s' => Ψ x (e (s', v))) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s' => Ψ x (e (s', v))) s 1 =
        L.jointField none (Ψ x (e (s, v))) := by
    intro x hx s v
    have hlin : HasFDerivAt (fun s' : ℝ => e (s', v))
        (e.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) s :=
      e.hasFDerivAt.comp s ((hasFDerivAt_id s).prodMk (hasFDerivAt_const v s))
    have hcomp := (hΨmd x hx (e (s, v))).hasMFDerivAt.comp s
      (hasMFDerivAt_iff_hasFDerivAt.mpr hlin)
    refine ⟨hcomp.mdifferentiableAt, ?_⟩
    have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s' => Ψ x (e (s', v))) s = _ := hcomp.mfderiv
    rw [hm]
    change mfderiv 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 4) (Ψ x) (e (s, v)) (e (1, 0)) = _
    rw [hΨd x hx, Fintype.sum_option]
    have h1 : e (1, 0) none = 1 := rfl
    have h2 : ∀ a, e (1, 0) (some a) = 0 := fun _ => rfl
    rw [h1, one_smul]
    simp only [h2, zero_smul, Finset.sum_const_zero, add_zero]
  have hshift : ∀ x ∈ U, ∀ (s : ℝ) (v : 𝔼 k),
      MDifferentiableAt 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => Ψ x (e (s, v'))) v ∧
      ∀ (b : 𝔼 k), mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => Ψ x (e (s, v'))) v b =
        ∑ a, b a • L.jointField (some a) (Ψ x (e (s, v))) := by
    intro x hx s v
    have hlin : HasFDerivAt (fun v' : 𝔼 k => e (s, v'))
        (e.comp ((0 : 𝔼 k →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (𝔼 k)))) v :=
      e.hasFDerivAt.comp v ((hasFDerivAt_const s v).prodMk (hasFDerivAt_id v))
    have hcomp := (hΨmd x hx (e (s, v))).hasMFDerivAt.comp v
      (hasMFDerivAt_iff_hasFDerivAt.mpr hlin)
    refine ⟨hcomp.mdifferentiableAt, fun b => ?_⟩
    have hm : mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => Ψ x (e (s, v'))) v = _ := hcomp.mfderiv
    rw [hm]
    change mfderiv 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 4) (Ψ x) (e (s, v)) (e (0, b)) = _
    rw [hΨd x hx, Fintype.sum_option]
    have h1 : e (0, b) none = 0 := rfl
    have h2 : ∀ a, e (0, b) (some a) = b a := fun _ => rfl
    rw [h1, zero_smul, zero_add]
    simp only [h2]
  have htline : ∀ x ∈ U, ∀ (v : 𝔼 k) (τ : ℝ) (f : L.Limit → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
      HasDerivAt (fun τ' : ℝ => f (Ψ x (e (τ', v))))
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (Ψ x (e (τ, v))) (L.jointField none (Ψ x (e (τ, v))))) τ := by
    intro x hx v τ f hf
    obtain ⟨hmd, hd⟩ := htime x hx τ v
    have h := hasDerivAt_comp_of_hasMFDerivAt hmd.hasMFDerivAt ((hf _).mdifferentiableAt
      (by simp))
    rw [hd] at h
    exact h
  have hvline : ∀ x ∈ U, ∀ (v : 𝔼 k) (τ : ℝ) (f : L.Limit → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
      HasDerivAt (fun τ' : ℝ => f (Ψ x (e (0, τ' • v))))
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (Ψ x (e (0, τ • v)))
          (∑ a, v a • L.jointField (some a) (Ψ x (e (0, τ • v))))) τ := by
    intro x hx v τ f hf
    obtain ⟨hmd, hd⟩ := hshift x hx 0 (τ • v)
    have hsm : HasFDerivAt (fun τ' : ℝ => τ' • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) τ :=
      (hasFDerivAt_id τ).smul_const v
    have hc := hmd.hasMFDerivAt.comp τ (hasMFDerivAt_iff_hasFDerivAt.mpr hsm)
    have hc' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun τ' : ℝ => Ψ x (e (0, τ' • v))) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (∑ a, v a • L.jointField (some a) (Ψ x (e (0, τ • v))))) := by
      refine hc.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => Ψ x (e (0, v'))) (τ • v) ((1 : ℝ) • v) =
        (1 : ℝ) • ∑ a, v a • L.jointField (some a) (Ψ x (e (0, τ • v)))
      rw [one_smul, one_smul, hd]
    exact hasDerivAt_comp_of_smulRight hc' ((hf _).mdifferentiableAt (by simp))
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k)) 𝓘(ℝ, Option (Fin k) → ℝ) ∞
      (fun p : ℝ × 𝔼 k => e p) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k)) 𝓘(ℝ, Option (Fin k) → ℝ) ∞
        (fun p : ℝ × 𝔼 k => e (p.1, 0) + e (0, p.2)) :=
      ((e.comp (ContinuousLinearMap.inl ℝ ℝ (𝔼 k))).contMDiff.comp contMDiff_fst).add
        ((e.comp (ContinuousLinearMap.inr ℝ ℝ (𝔼 k))).contMDiff.comp contMDiff_snd)
    have hfun : (fun p : ℝ × 𝔼 k => e p) = fun p : ℝ × 𝔼 k => e (p.1, 0) + e (0, p.2) :=
      funext fun p => by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hfun]
    exact h1
  refine ⟨{ flow := fun x s v => Ψ x (e (s, v))
            flow_zero := ?_
            flow_add := ?_
            potential_flow := ?_
            coordinate_flow := ?_
            flow_smooth := ?_
            deriv_time := fun x hx s v => (htime x hx s v).2
            deriv_shift := fun x hx s v b => (hshift x hx s v).2 b }⟩
  · intro x hx
    rw [Prod.mk_zero_zero, map_zero]
    exact hΨ0 x hx
  · intro x hx s s' v v'
    rw [hΨadd x hx, ← map_add, Prod.mk_add_mk]
  · intro x hx s v
    have hg := eq_exp_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
      (g := fun τ => L.radialPotential (Ψ x (e (τ, v)))) (c := 2) (fun τ _ => by
        have h := htline x hx v τ L.radialPotential L.radialPotential_contMDiff
        rw [L.mfderiv_radialPotential_jointField hR] at h
        exact h) s (mem_univ s)
    have hh := eq_add_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
      (g := fun τ => L.radialPotential (Ψ x (e (0, τ • v)))) (d := 0) (fun τ _ => by
        have h := hvline x hx v τ L.radialPotential L.radialPotential_contMDiff
        rw [L.mfderiv_radialPotential_shift hR] at h
        exact h) 1 (mem_univ 1)
    simp only [one_smul, zero_smul, Prod.mk_zero_zero, map_zero, zero_mul, add_zero] at hg hh
    rw [hΨ0 x hx] at hh
    rw [hg, hh]
  · intro x hx s v a
    have hg := eq_add_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
      (g := fun τ => L.coordinate a (Ψ x (e (τ, v)))) (d := 0) (fun τ _ => by
        have h := htline x hx v τ (L.coordinate a) (L.coordinate_smooth a)
        rw [L.mfderiv_coordinate_jointField hR] at h
        exact h) s (mem_univ s)
    have hh := eq_add_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
      (g := fun τ => L.coordinate a (Ψ x (e (0, τ • v)))) (d := v a) (fun τ _ => by
        have h := hvline x hx v τ (L.coordinate a) (L.coordinate_smooth a)
        rw [L.mfderiv_coordinate_shift hR] at h
        exact h) 1 (mem_univ 1)
    simp only [one_smul, zero_smul, Prod.mk_zero_zero, map_zero, zero_mul, add_zero,
      mul_one] at hg hh
    rw [hΨ0 x hx] at hh
    rw [hg, hh]
  · have hmap : ContMDiff ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k)))
        ((𝓡 4).prod 𝓘(ℝ, Option (Fin k) → ℝ)) ∞
        (fun p : L.Limit × ℝ × 𝔼 k => (p.1, e p.2)) :=
      contMDiff_fst.prodMk (hA.comp contMDiff_snd)
    exact hΨs.comp hmap.contMDiffOn (fun p hp => ⟨hp, mem_univ _⟩)

end RicciFlow.Bamler.Structure
