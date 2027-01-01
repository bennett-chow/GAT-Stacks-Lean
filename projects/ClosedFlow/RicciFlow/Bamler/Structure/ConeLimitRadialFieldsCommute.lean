/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialTranslationFlow

/-! # The radial and translation fields commute

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830), last step. This file proves
`RadialFieldsCommuteStatement`: on a static split limit with the radial identities the
brackets `[∇q / 2, ∇yₐ]` and `[∇yₐ, ∇y_b]` vanish (at every point, so in particular on
`{q > 0}`).

Proof. Pull back by a local splitting chart `ψ(w, z)` (Mathlib's
`VectorField.mpullback_mlieBracket`). There `∇yₐ` pulls back to the constant field
`(0, eₐ)`. Since `dq(∇yₐ) = 0`, `q ∘ ψ` is constant along the lines `z ↦ z + s eₐ`, so its
differential is too; the pulled back metric is `G₁(w) ⊕ id` with `G₁` independent of `z`.
Hence the pulled back field of `∇q` is constant along these lines, its derivative in the
direction `eₐ` vanishes, and both Euclidean brackets vanish.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry VectorField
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

/-- A bijective continuous linear map between finite dimensional spaces: its `inverse` is a
left inverse. -/
theorem inverse_apply_self_of_bijective {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (f : F →L[ℝ] G) (hf : Function.Bijective f) (w : F) :
    f.inverse (f w) = w := by
  let e : F ≃L[ℝ] G := (LinearEquiv.ofBijective (f : F →ₗ[ℝ] G) hf).toContinuousLinearEquiv
  have he : f = (e : F →L[ℝ] G) := by ext v; rfl
  rw [he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply w

/-- A bijective continuous linear map between finite dimensional spaces: its `inverse` is a
right inverse. -/
theorem apply_inverse_of_bijective {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (f : F →L[ℝ] G) (hf : Function.Bijective f) (v : G) :
    f (f.inverse v) = v := by
  let e : F ≃L[ℝ] G := (LinearEquiv.ofBijective (f : F →ₗ[ℝ] G) hf).toContinuousLinearEquiv
  have he : f = (e : F →L[ℝ] G) := by ext v; rfl
  rw [he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply v

/-- A map that is constant along the line `s ↦ z + s v` near `s = 0` has vanishing
derivative at `z` in the direction `v` (whether or not it is differentiable). -/
theorem fderiv_apply_eq_zero_of_eventually_line {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {z v : F}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), f (z + s • v) = f z) : fderiv ℝ f z v = 0 := by
  by_cases hd : DifferentiableAt ℝ f z
  · have hl : HasDerivAt (fun s : ℝ => z + s • v) ((1 : ℝ) • v) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h1 : HasDerivAt (fun s : ℝ => f (z + s • v)) (fderiv ℝ f z ((1 : ℝ) • v)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h2 : HasDerivAt (fun s : ℝ => f (z + s • v)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (f z)).congr_of_eventuallyEq h
    rw [one_smul] at h1
    exact h1.unique h2
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- The derivative of the line `τ ↦ p + τ v`. -/
theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p v : F)
    (τ : ℝ) : HasDerivAt (fun τ : ℝ => p + τ • v) v τ := by
  have h := ((hasDerivAt_id τ).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- A map that agrees near `z` with its translate by `c` has the same derivative at `z + c`
as at `z`. -/
theorem fderiv_eq_of_eventually_translate {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {z c : F}
    (h : (fun p => f (p + c)) =ᶠ[𝓝 z] f) : fderiv ℝ f (z + c) = fderiv ℝ f z := by
  rw [← fderiv_comp_add_right, h.fderiv_eq]

/-- If `f` has derivative `A p` at every `p ∈ V` and agrees near `z` with its translate by
`c`, where `z, z + c ∈ V`, then `A (z + c) = A z`. -/
theorem hasFDerivAt_eq_of_eventually_translate {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {V : Set F}
    {A : F → F →L[ℝ] G} (hA : ∀ p ∈ V, HasFDerivAt f (A p) p) {z c : F} (hz : z ∈ V)
    (hzc : z + c ∈ V) (h : (fun p => f (p + c)) =ᶠ[𝓝 z] f) : A (z + c) = A z := by
  rw [← (hA _ hzc).fderiv, ← (hA _ hz).fderiv]
  exact fderiv_eq_of_eventually_translate h

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **The radial and translation fields commute**, at every point of a static split limit
with the radial identities. -/
theorem radialFields_bracket_eq_zero (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) (x : L.Limit) :
    (∀ a : Fin k, VectorField.mlieBracket (𝓡 4)
      (fun z => (1 / 2 : ℝ) • gradFun L.metric L.radialPotential z)
      (gradFun L.metric (L.coordinate a)) x = 0) ∧
    ∀ a b : Fin k, VectorField.mlieBracket (𝓡 4) (gradFun L.metric (L.coordinate a))
      (gradFun L.metric (L.coordinate b)) x = 0 := by
  obtain ⟨V, hV, ψ, hψ, -, -, ⟨z₀, hz₀, rfl⟩, hdinj, hcoord, hmetric, hfirst⟩ := L.local_split x
  let D := fun z => mfderiv 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ z
  let e : Fin k → 𝔼 (4 - k) × 𝔼 k := fun a => (0, EuclideanSpace.single a 1)
  have hψc : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ∞ ψ z :=
    fun z hz => (hψ z hz).contMDiffAt (hV.mem_nhds hz)
  have hψd : ∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ z :=
    fun z hz => (hψc z hz).mdifferentiableAt (by simp)
  have hbij : ∀ z ∈ V, Function.Bijective (D z) := by
    intro z hz
    let D' : (𝔼 (4 - k) × 𝔼 k) →L[ℝ] 𝔼 4 := D z
    have hinj : Function.Injective D' := hdinj z hz
    have hle : Module.finrank ℝ (𝔼 (4 - k) × 𝔼 k) ≤ Module.finrank ℝ (𝔼 4) :=
      LinearMap.finrank_le_finrank_of_injective (f := (D' : (𝔼 (4 - k) × 𝔼 k) →ₗ[ℝ] 𝔼 4)) hinj
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin] at hle
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D' : (𝔼 (4 - k) × 𝔼 k) →ₗ[ℝ] 𝔼 4))
      (by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]; omega)).mp
      hinj
  have hmetric' : ∀ z ∈ V, ∀ (v w : 𝔼 (4 - k) × 𝔼 k),
      L.metric.inner (ψ z) (D z (0, v.2)) (D z (0, w.2)) = inner ℝ v.2 w.2 ∧
        L.metric.inner (ψ z) (D z (v.1, 0)) (D z (0, w.2)) = 0 := hmetric
  have hfirst' : ∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 → ∀ (v w : 𝔼 (4 - k)),
      L.metric.inner (ψ z) (D z (v, 0)) (D z (w, 0)) =
        L.metric.inner (ψ z') (D z' (v, 0)) (D z' (w, 0)) := hfirst
  have hG : ∀ z ∈ V, ∀ (n w : 𝔼 (4 - k) × 𝔼 k), L.metric.inner (ψ z) (D z n) (D z w) =
      L.metric.inner (ψ z) (D z (n.1, 0)) (D z (w.1, 0)) + inner ℝ n.2 w.2 := by
    intro z hz n w
    have hD : ∀ (u : 𝔼 (4 - k) × 𝔼 k), D z u = D z (u.1, 0) + D z (0, u.2) := fun u =>
      (congrArg (D z) (by simp : u = (u.1, 0) + (0, u.2))).trans (map_add (D z) _ _)
    have h1 := (hmetric' z hz n w).1
    have h2 := (hmetric' z hz n w).2
    have h3 := (hmetric' z hz w n).2
    rw [L.metric.symm] at h3
    rw [hD n, hD w]
    simp only [map_add, add_apply]
    rw [h1, h2, h3]
    ring
  have hderiv : ∀ z ∈ V, ∀ (c : Fin k) (w : 𝔼 (4 - k) × 𝔼 k),
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate c) (ψ z) (D z w) = w.2 c := by
    intro z hz c w
    have hyd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate c) (ψ z) :=
      ((L.coordinate_smooth c) (ψ z)).mdifferentiableAt (by simp)
    let ℓ : (𝔼 (4 - k) × 𝔼 k) →L[ℝ] ℝ :=
      (EuclideanSpace.proj c).comp (ContinuousLinearMap.snd ℝ (𝔼 (4 - k)) (𝔼 k))
    have hev : (L.coordinate c ∘ ψ) =ᶠ[𝓝 z] ℓ :=
      Filter.eventually_of_mem (hV.mem_nhds hz) fun p hp => hcoord p hp c
    have hℓ : mfderiv 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) 𝓘(ℝ, ℝ) (L.coordinate c ∘ ψ) z = ℓ := by
      rw [hev.mfderiv_eq]
      exact ℓ.mfderiv_eq
    have hc := mfderiv_comp z hyd (hψd z hz)
    rw [hℓ] at hc
    exact (congrArg (fun T => T w) hc).symm
  have hgrad : ∀ z ∈ V, ∀ c : Fin k, D z (e c) = gradFun L.metric (L.coordinate c) (ψ z) := by
    intro z hz c
    refine gradFun_unique L.metric (L.coordinate c) fun v => ?_
    obtain ⟨w, rfl⟩ := (hbij z hz).2 v
    rw [hderiv z hz c w]
    refine (hG z hz (e c) w).trans ?_
    have h0 : L.metric.inner (ψ z) (D z ((e c).1, 0)) (D z (w.1, 0)) = 0 := by
      have hz0 : D z ((e c).1, 0) = 0 := map_zero (D z)
      rw [hz0]
      exact congrArg (fun T => T (D z (w.1, 0))) (map_zero (L.metric.inner (ψ z)))
    rw [h0, zero_add]
    change inner ℝ (EuclideanSpace.single c (1 : ℝ)) w.2 = w.2 c
    rw [EuclideanSpace.inner_single_left]
    simp
  have hpullY : ∀ z ∈ V, ∀ c : Fin k,
      mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ (gradFun L.metric (L.coordinate c)) z = e c := by
    intro z hz c
    rw [mpullback_apply, ← hgrad z hz c]
    exact inverse_apply_self_of_bijective (D z) (hbij z hz) (e c)
  have hevY : ∀ c : Fin k,
      mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ (gradFun L.metric (L.coordinate c)) =ᶠ[𝓝 z₀]
        fun _ => e c :=
    fun c => Filter.eventually_of_mem (hV.mem_nhds hz₀) fun z hz => hpullY z hz c
  have hdY : ∀ (c : Fin k) (v : 𝔼 (4 - k) × 𝔼 k), fderiv ℝ
      (mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ (gradFun L.metric (L.coordinate c))) z₀ v =
        0 := by
    intro c v
    rw [(hevY c).fderiv_eq, fderiv_const_apply]
    rfl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  let Q : 𝔼 (4 - k) × 𝔼 k → ℝ := L.radialPotential ∘ ψ
  have hQ : ∀ z ∈ V, HasFDerivAt Q
      (((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ z)).comp (D z) :
        (𝔼 (4 - k) × 𝔼 k) →L[ℝ] ℝ)) z := by
    intro z hz
    have hq : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ z) :=
      (L.radialPotential_contMDiff (ψ z)).mdifferentiableAt (by simp)
    exact hasMFDerivAt_iff_hasFDerivAt.mp (hq.hasMFDerivAt.comp z (hψd z hz).hasMFDerivAt)
  have hdQe : ∀ z ∈ V, ∀ a : Fin k,
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ z) (D z (e a)) = 0 := by
    intro z hz a
    rw [hgrad z hz a]
    have h := L.mfderiv_radialPotential_jointField hR (some a) (ψ z)
    rw [show jointRate (some a) = 0 from rfl, zero_mul] at h
    exact h
  have he : ∀ a : Fin k, ‖e a‖ = 1 := fun a => by simp [e, Prod.norm_def]
  have hline : ∀ a : Fin k, ∀ p ∈ Metric.ball z₀ (r / 2), ∀ s : ℝ, |s| < r / 2 →
      Q (p + s • e a) = Q p := by
    intro a p hp s hs
    rw [Metric.mem_ball] at hp
    have hmem : ∀ τ ∈ Ioo (-(r / 2)) (r / 2), p + τ • e a ∈ V := by
      intro τ hτ
      refine hball ?_
      rw [Metric.mem_ball]
      calc dist (p + τ • e a) z₀ ≤ dist (p + τ • e a) p + dist p z₀ := dist_triangle _ _ _
        _ = |τ| + dist p z₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
        _ < r / 2 + r / 2 := add_lt_add (abs_lt.mpr hτ) hp
        _ = r := by ring
    have hd : ∀ τ ∈ Ioo (-(r / 2)) (r / 2), HasDerivAt (fun τ => Q (p + τ • e a)) 0 τ := by
      intro τ hτ
      have h := (hQ _ (hmem τ hτ)).comp_hasDerivAt τ (hasDerivAt_line p (e a) τ)
      refine h.congr_deriv ?_
      exact hdQe _ (hmem τ hτ) a
    have h0J : (0 : ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
    have h := eq_add_mul_of_hasDerivAt isOpen_Ioo (convex_Ioo _ _).isPreconnected h0J hd s
      (abs_lt.mp hs)
    simpa using h
  have hdQ : ∀ (a : Fin k) (s : ℝ), |s| < r / 2 → z₀ + s • e a ∈ V →
      (((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ (z₀ + s • e a))).comp
        (D (z₀ + s • e a)) : (𝔼 (4 - k) × 𝔼 k) →L[ℝ] ℝ)) =
      (((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ z₀)).comp (D z₀) :
        (𝔼 (4 - k) × 𝔼 k) →L[ℝ] ℝ)) := by
    intro a s hs hzs
    have hev : (fun p => Q (p + s • e a)) =ᶠ[𝓝 z₀] Q :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ (by linarith)) fun p hp =>
        hline a p hp s hs
    exact hasFDerivAt_eq_of_eventually_translate (A := fun z =>
      (((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ z)).comp (D z) :
        (𝔼 (4 - k) × 𝔼 k) →L[ℝ] ℝ))) hQ hz₀ hzs hev
  have hlineN : ∀ a : Fin k, ∀ᶠ s in 𝓝 (0 : ℝ),
      mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ (gradFun L.metric L.radialPotential)
        (z₀ + s • e a) =
      mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ (gradFun L.metric L.radialPotential) z₀ := by
    intro a
    have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < r / 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : (0 : ℝ) < r / 2)] with s hs
      simpa [Real.dist_eq] using hs
    filter_upwards [hnhds] with s hs
    have hz' : z₀ + s • e a ∈ V := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_eq_abs]
      linarith
    have h1 : (z₀ + s • e a).1 = z₀.1 := by simp [e]
    let n := mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ (gradFun L.metric L.radialPotential) z₀
    have hn0 : D z₀ n = gradFun L.metric L.radialPotential (ψ z₀) :=
      apply_inverse_of_bijective (D z₀) (hbij z₀ hz₀) _
    have hn' : D (z₀ + s • e a) n = gradFun L.metric L.radialPotential (ψ (z₀ + s • e a)) := by
      refine gradFun_unique L.metric L.radialPotential fun v => ?_
      obtain ⟨w, rfl⟩ := (hbij _ hz').2 v
      have h := congrArg (fun T => T w) (hdQ a s hs hz')
      have s1 : L.metric.inner (ψ (z₀ + s • e a)) (D (z₀ + s • e a) n) (D (z₀ + s • e a) w)
          = L.metric.inner (ψ z₀) (D z₀ (n.1, 0)) (D z₀ (w.1, 0)) + inner ℝ n.2 w.2 := by
        rw [← hfirst' _ hz' z₀ hz₀ h1]
        exact hG _ hz' n w
      have s3 : L.metric.inner (ψ z₀) (D z₀ n) (D z₀ w) =
          mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ z₀) (D z₀ w) := by
        rw [hn0]
        exact inner_gradFun _ _ _ _
      exact s1.trans ((hG z₀ hz₀ n w).symm.trans (s3.trans h.symm))
    rw [mpullback_apply, ← hn']
    exact inverse_apply_self_of_bijective _ (hbij _ hz') n
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hman : IsManifold (𝓡 4) (minSmoothness ℝ 2) L.Limit := IsManifold.of_le hn
  have htransfer : ∀ (A B : (p : L.Limit) → TangentSpace (𝓡 4) p),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, A p⟩ : TangentBundle (𝓡 4) L.Limit)) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, B p⟩ : TangentBundle (𝓡 4) L.Limit)) →
      fderiv ℝ (mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ B) z₀
          (mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ A z₀) -
        fderiv ℝ (mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ A) z₀
          (mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ B z₀) = 0 →
      mlieBracket (𝓡 4) A B (ψ z₀) = 0 := by
    intro A B hA hB h0
    have key := mpullback_mlieBracket (I := 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k)) (I' := 𝓡 4) (f := ψ)
      (V := A) (W := B) (x₀ := z₀) ((hA (ψ z₀)).mdifferentiableAt (by simp))
      ((hB (ψ z₀)).mdifferentiableAt (by simp)) (hψc z₀ hz₀) hn
    rw [← mlieBracketWithin_univ (I := 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k)),
      mlieBracketWithin_eq_lieBracketWithin, mpullback_apply] at key
    have h1 : lieBracketWithin ℝ (mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ A)
        (mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ B) univ z₀ = 0 := by
      erw [lieBracketWithin_univ]
      exact h0
    exact (apply_inverse_of_bijective (D z₀) (hbij z₀ hz₀) _).symm.trans
      ((congrArg (D z₀) (key.trans h1)).trans (map_zero _))
  have hhalf : ∀ z, mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ
      (fun p => (1 / 2 : ℝ) • gradFun L.metric L.radialPotential p) z =
      (1 / 2 : ℝ) • mpullback 𝓘(ℝ, 𝔼 (4 - k) × 𝔼 k) (𝓡 4) ψ
        (gradFun L.metric L.radialPotential) z := by
    intro z
    rw [mpullback_apply, mpullback_apply, map_smul]
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · refine htransfer _ _ (L.jointField_contMDiff none) (L.jointField_contMDiff (some a)) ?_
    refine (congrArg₂ HSub.hSub (hdY a _) ?_).trans (sub_zero _)
    erw [hpullY z₀ hz₀ a]
    refine fderiv_apply_eq_zero_of_eventually_line ?_
    filter_upwards [hlineN a] with s hs
    rw [hhalf, hhalf, hs]
    rfl
  · refine htransfer _ _ (L.jointField_contMDiff (some a)) (L.jointField_contMDiff (some b)) ?_
    exact (congrArg₂ HSub.hSub (hdY b _) (hdY a _)).trans (sub_zero _)

end SplitStaticLimit

/-- **`RadialFieldsCommuteStatement` holds**: on a static split limit with the radial
identities, `[∇q / 2, ∇yₐ] = 0` and `[∇yₐ, ∇y_b] = 0` (on `{q > 0}`, indeed everywhere). -/
theorem radialFieldsCommute (k : ℕ) : RadialFieldsCommuteStatement.{u} E k :=
  fun _ _ _ L hR x _ => L.radialFields_bracket_eq_zero hR x

/-- The radial translation flow over the generic commuting-flow child alone. -/
theorem radialTranslationFlow_of_commutingFlowAction {k m : ℕ}
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u}) :
    RadialTranslationFlowStatement.{u} E k m :=
  radialTranslationFlow_of_children hG (radialFieldsCommute k)

end RicciFlow.Bamler.Structure
