/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.IsolatedOrbifoldAlmostFlatSplit
import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Children (Fo-1) and (Fo-3) of (F-1o), box 2.18(e) `hflat`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form.

* (Fo-1) `orbifoldLinearNormalisation : OrbifoldLinearNormalisationStatement`: the spectral
  square root `T = H^{1/2}` of the `h(0)`-operator `H`, built from an orthonormal eigenbasis of
  `H`. A linear isometry `γ` preserving `h(0)` commutes with `H`, hence maps each eigenvector to
  an eigenvector with the same eigenvalue, on which `T` acts by the same scalar `√λ`.
* (Fo-3) `riemannianNearOriginComparison : RiemannianNearOriginComparisonStatement`: the
  `K`-bi-Lipschitz chart comparison `exists_open_riemannianEDistOf_comparison` at `0` with
  `K = 1 + ε`, read in the identity chart of `ℝ⁴`, where the frozen norm is `|T (b - a)|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## (Fo-1) linear normalisation -/

/-- **Commuting square root of a positive definite form.** On a finite-dimensional real inner
product space, a symmetric positive definite bilinear form `B` invariant under a set `S` of
linear isometries has a linear automorphism `T` commuting with `S` and with `|T v|² = B(v, v)`. -/
theorem exists_sqrt_form_commuting {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set (E ≃ₗᵢ[ℝ] E)) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hinv : ∀ γ ∈ S, ∀ v w, B (γ v) (γ w) = B v w) :
    ∃ T : E ≃L[ℝ] E, (∀ γ ∈ S, ∀ v, T (γ v) = γ (T v)) ∧ ∀ v, ‖T v‖ ^ 2 = B v v := by
  -- the operator `H` with `⟪H v, w⟫ = B v w`
  let R : E → E := fun v => (InnerProductSpace.toDual ℝ E).symm (B v)
  have hR : ∀ v w, ⟪R v, w⟫_ℝ = B v w := fun v w => InnerProductSpace.toDual_symm_apply
  let H : E →ₗ[ℝ] E :=
    { toFun := R
      map_add' := fun u v => ext_inner_right ℝ fun w => by
        rw [inner_add_left, hR, hR, hR, map_add, add_apply]
      map_smul' := fun c v => ext_inner_right ℝ fun w => by
        rw [real_inner_smul_left, hR, hR, map_smul, smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  have hH : ∀ v w, ⟪H v, w⟫_ℝ = B v w := hR
  have hHs : H.IsSymmetric := fun v w => by
    rw [hH, real_inner_comm, hH, hsymm]
  -- `H` commutes with every `γ ∈ S`
  have hHγ : ∀ γ ∈ S, ∀ u, H (γ u) = γ (H u) := by
    intro γ hγ u
    refine ext_inner_right ℝ fun w => ?_
    have hw : w = γ (γ.symm w) := (γ.apply_symm_apply w).symm
    rw [hH, hw, hinv γ hγ, ← hH, LinearIsometryEquiv.inner_map_map]
  -- an orthonormal eigenbasis
  set b := hHs.eigenvectorBasis rfl with hb
  set lam := hHs.eigenvalues rfl with hlamdef
  have hHb : ∀ i, H (b i) = lam i • b i := fun i => by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hHs.apply_eigenvectorBasis rfl i
  have hlam : ∀ i, 0 < lam i := by
    intro i
    have h1 := hpos (b i) (b.orthonormal.ne_zero i)
    rw [← hH, hHb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    simpa using h1
  -- the square root `T₀ = ∑ √λᵢ ⟪bᵢ, ·⟫ bᵢ`
  let s : Fin (Module.finrank ℝ E) → ℝ := fun i => Real.sqrt (lam i)
  let F : E → E := fun v => ∑ i, (s i * ⟪b i, v⟫_ℝ) • b i
  let T₀ : E →ₗ[ℝ] E :=
    { toFun := F
      map_add' := fun u v => by
        simp only [F, inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [F, real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring_nf }
  have hT₀ : ∀ v, T₀ v = ∑ i, (s i * ⟪b i, v⟫_ℝ) • b i := fun v => rfl
  have hcoef : ∀ v j, ⟪b j, T₀ v⟫_ℝ = s j * ⟪b j, v⟫_ℝ := fun v j => by
    rw [hT₀, b.orthonormal.inner_right_fintype]
  -- `|T₀ v|² = B v v`
  have hnorm : ∀ v, ‖T₀ v‖ ^ 2 = B v v := by
    intro v
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner, ← hH, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, hcoef, hHs v (b i), hHb, real_inner_smul_right, real_inner_comm (b i) v]
    have hs : s i * s i = lam i := Real.mul_self_sqrt (hlam i).le
    linear_combination (⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ) * hs
  -- `T₀` acts by `√μ` on a `μ`-eigenvector
  have hkey : ∀ (μ : ℝ) (u : E), H u = μ • u → T₀ u = Real.sqrt μ • u := by
    intro μ u hu
    conv_rhs => rw [← b.sum_repr' u, Finset.smul_sum]
    rw [hT₀]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    have hc : lam i * ⟪b i, u⟫_ℝ = μ * ⟪b i, u⟫_ℝ := by
      rw [← real_inner_smul_left, ← hHb, hHs, hu, real_inner_smul_right]
    rcases mul_eq_zero.1 (show (lam i - μ) * ⟪b i, u⟫_ℝ = 0 by linear_combination hc) with
      h0 | h0
    · have : lam i = μ := by linarith
      simp only [s, this]
    · rw [h0]; ring
  -- commuting with `S`
  have hcomm : ∀ γ ∈ S, ∀ v, T₀ (γ v) = γ (T₀ v) := by
    intro γ hγ v
    have hL : T₀ ∘ₗ γ.toLinearEquiv.toLinearMap = γ.toLinearEquiv.toLinearMap ∘ₗ T₀ := by
      refine b.toBasis.ext fun i => ?_
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      rw [hkey (lam i) (γ (b i)) (by rw [hHγ γ hγ, hHb, map_smul]),
        hkey (lam i) (b i) (hHb i), map_smul]
    exact LinearMap.congr_fun hL v
  -- `T₀` is injective
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h1 := hnorm v
    rw [hv, norm_zero] at h1
    have := hpos v hne
    simp at h1
    linarith
  let T : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo T₀ hinj).toContinuousLinearEquiv
  have hT : ∀ v, T v = T₀ v := fun v => rfl
  exact ⟨T, fun γ hγ v => by rw [hT, hT, hcomm γ hγ], fun v => by rw [hT, hnorm]⟩

/-- **(Fo-1) PROVED: linear normalisation of a `Γ`-invariant metric at `0`.** -/
theorem orbifoldLinearNormalisation : OrbifoldLinearNormalisationStatement := by
  intro Γ h hΓ
  obtain ⟨T, hTΓ, hTn⟩ := exists_sqrt_form_commuting (Γ : Set (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴))
    (h.inner 0 : 𝔼⁴ →L[ℝ] 𝔼⁴ →L[ℝ] ℝ) (fun v w => h.symm 0 v w) (fun v hv => h.pos 0 v hv)
    (fun γ hγ v w => by
      have := hΓ γ hγ 0 v w
      rwa [map_zero] at this)
  exact ⟨T, fun γ hγ v => hTΓ γ hγ v, hTn⟩

/-! ## (Fo-3) near-origin comparison -/

/-- **(Fo-3) PROVED: a smooth metric on `ℝ⁴` is `(1 ± ε)`-Euclidean in the frame `T` near `0`.** -/
theorem riemannianNearOriginComparison : RiemannianNearOriginComparisonStatement := by
  intro h T hT ε hε
  obtain ⟨U, h0U, -, hcomp⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_open_riemannianEDistOf_comparison h (0 : 𝔼⁴)
      (K := 1 + ε) (by linarith)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp U.isOpen 0 h0U
  refine ⟨ρ₀, hρ₀, fun a ha b hb => ?_⟩
  have key := hcomp a (hball ha) b (hball hb)
  simp only [TangentBundle.symmL_model_space, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq] at key
  obtain ⟨k1, k2⟩ := key
  have hN : √(h.inner 0 (b - a) (b - a)) = dist (T a) (T b) := by
    rw [← hT, Real.sqrt_sq (norm_nonneg _), map_sub, dist_eq_norm, norm_sub_rev]
  change ENNReal.ofReal √(h.inner 0 (b - a) (b - a)) ≤ _ at k1
  change _ ≤ _ * ENNReal.ofReal √(h.inner 0 (b - a) (b - a)) at k2
  rw [hN] at k1 k2
  set d := DifferentialGeometry.riemannianEDistOf h a b with hd
  set D := dist (T a) (T b) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hK : 0 < 1 + ε := by linarith
  rw [← ENNReal.ofReal_mul hK.le] at k2
  have hdfin : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top k2
  have h2 : d.toReal ≤ (1 + ε) * D := ENNReal.toReal_le_of_le_ofReal (by positivity) k2
  rw [← ENNReal.ofReal_toReal hdfin, ← ENNReal.ofReal_mul hK.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at k1
  have hd0 : 0 ≤ d.toReal := ENNReal.toReal_nonneg
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · nlinarith [mul_nonneg (sq_nonneg ε) hD0]

end RicciFlow.Bamler.Structure
