/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib

/-! # Holonomy of a flat cone: a periodic flat development forces angle at least `2π`

Coordinates `(θ, r, y) ∈ ℝ × ℝ × ℝ^k` carry the flat cone metric `dr² + r² dθ² + |dy|²` on
`r > 0`. If `Φ : ℝ × ℝ × ℝ^k → W`, with `dim W = k + 2`, is smooth on `r > 0`, pulls the
Euclidean metric back to the flat cone metric there, and is `ℓ`-periodic in `θ` with `ℓ > 0`,
then `2π ≤ ℓ` (`two_pi_le_of_flatConeDevelopment`).

Proof. Polarizing, `⟪DΦ v, DΦ w⟫ = v_r w_r + r² v_θ w_θ + ⟪v_y, w_y⟫`. Differentiating this
identity and using the symmetry of `D²Φ` (Koszul), `⟪D²Φ(u, v), DΦ w⟫` is the Christoffel
symbol of the flat cone metric; since `DΦ` is onto, `D²Φ(∂_θ, ∂_r) = r⁻¹ DΦ ∂_θ` and
`D²Φ(∂_θ, ∂_θ) = -r DΦ ∂_r`. Along `r = 1, y = 0`, `u = Φ_r` and `v = Φ_θ` satisfy
`u' = v`, `v' = -u`, so `⟪u θ, u 0⟫ = cos θ`; periodicity of `u` gives `cos ℓ = 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace RicciFlow.Analysis.Manifold

variable {k : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Polarization of the flat cone metric.** -/
theorem flatCone_inner_of_norm_sq
    (D : (ℝ × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] W) (r : ℝ)
    (hD : ∀ v : ℝ × ℝ × EuclideanSpace ℝ (Fin k),
      ‖D v‖ ^ 2 = v.2.1 ^ 2 + r ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2)
    (v w : ℝ × ℝ × EuclideanSpace ℝ (Fin k)) :
    ⟪D v, D w⟫ = v.2.1 * w.2.1 + r ^ 2 * (v.1 * w.1) + ⟪v.2.2, w.2.2⟫ := by
  have h1 := hD (v + w)
  rw [map_add, norm_add_sq_real, hD v, hD w] at h1
  simp only [Prod.fst_add, Prod.snd_add, norm_add_sq_real] at h1
  linear_combination (1 / 2 : ℝ) * h1

/-- A linear map whose square norm is the flat cone metric at `r > 0` is onto when
`dim W = k + 2`. -/
theorem flatCone_surjective [FiniteDimensional ℝ W] (hW : Module.finrank ℝ W = k + 2)
    (D : (ℝ × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] W) {r : ℝ} (hr : 0 < r)
    (hD : ∀ v : ℝ × ℝ × EuclideanSpace ℝ (Fin k),
      ‖D v‖ ^ 2 = v.2.1 ^ 2 + r ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2) :
    Function.Surjective D := by
  have hinj : Function.Injective (D : (ℝ × ℝ × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ] W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h := hD v
    have hv' : D v = 0 := hv
    rw [hv', norm_zero] at h
    have h1 : v.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.2.1, sq_nonneg v.1, sq_nonneg ‖v.2.2‖]
    have h2 : r ^ 2 * v.1 ^ 2 = 0 := by
      nlinarith [sq_nonneg v.2.1, mul_nonneg (sq_nonneg r) (sq_nonneg v.1), sq_nonneg ‖v.2.2‖]
    have h3 : ‖v.2.2‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg v.2.1, mul_nonneg (sq_nonneg r) (sq_nonneg v.1), sq_nonneg ‖v.2.2‖]
    have hr2 : r ^ 2 ≠ 0 := by positivity
    have e1 : v.2.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    have e2 : v.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 h2).resolve_left hr2)
    have e3 : v.2.2 = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3)
    ext <;> simp [e1, e2, e3]
  have hdim : Module.finrank ℝ (ℝ × ℝ × EuclideanSpace ℝ (Fin k)) = Module.finrank ℝ W := by
    rw [hW, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
    ring
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj

/-- A vector orthogonal to the range of a surjective map is zero. -/
theorem eq_zero_of_inner_range_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : V →L[ℝ] W) (hD : Function.Surjective D) (x : W) (hx : ∀ w, ⟪x, D w⟫ = 0) :
    x = 0 := by
  obtain ⟨w, hw⟩ := hD x
  have := hx w
  rw [hw] at this
  exact inner_self_eq_zero.1 this

variable [FiniteDimensional ℝ W]

/-- The set `r > 0` is open. -/
theorem isOpen_flatConeSector :
    IsOpen {p : ℝ × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1} :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)

omit [FiniteDimensional ℝ W] in
/-- **Differentiated metric identity.** At `r > 0`,
`⟪D²Φ(u, v), DΦ w⟫ + ⟪D²Φ(u, w), DΦ v⟫ = 2 r u_r v_θ w_θ`. -/
theorem flatCone_deriv_identity (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → W)
    (hsmooth : ContDiffOn ℝ ∞ Φ {p | 0 < p.2.1})
    (hiso : ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 → ∀ v,
      ‖fderiv ℝ Φ p v‖ ^ 2 = v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin k)) (hp : 0 < p.2.1)
    (u v w : ℝ × ℝ × EuclideanSpace ℝ (Fin k)) :
    ⟪fderiv ℝ (fderiv ℝ Φ) p u v, fderiv ℝ Φ p w⟫ +
        ⟪fderiv ℝ (fderiv ℝ Φ) p u w, fderiv ℝ Φ p v⟫ =
      2 * p.2.1 * u.2.1 * (v.1 * w.1) := by
  have hat : ContDiffAt ℝ ∞ Φ p := hsmooth.contDiffAt (isOpen_flatConeSector.mem_nhds hp)
  have hG : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
    (hat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => p + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have hG' : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) p) (p + (0 : ℝ) • u) := by
    simpa using hG.hasFDerivAt
  have hGl : HasDerivAt (fun s : ℝ => fderiv ℝ Φ (p + s • u))
      (fderiv ℝ (fderiv ℝ Φ) p u) 0 := hG'.comp_hasDerivAt 0 hline
  have happ : ∀ a : ℝ × ℝ × EuclideanSpace ℝ (Fin k),
      HasDerivAt (fun s : ℝ => fderiv ℝ Φ (p + s • u) a)
        (fderiv ℝ (fderiv ℝ Φ) p u a) 0 := fun a => by
    exact (ContinuousLinearMap.apply ℝ W a).hasFDerivAt.comp_hasDerivAt 0 hGl
  have hφ := (happ v).inner ℝ (happ w)
  simp only [zero_smul, add_zero] at hφ
  have hψ : HasDerivAt (fun s : ℝ => v.2.1 * w.2.1 + (p.2.1 + s * u.2.1) ^ 2 * (v.1 * w.1) +
      ⟪v.2.2, w.2.2⟫) (2 * p.2.1 * u.2.1 * (v.1 * w.1)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const u.2.1).const_add p.2.1).pow 2
    have h2 := ((h1.mul_const (v.1 * w.1)).const_add (v.2.1 * w.2.1)).add_const
      ⟪v.2.2, w.2.2⟫
    convert h2 using 1
    · funext s
      simp only [Pi.pow_apply, id_eq]
    · simp only [id_eq, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, zero_mul,
        add_zero]
      ring
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • u ∈ {q : ℝ × ℝ × EuclideanSpace ℝ (Fin k) | 0 < q.2.1} :=
    hline.continuousAt.preimage_mem_nhds (by simpa using isOpen_flatConeSector.mem_nhds hp)
  have heq : (fun s : ℝ => ⟪fderiv ℝ Φ (p + s • u) v, fderiv ℝ Φ (p + s • u) w⟫) =ᶠ[𝓝 0]
      (fun s : ℝ => v.2.1 * w.2.1 + (p.2.1 + s * u.2.1) ^ 2 * (v.1 * w.1) +
        ⟪v.2.2, w.2.2⟫) := by
    filter_upwards [hev] with s hs
    have := flatCone_inner_of_norm_sq (fderiv ℝ Φ (p + s • u)) (p + s • u).2.1
      (hiso _ hs) v w
    rw [this]
    simp
  have hu := hφ.unique (hψ.congr_of_eventuallyEq heq)
  rw [real_inner_comm (fderiv ℝ Φ p v)]
  linarith

/-- **The Christoffel identities of the flat cone.** At `r > 0`,
`D²Φ(∂_θ, ∂_r) = r⁻¹ DΦ ∂_θ` and `D²Φ(∂_θ, ∂_θ) = -r DΦ ∂_r`. -/
theorem flatCone_second_deriv (hW : Module.finrank ℝ W = k + 2)
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → W)
    (hsmooth : ContDiffOn ℝ ∞ Φ {p | 0 < p.2.1})
    (hiso : ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 → ∀ v,
      ‖fderiv ℝ Φ p v‖ ^ 2 = v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2)
    (p : ℝ × ℝ × EuclideanSpace ℝ (Fin k)) (hp : 0 < p.2.1) :
    fderiv ℝ (fderiv ℝ Φ) p (1, 0, 0) (0, 1, 0) = p.2.1⁻¹ • fderiv ℝ Φ p (1, 0, 0) ∧
    fderiv ℝ (fderiv ℝ Φ) p (1, 0, 0) (1, 0, 0) = -p.2.1 • fderiv ℝ Φ p (0, 1, 0) := by
  have hat : ContDiffAt ℝ ∞ Φ p := hsmooth.contDiffAt (isOpen_flatConeSector.mem_nhds hp)
  have hsymm : IsSymmSndFDerivAt ℝ Φ p := hat.isSymmSndFDerivAt (by simp)
  set H := fderiv ℝ (fderiv ℝ Φ) p
  set D := fderiv ℝ Φ p
  have key := flatCone_deriv_identity Φ hsmooth hiso p hp
  have hpol := flatCone_inner_of_norm_sq D p.2.1 (hiso p hp)
  have hsurj := flatCone_surjective hW D hp (hiso p hp)
  have hS : ∀ a b c : ℝ × ℝ × EuclideanSpace ℝ (Fin k), ⟪H a b, D c⟫ = ⟪H b a, D c⟫ :=
    fun a b c => by rw [hsymm a b]
  have hr : p.2.1 ≠ 0 := hp.ne'
  let eθ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) := (1, 0, 0)
  let er : ℝ × ℝ × EuclideanSpace ℝ (Fin k) := (0, 1, 0)
  constructor
  · rw [← sub_eq_zero]
    refine eq_zero_of_inner_range_eq_zero D hsurj _ fun w => ?_
    have k1 := key eθ er w
    have k2 := key er eθ w
    have k3 := key w eθ er
    have s1 := hS eθ er w
    have s2 := hS eθ w er
    have s3 := hS er w eθ
    have hp1 := hpol eθ w
    simp only [eθ, er, mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero,
      inner_zero_left] at k1 k2 k3 hp1
    simp only [inner_sub_left, real_inner_smul_left]
    rw [hp1, show p.2.1⁻¹ * (p.2.1 ^ 2 * w.1) = p.2.1 * w.1 by field_simp]
    linear_combination (k1 + k2 - k3 + s1 - s2 - s3) / 2
  · rw [← sub_eq_zero]
    refine eq_zero_of_inner_range_eq_zero D hsurj _ fun w => ?_
    have k1 := key eθ eθ w
    have k2 := key w eθ eθ
    have s1 := hS eθ w eθ
    have hp1 := hpol er w
    simp only [eθ, er, mul_zero, zero_mul, mul_one, one_mul, add_zero,
      inner_zero_left] at k1 k2 hp1
    simp only [inner_sub_left, real_inner_smul_left]
    rw [hp1]
    linear_combination k1 - k2 / 2 - s1

/-- **Holonomy of the flat cone.** A map `Φ` of `ℝ × ℝ × ℝ^k` into `W`, `dim W = k + 2`, smooth
on `r > 0`, pulling the Euclidean metric back to `dr² + r² dθ² + |dy|²` there and `ℓ`-periodic
in `θ` with `ℓ > 0`, forces `2π ≤ ℓ`. -/
theorem two_pi_le_of_flatConeDevelopment (hW : Module.finrank ℝ W = k + 2)
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → W) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsmooth : ContDiffOn ℝ ∞ Φ {p | 0 < p.2.1})
    (hper : ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), Φ (p + (ℓ, 0, 0)) = Φ p)
    (hiso : ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 → ∀ v,
      ‖fderiv ℝ Φ p v‖ ^ 2 = v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2) :
    2 * Real.pi ≤ ℓ := by
  let c : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin k) := fun θ => (θ, 1, 0)
  have hc : ∀ θ, HasDerivAt c (1, 0, 0) θ := fun θ =>
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))
  have hc1 : ∀ θ, 0 < (c θ).2.1 := fun _ => one_pos
  let u : ℝ → W := fun θ => fderiv ℝ Φ (c θ) (0, 1, 0)
  let v : ℝ → W := fun θ => fderiv ℝ Φ (c θ) (1, 0, 0)
  have hdir : ∀ θ (a : ℝ × ℝ × EuclideanSpace ℝ (Fin k)), HasDerivAt
      (fun s => fderiv ℝ Φ (c s) a) (fderiv ℝ (fderiv ℝ Φ) (c θ) (1, 0, 0) a) θ := by
    intro θ a
    have hat : ContDiffAt ℝ ∞ Φ (c θ) :=
      hsmooth.contDiffAt (isOpen_flatConeSector.mem_nhds (hc1 θ))
    have hG : DifferentiableAt ℝ (fderiv ℝ Φ) (c θ) :=
      (hat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    exact (ContinuousLinearMap.apply ℝ W a).hasFDerivAt.comp_hasDerivAt θ
      (hG.hasFDerivAt.comp_hasDerivAt θ (hc θ))
  have hu : ∀ θ, HasDerivAt u (v θ) θ := fun θ => by
    have := hdir θ (0, 1, 0)
    rw [(flatCone_second_deriv hW Φ hsmooth hiso (c θ) (hc1 θ)).1] at this
    simpa [c] using this
  have hv : ∀ θ, HasDerivAt v (-u θ) θ := fun θ => by
    have := hdir θ (1, 0, 0)
    rw [(flatCone_second_deriv hW Φ hsmooth hiso (c θ) (hc1 θ)).2] at this
    simpa [c] using this
  set a := u 0 with ha
  let h : ℝ → ℝ := fun θ => ⟪u θ, a⟫
  let g : ℝ → ℝ := fun θ => ⟪v θ, a⟫
  have hh : ∀ θ, HasDerivAt h (g θ) θ := fun θ => by
    simpa using (hu θ).inner ℝ (hasDerivAt_const θ a)
  have hg : ∀ θ, HasDerivAt g (-h θ) θ := fun θ => by
    simpa [inner_neg_left] using (hv θ).inner ℝ (hasDerivAt_const θ a)
  let E : ℝ → ℝ := fun θ => (h θ - Real.cos θ) ^ 2 + (g θ + Real.sin θ) ^ 2
  have hE : ∀ θ, HasDerivAt E 0 θ := fun θ => by
    have := (((hh θ).sub (Real.hasDerivAt_cos θ)).pow 2).add
      (((hg θ).add (Real.hasDerivAt_sin θ)).pow 2)
    convert this using 1
    simp only [Pi.sub_apply, Pi.add_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one]
    ring
  have hEc : ∀ θ, E θ = E 0 := fun θ =>
    is_const_of_deriv_eq_zero (fun x => (hE x).differentiableAt) (fun x => (hE x).deriv) θ 0
  have hpol0 := flatCone_inner_of_norm_sq (fderiv ℝ Φ (c 0)) 1
    (by simpa [c] using hiso (c 0) (hc1 0))
  have h0 : h 0 = 1 := by
    have := hpol0 (0, 1, 0) (0, 1, 0)
    simpa [h, ha, u] using this
  have g0 : g 0 = 0 := by
    have := hpol0 (1, 0, 0) (0, 1, 0)
    simpa [g, ha, u, v] using this
  have hE0 : E 0 = 0 := by simp [E, h0, g0]
  have hper' : ∀ q, fderiv ℝ Φ (q + (ℓ, 0, 0)) = fderiv ℝ Φ q := fun q => by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f => fderiv ℝ f q) (funext hper)
  have hℓu : u ℓ = u 0 := by
    have e : c ℓ = c 0 + (ℓ, 0, 0) := by simp [c]
    simp only [u]
    rw [e, hper']
  have hcos : Real.cos ℓ = 1 := by
    have e := hEc ℓ
    rw [hE0] at e
    have hx : (h ℓ - Real.cos ℓ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (h ℓ - Real.cos ℓ), sq_nonneg (g ℓ + Real.sin ℓ)]
    have h1 : h ℓ = Real.cos ℓ := sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx)
    have h2 : h ℓ = h 0 := by simp only [h, hℓu]
    linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff ℓ).1 hcos
  have hpi := Real.pi_pos
  have hmpos : (0 : ℝ) < m := by
    by_contra hneg
    have hneg' : (m : ℝ) ≤ 0 := le_of_not_gt hneg
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by
    have h0' : (0 : ℤ) < m := by exact_mod_cast hmpos
    exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  rw [← hm]
  nlinarith

end RicciFlow.Analysis.Manifold
