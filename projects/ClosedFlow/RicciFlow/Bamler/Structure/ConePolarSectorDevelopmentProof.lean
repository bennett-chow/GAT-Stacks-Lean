/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitSectorChartProof

/-! # (S-c) the Euclidean development of a cone sector (J566)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7186–7199 (the polar development used
in (b-2) of `Lem_weak_bckwds_pseudo`). Pure Euclidean geometry: no Ricci-flow input.

J551's (S-c) `ConePolarSectorDevelopmentStatement` is proved here. With `x(v) = (r₀ + v₀, v₁)`
and `y(v) = (v₂, …, v_{N-1})`, the development is `dev = Φ ∘ P` for the polar map

`P v = (‖x‖, φ₀ + arctan (x₂ / x₁), y₀ + y(v))` (`conePolarSectorMap`),

which on the half space `{x₁ > 0}` is smooth, injective, and pulls `dr² + r² dφ² + |dy|²` back to
the Euclidean metric. On the sector `{|v₁| cos α < (v₀ + r) sin α}` (`0 < r ≤ r₀`,
`0 < α ≤ π/2`) one has `x₁ > 0` and `|arctan (x₂/x₁)| < α` (`conePolarSector_angle`); two angles
of `(φ₀ - α, φ₀ + α)` differ by less than `2α ≤ θ`, so `θ`-periodicity and injectivity of `Φ` on
a period give injectivity of `dev`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D), (D-K),
(K1), (K1-a), (SC) or (FX) is used; no `hessTensorAt`, no `NashRow*` input.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The polar map of the right half space -/

/-- The coordinates `(v₂, …, v_{N-1})` of `v ∈ ℝᴺ`, as a continuous linear map `ℝᴺ → ℝᴺ⁻²`. -/
def conePolarTailCLM (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N - 2)) :=
  (EuclideanSpace.equiv (Fin (N - 2)) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun m : Fin (N - 2) =>
      EuclideanSpace.proj (𝕜 := ℝ) (⟨m.1 + 2, by have := m.isLt; omega⟩ : Fin N)

theorem conePolarTailCLM_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (m : Fin (N - 2)) :
    conePolarTailCLM N v m = v ⟨m.1 + 2, by have := m.isLt; omega⟩ :=
  rfl

/-- **The polar map** `P v = (‖x‖, φ₀ + arctan (x₂ / x₁), y₀ + (v₂, …, v_{N-1}))` with
`x = (r₀ + v₀, v₁)` and `p₀ = (r₀, φ₀, y₀)`. -/
def conePolarSectorMap (N : ℕ) (hN : 2 ≤ N) (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2))) :
    EuclideanSpace ℝ (Fin N) → ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2)) := fun v =>
  (√((p₀.1 + v ⟨0, by omega⟩) ^ 2 + v ⟨1, by omega⟩ ^ 2),
    p₀.2.1 + Real.arctan (v ⟨1, by omega⟩ * (p₀.1 + v ⟨0, by omega⟩)⁻¹),
    p₀.2.2 + conePolarTailCLM N v)

/-! ## Children -/

/-- **(S-c1) the polar map is a Riemannian isometry onto the cone metric.** On `{x₁ > 0}`,
`|dP u|²_cone = (dP u)₁² + ρ² (dP u)₂² + |(dP u)₃|² = |u|²`. -/
def ConePolarSectorMapIsometricStatement : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N) (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2)))
    (v : EuclideanSpace ℝ (Fin N)), 0 < p₀.1 + v ⟨0, by omega⟩ →
    ∃ P' : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2)),
      HasFDerivAt (conePolarSectorMap N hN p₀) P' v ∧
      ∀ u : EuclideanSpace ℝ (Fin N), (P' u).1 ^ 2 + (conePolarSectorMap N hN p₀ v).1 ^ 2 *
        (P' u).2.1 ^ 2 + ‖(P' u).2.2‖ ^ 2 = ‖u‖ ^ 2

/-- **(S-c2) the polar map is smooth on the right half space.** -/
def ConePolarSectorMapSmoothStatement : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N) (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2))),
    ContDiffOn ℝ ∞ (conePolarSectorMap N hN p₀) {v | 0 < p₀.1 + v ⟨0, by omega⟩}

/-- **(S-c3) the polar map is injective on the right half space.** -/
def ConePolarSectorMapInjStatement : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N) (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2))),
    InjOn (conePolarSectorMap N hN p₀) {v | 0 < p₀.1 + v ⟨0, by omega⟩}

/-! ## Proved pieces -/

/-- **The sector lies in the right half space, within angle `α` of the axis.** For
`r ≤ r₀` and `0 < α ≤ π/2`, `|vⱼ| cos α < (vᵢ + r) sin α` gives `r₀ + vᵢ > 0` and
`|arctan (vⱼ / (r₀ + vᵢ))| < α`. -/
theorem conePolarSector_angle {N : ℕ} {i j : Fin N} {r₀ r α : ℝ}
    {v : EuclideanSpace ℝ (Fin N)} (hrr : r ≤ r₀) (hα : 0 < α)
    (hαpi : α ≤ Real.pi / 2) (hv : v ∈ weakBckwdsDevSectorProduct i j r α) :
    0 < r₀ + v i ∧ |Real.arctan (v j * (r₀ + v i)⁻¹)| < α := by
  have hv' : |v j| * Real.cos α < (v i + r) * Real.sin α := hv
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hαpi⟩
  have hbc := mul_nonneg (abs_nonneg (v j)) hcos
  have h0 : 0 < v i + r := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right (not_lt.1 h) hsin.le
    linarith
  have hx : 0 < r₀ + v i := by linarith
  refine ⟨hx, ?_⟩
  have hb : |v j| * Real.cos α < (r₀ + v i) * Real.sin α := by
    have := mul_le_mul_of_nonneg_right (show v i + r ≤ r₀ + v i by linarith) hsin.le
    linarith
  rcases eq_or_lt_of_le hαpi with h | h
  · rw [h]
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  · have hcos' : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have ht : |v j * (r₀ + v i)⁻¹| < Real.tan α := by
      rw [← div_eq_mul_inv, abs_div, abs_of_pos hx, div_lt_iff₀ hx, Real.tan_eq_sin_div_cos,
        div_mul_eq_mul_div, lt_div_iff₀ hcos']
      linarith
    have hA : Real.arctan (Real.tan α) = α := Real.arctan_tan (by linarith) h
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    refine abs_lt.2 ⟨?_, ?_⟩
    · have := Real.arctan_strictMono ht1
      rwa [Real.arctan_neg, hA] at this
    · have := Real.arctan_strictMono ht2
      rwa [hA] at this

/-- The polar map sends `0` to `p₀` (`r₀ > 0`). -/
theorem conePolarSectorMap_zero {N : ℕ} (hN : 2 ≤ N)
    (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2))) (hp : 0 < p₀.1) :
    conePolarSectorMap N hN p₀ 0 = p₀ := by
  simp [conePolarSectorMap, Real.sqrt_sq hp.le]

/-! ## The glue -/

/-- **(S-c) over (S-c1), (S-c2), (S-c3).** `dev = Φ ∘ P`, `i = 0`, `j = 1`. Smooth: `P` smooth
on the sector (inside `{x₁ > 0}`) with values in `{ρ > 0}`, where `Φ` is smooth. Injective: reduce
both angles mod `θ` into `[0, θ)`; `Φ` injective there gives equal radii, tails and reduced
angles; the angles differ by an integer multiple of `θ` of size `< 2α ≤ θ`, hence agree; then
`P v = P w` and (S-c3). Euclidean: chain rule for `mfderiv` and (S-c1). `dev 0 = Φ p₀`. -/
theorem conePolarSectorDevelopment_of_children
    (hiso : ConePolarSectorMapIsometricStatement) (hsm : ConePolarSectorMapSmoothStatement)
    (hinj : ConePolarSectorMapInjStatement) :
    ConePolarSectorDevelopmentStatement.{u} := by
  intro I F c N hN θ s Φ hΦ p₀ r α hr hrp hα hαθ hαpi
  unfold ConePolarChartOn at hΦ
  obtain ⟨hΦsm, hΦper, hΦinj, hΦmet⟩ := hΦ
  have hθ : 0 < θ := by linarith
  have hr₀ : 0 < p₀.1 := lt_of_lt_of_le hr hrp
  have hS : ∀ v ∈ weakBckwdsDevSectorProduct (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ r α,
      0 < p₀.1 + v ⟨0, by omega⟩ ∧
        |Real.arctan (v ⟨1, by omega⟩ * (p₀.1 + v ⟨0, by omega⟩)⁻¹)| < α :=
    fun v hv => conePolarSector_angle hrp hα hαpi hv
  have hpos : ∀ v : EuclideanSpace ℝ (Fin N), 0 < p₀.1 + v ⟨0, by omega⟩ →
      0 < (conePolarSectorMap N hN p₀ v).1 := fun v hv =>
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hv 2) (sq_nonneg _))
  have hper : ∀ z : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2)),
      Φ (z.1, toIcoMod hθ 0 z.2.1, z.2.2) = Φ z := by
    rintro ⟨ρ, a, y⟩
    have hP : Function.Periodic (fun t => Φ (ρ, t, y)) θ := fun t => hΦper (ρ, t, y)
    change Φ (ρ, toIcoMod hθ 0 a, y) = Φ (ρ, a, y)
    rw [← self_sub_toIcoDiv_zsmul hθ 0 a, zsmul_eq_mul]
    exact hP.sub_int_mul_eq _
  refine ⟨Φ ∘ conePolarSectorMap N hN p₀, ⟨0, by omega⟩, ⟨1, by omega⟩,
    by simp [Fin.ext_iff], ?_, ?_⟩
  · unfold LimitChartFlatSliceOn
    refine ⟨?_, ?_, ?_⟩
    · exact hΦsm.comp ((hsm N hN p₀).mono fun v hv => (hS v hv).1).contMDiffOn
        fun v hv => hpos v (hS v hv).1
    · intro v hv w hw hvw
      obtain ⟨hv0, hva⟩ := hS v hv
      obtain ⟨hw0, hwa⟩ := hS w hw
      refine hinj N hN p₀ hv0 hw0 ?_
      have hmem : ∀ z : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2)), 0 < z.1 →
          (z.1, toIcoMod hθ 0 z.2.1, z.2.2) ∈
            {p : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2)) | 0 < p.1 ∧ p.2.1 ∈ Ico 0 θ} :=
        fun z hz => ⟨hz, toIcoMod_mem_Ico' hθ z.2.1⟩
      have key := hΦinj (hmem _ (hpos v hv0)) (hmem _ (hpos w hw0))
        (by rw [hper, hper]; exact hvw)
      simp only [Prod.mk.injEq] at key
      obtain ⟨h1, h2, h3⟩ := key
      obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hθ).1 h2
      have hdiff : (conePolarSectorMap N hN p₀ w).2.1 - (conePolarSectorMap N hN p₀ v).2.1 =
          Real.arctan (w ⟨1, by omega⟩ * (p₀.1 + w ⟨0, by omega⟩)⁻¹) -
            Real.arctan (v ⟨1, by omega⟩ * (p₀.1 + v ⟨0, by omega⟩)⁻¹) := by
        simp only [conePolarSectorMap]
        ring
      have hnθ : (n : ℝ) * θ = Real.arctan (w ⟨1, by omega⟩ * (p₀.1 + w ⟨0, by omega⟩)⁻¹) -
          Real.arctan (v ⟨1, by omega⟩ * (p₀.1 + v ⟨0, by omega⟩)⁻¹) := by
        rw [← hdiff, hn, zsmul_eq_mul]
      have hva' := abs_lt.1 hva
      have hwa' := abs_lt.1 hwa
      have hlt1 : (n : ℝ) * θ < 1 * θ := by rw [hnθ]; linarith
      have hlt2 : (-1 : ℝ) * θ < n * θ := by rw [hnθ]; linarith
      have hn1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 hθ.le
      have hn2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right hlt2 hθ.le
      have hn0 : n = 0 := by
        have e1 : n < 1 := by exact_mod_cast hn1
        have e2 : -1 < n := by exact_mod_cast hn2
        omega
      rw [hn0, zero_smul, sub_eq_zero] at hn
      exact Prod.ext h1 (Prod.ext hn.symm h3)
    · intro v hv u
      obtain ⟨P', hP', hPiso⟩ := hiso N hN p₀ v (hS v hv).1
      have hx := hpos v (hS v hv).1
      have hΦd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2))) (𝓡 c.dim) Φ
          (conePolarSectorMap N hN p₀ v) :=
        (hΦsm.contMDiffAt (x := conePolarSectorMap N hN p₀ v)
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hx)).mdifferentiableAt (by simp)
      rw [(hΦd.hasMFDerivAt.comp v hP'.hasMFDerivAt).mfderiv]
      exact (hΦmet _ hx (P' u)).trans (hPiso u)
  · change Φ (conePolarSectorMap N hN p₀ 0) = Φ p₀
    rw [conePolarSectorMap_zero hN p₀ hr₀]

/-! ## The children, proved -/

/-- `Σ_{k < N} f k = f 0 + f 1 + Σ_{m < N - 2} f (m + 2)`. -/
theorem conePolar_sum_split {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) :
    ∑ k, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      ∑ m : Fin (N - 2), f ⟨m.1 + 2, by have := m.isLt; omega⟩ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have e0 : (⟨0, by omega⟩ : Fin (M + 2)) = 0 := Fin.ext (by simp)
  have e1 : (⟨1, by omega⟩ : Fin (M + 2)) = Fin.succ 0 := Fin.ext (by simp)
  have h2 : ∑ m : Fin (M + 2 - 2), f ⟨m.1 + 2, by have := m.isLt; omega⟩ =
      ∑ i : Fin M, f i.succ.succ :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun m => by congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1, h2]
  ring

/-- `‖u‖² = u₀² + u₁² + ‖(u₂, …, u_{N-1})‖²`. -/
theorem conePolar_norm_sq_split {N : ℕ} (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin N)) :
    ‖u‖ ^ 2 = u ⟨0, by omega⟩ ^ 2 + u ⟨1, by omega⟩ ^ 2 + ‖conePolarTailCLM N u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact conePolar_sum_split hN fun k => u k ^ 2

/-- The planar polar identity `(⟨x, u⟩/ρ)² + ρ² ((x₁u₂ - x₂u₁)/ρ²)² = |u|²`, `ρ = |x|`. -/
theorem conePolar_polar_identity {a b u₀ u₁ : ℝ} (ha : 0 < a) :
    (a / √(a ^ 2 + b ^ 2) * u₀ + b / √(a ^ 2 + b ^ 2) * u₁) ^ 2 +
      √(a ^ 2 + b ^ 2) ^ 2 * (-b / (a ^ 2 + b ^ 2) * u₀ + a / (a ^ 2 + b ^ 2) * u₁) ^ 2 =
      u₀ ^ 2 + u₁ ^ 2 := by
  have hq : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg b)
  have hqne := hq.ne'
  have hR2 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hq.le
  rw [show a / √(a ^ 2 + b ^ 2) * u₀ + b / √(a ^ 2 + b ^ 2) * u₁ =
      (a * u₀ + b * u₁) / √(a ^ 2 + b ^ 2) by ring, div_pow, hR2]
  field_simp
  ring

/-- **(S-c2) PROVED.** -/
theorem conePolarSectorMapSmooth : ConePolarSectorMapSmoothStatement := by
  intro N hN p₀ v hv
  have hx : 0 < p₀.1 + v ⟨0, by omega⟩ := hv
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin N) => p₀.1 + w ⟨0, by omega⟩ :=
    contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N)).contDiff
  have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin N) => w ⟨1, by omega⟩ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin N)).contDiff
  unfold conePolarSectorMap
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
  · exact ((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt
      (add_pos_of_pos_of_nonneg (pow_pos hx 2) (sq_nonneg _)).ne'
  · exact contDiffAt_const.add (h1.contDiffAt.mul (h0.contDiffAt.inv hx.ne')).arctan
  · exact (contDiff_const.add (conePolarTailCLM N).contDiff).contDiffAt

/-- **(S-c3) PROVED.** -/
theorem conePolarSectorMapInj : ConePolarSectorMapInjStatement := by
  intro N hN p₀ v hv w hw hvw
  have ha : 0 < p₀.1 + v ⟨0, by omega⟩ := hv
  have ha' : 0 < p₀.1 + w ⟨0, by omega⟩ := hw
  simp only [conePolarSectorMap, Prod.mk.injEq, add_right_inj] at hvw
  obtain ⟨hρ, hφ, hy⟩ := hvw
  have ht := Real.arctan_injective hφ
  have hq := (Real.sqrt_inj (by positivity) (by positivity)).1 hρ
  have hba : v ⟨1, by omega⟩ * (p₀.1 + w ⟨0, by omega⟩) =
      w ⟨1, by omega⟩ * (p₀.1 + v ⟨0, by omega⟩) := by
    field_simp at ht
    linarith
  have hsq : ((p₀.1 + v ⟨0, by omega⟩) ^ 2 - (p₀.1 + w ⟨0, by omega⟩) ^ 2) *
      ((p₀.1 + w ⟨0, by omega⟩) ^ 2 + w ⟨1, by omega⟩ ^ 2) = 0 := by
    have hm : v ⟨1, by omega⟩ ^ 2 * (p₀.1 + w ⟨0, by omega⟩) ^ 2 =
        w ⟨1, by omega⟩ ^ 2 * (p₀.1 + v ⟨0, by omega⟩) ^ 2 := by
      rw [← mul_pow, ← mul_pow, hba]
    linear_combination (p₀.1 + w ⟨0, by omega⟩) ^ 2 * hq - hm
  have hpos : 0 < (p₀.1 + w ⟨0, by omega⟩) ^ 2 + w ⟨1, by omega⟩ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  have ha2 : (p₀.1 + v ⟨0, by omega⟩) ^ 2 = (p₀.1 + w ⟨0, by omega⟩) ^ 2 := by
    rcases mul_eq_zero.1 hsq with h | h
    · linarith
    · linarith
  have hae : p₀.1 + v ⟨0, by omega⟩ = p₀.1 + w ⟨0, by omega⟩ :=
    (pow_left_inj₀ ha.le ha'.le two_ne_zero).1 ha2
  have hbe : v ⟨1, by omega⟩ = w ⟨1, by omega⟩ := by
    rw [hae] at hba
    exact mul_right_cancel₀ ha'.ne' hba
  ext k
  obtain ⟨k, hk⟩ := k
  rcases k with _ | _ | k
  · linarith
  · exact hbe
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin (N - 2)) => z ⟨k, by omega⟩) hy
    simp only [conePolarTailCLM_apply] at this
    exact this

/-- **(S-c1) PROVED.** -/
theorem conePolarSectorMapIsometric : ConePolarSectorMapIsometricStatement := by
  intro N hN p₀ v hx
  have hX : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) => p₀.1 + w ⟨0, by omega⟩)
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N)).hasFDerivAt.const_add _
  have hY : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) => w ⟨1, by omega⟩)
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin N)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin N)).hasFDerivAt
  have hxne := hx.ne'
  have hq : 0 < (p₀.1 + v ⟨0, by omega⟩) ^ 2 + v ⟨1, by omega⟩ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hx 2) (sq_nonneg _)
  have hqne := hq.ne'
  have hRne : √((p₀.1 + v ⟨0, by omega⟩) ^ 2 + v ⟨1, by omega⟩ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 hq).ne'
  have hR := (((hX.pow 2).fun_add (hY.pow 2)).sqrt hqne).congr_fderiv
    (g' := ((p₀.1 + v ⟨0, by omega⟩) / √((p₀.1 + v ⟨0, by omega⟩) ^ 2 + v ⟨1, by omega⟩ ^ 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N) +
      (v ⟨1, by omega⟩ / √((p₀.1 + v ⟨0, by omega⟩) ^ 2 + v ⟨1, by omega⟩ ^ 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin N))
    (ContinuousLinearMap.ext fun u => by
      simp only [smul_apply, add_apply, smul_eq_mul,
        nsmul_eq_mul, PiLp.proj_apply]
      field_simp
      ring)
  have hA := (((hY.fun_mul ((hasDerivAt_inv hxne).comp_hasFDerivAt v hX)).arctan).const_add
    p₀.2.1).congr_fderiv
    (g' := (-v ⟨1, by omega⟩ / ((p₀.1 + v ⟨0, by omega⟩) ^ 2 + v ⟨1, by omega⟩ ^ 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N) +
      ((p₀.1 + v ⟨0, by omega⟩) / ((p₀.1 + v ⟨0, by omega⟩) ^ 2 + v ⟨1, by omega⟩ ^ 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin N))
    (ContinuousLinearMap.ext fun u => by
      simp only [smul_apply, add_apply, smul_eq_mul,
        PiLp.proj_apply, Function.comp_apply]
      field_simp)
  have hT := (conePolarTailCLM N).hasFDerivAt.const_add p₀.2.2 (x := v)
  refine ⟨_, hR.prodMk (hA.prodMk hT), fun u => ?_⟩
  rw [conePolar_norm_sq_split hN u]
  have key := conePolar_polar_identity (b := v ⟨1, by omega⟩) (u₀ := u ⟨0, by omega⟩)
    (u₁ := u ⟨1, by omega⟩) hx
  simp only [conePolarSectorMap, ContinuousLinearMap.prod_apply, smul_apply,
    add_apply, smul_eq_mul, PiLp.proj_apply]
  linarith

/-- **(S-c) PROVED: a flat cone polar chart develops a shifted sector product.** -/
theorem conePolarSectorDevelopment : ConePolarSectorDevelopmentStatement.{u} :=
  conePolarSectorDevelopment_of_children conePolarSectorMapIsometric conePolarSectorMapSmooth
    conePolarSectorMapInj

end RicciFlow.Bamler.Structure
