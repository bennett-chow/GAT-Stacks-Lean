/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamConvLocal
import RicciFlow.Analysis.Manifold.CoordGeodesicMin
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # The far energy bound of local G2 (child B)

`g2FarEnergy` proves `G2FarEnergyStatement`.

* `exists_uniform_lower_of_pos`, `eventually_coercive_of_conv`: on a compact `M ⊆ Ω`, for large
  `k`, `c ‖v‖² ≤ G k q v v ≤ C ‖v‖²` (`C⁰` convergence to the positive `Ginf`).
* `coordEDist_le_of_segment`: the distance is at most the length of a segment in `U`.
* `exists_le_coordEDist_of_coercive`: if `g ≥ c ‖v‖²` on `B(p, 2ρ)` and `ρ ≤ ‖y - p‖`, every
  path from `y` to `p` has length `≥ L₀ (c, ρ) > 0` (calibration by `κ ‖e (x - p)‖²` for a
  Euclidean structure `e`, `le_coordEDist_of_calibration`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
  DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

section Coercive

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ X] in
/-- A continuous positive family of bilinear forms is uniformly coercive on a compact set. -/
theorem exists_uniform_lower_of_pos {Ginf : X → E →L[ℝ] E →L[ℝ] ℝ} {M : Set X}
    (hM : IsCompact M) (hcont : ContinuousOn Ginf M)
    (hpos : ∀ q ∈ M, ∀ v : E, v ≠ 0 → 0 < Ginf q v v) :
    ∃ c > (0 : ℝ), ∀ q ∈ M, ∀ v : E, c * ‖v‖ ^ 2 ≤ Ginf q v v := by
  have hsc : ∀ v : E, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := fun v hv => by
    simp [norm_smul, norm_ne_zero_iff.2 hv]
  by_cases hne : (M ×ˢ Metric.sphere (0 : E) 1).Nonempty
  · have hcK : IsCompact (M ×ˢ Metric.sphere (0 : E) 1) := hM.prod (isCompact_sphere 0 1)
    have hcont' : ContinuousOn (fun u : X × E => Ginf u.1 u.2 u.2)
        (M ×ˢ Metric.sphere (0 : E) 1) := by
      have h1 : ContinuousOn (fun u : X × E => Ginf u.1) (M ×ˢ Metric.sphere (0 : E) 1) :=
        hcont.comp continuousOn_fst (fun u hu => hu.1)
      exact ((isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (h1.prodMk continuousOn_snd)).clm_apply continuousOn_snd)
    obtain ⟨⟨q₁, v₁⟩, ⟨hq₁, hv₁⟩, hmin⟩ := hcK.exists_isMinOn hne hcont'
    have hv₁0 : v₁ ≠ 0 := by
      rintro rfl; simp at hv₁
    refine ⟨Ginf q₁ v₁ v₁, hpos q₁ hq₁ v₁ hv₁0, fun q hq v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h := isMinOn_iff.1 hmin (q, ‖v‖⁻¹ • v) ⟨hq, hsc v hv⟩
      simp only [map_smul, smul_apply, smul_eq_mul] at h
      have e : Ginf q v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * Ginf q v v)) := by
        field_simp
      rw [e, mul_comm (Ginf q₁ v₁ v₁)]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  · refine ⟨1, one_pos, fun q hq v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · exact absurd ⟨(q, ‖v‖⁻¹ • v), hq, hsc v hv⟩ hne

/-- **Uniform coercivity of the sequence.** If `G k → Ginf` in `C^∞` on compacta of `Ω`, with
`Ginf` continuous and positive on `Ω`, then on a compact `M ⊆ Ω`, for large `k`,
`c ‖v‖² ≤ G k q v v ≤ C ‖v‖²`. -/
theorem eventually_coercive_of_conv {Ω : Set X} {G : ℕ → X → E →L[ℝ] E →L[ℝ] ℝ}
    {Ginf : X → E →L[ℝ] E →L[ℝ] ℝ} (hcont : ContinuousOn Ginf Ω)
    (hpos : ∀ q ∈ Ω, ∀ v : E, v ≠ 0 → 0 < Ginf q v v)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf) {M : Set X} (hM : IsCompact M)
    (hMΩ : M ⊆ Ω) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ k in atTop, ∀ q ∈ M, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ G k q v v ∧ G k q v v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_uniform_lower_of_pos hM (hcont.mono hMΩ)
    (fun q hq => hpos q (hMΩ hq))
  obtain ⟨B, hB⟩ := hM.exists_bound_of_continuousOn (hcont.mono hMΩ)
  obtain ⟨k0, hk0⟩ := hconv M hM hMΩ 0 (c₀ / 2) (half_pos hc₀)
  refine ⟨c₀ / 2, half_pos hc₀, max B 0 + c₀ / 2, by positivity,
    eventually_atTop.2 ⟨k0, fun k hk q hq v => ?_⟩⟩
  have h0 := hk0 k hk 0 le_rfl q hq
  simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
  have h1 : |G k q v v - Ginf q v v| ≤ c₀ / 2 * ‖v‖ ^ 2 := by
    have := (G k q - Ginf q).le_opNorm₂ v v
    rw [← Real.norm_eq_abs]
    calc ‖G k q v v - Ginf q v v‖ = ‖(G k q - Ginf q) v v‖ := by simp
      _ ≤ ‖G k q - Ginf q‖ * ‖v‖ * ‖v‖ := this
      _ ≤ c₀ / 2 * ‖v‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
  have h2 : Ginf q v v ≤ max B 0 * ‖v‖ ^ 2 := by
    have := (Ginf q).le_opNorm₂ v v
    rw [mul_assoc, ← sq] at this
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (this.trans ?_))
    gcongr
    exact (hB q hq).trans (le_max_left _ _)
  have h3 := hlow q hq v
  constructor
  · nlinarith [abs_le.1 h1]
  · nlinarith [abs_le.1 h1]

end Coercive

section Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Upper bound along a segment.** If the segment from `x` to `z` lies in `U` and
`g (v, v) ≤ C ‖v‖²` along it for `v = z - x`, then `d(x, z) ≤ √C ‖z - x‖`. -/
theorem coordEDist_le_of_segment {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x z : E} {C : ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (z - x) ∈ U)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g (x + t • (z - x)) (z - x) (z - x) ≤ C * ‖z - x‖ ^ 2) :
    coordEDist U g x z ≤ ENNReal.ofReal (Real.sqrt C * ‖z - x‖) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => x + t • (z - x)) (z - x) (Icc 0 1) t := fun t _ => by
    simpa using ((hasDerivAt_id t).smul_const (z - x)).const_add x |>.hasDerivWithinAt
  have h := coordEDist_le_lintegral (U := U) (g := g) hd continuousOn_const hseg
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h
  refine h.trans ?_
  calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (g (x + t • (z - x)) (z - x) (z - x)))
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt C * ‖z - x‖) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
        calc Real.sqrt (g (x + t • (z - x)) (z - x) (z - x))
            ≤ Real.sqrt (C * ‖z - x‖ ^ 2) := Real.sqrt_le_sqrt (hg t ht)
          _ = Real.sqrt C * ‖z - x‖ := by
            rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (norm_nonneg _)]
    _ = ENNReal.ofReal (Real.sqrt C * ‖z - x‖) := by
        rw [setLIntegral_const, Real.volume_Icc]; simp

variable [FiniteDimensional ℝ E]

/-- **Lower bound from coercivity near `p`.** For `c, ρ > 0` there is `L₀ > 0` such that if
`g x v v ≥ c ‖v‖²` on `B(p, 2ρ)` and `ρ ≤ ‖y - p‖`, then `L₀ ≤ d(y, p)`. -/
theorem exists_le_coordEDist_of_coercive {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ L₀ > (0 : ℝ), ∀ (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (p y : E),
      (∀ x ∈ Metric.ball p (2 * ρ), ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v) → ρ ≤ ‖y - p‖ →
      ENNReal.ofReal L₀ ≤ coordEDist U g y p := by
  set e := toEuclidean (E := E)
  set A := ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖
  set B := ‖(e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  set κ := Real.sqrt c / (4 * (A ^ 2 + 1) * ρ)
  have hκ : 0 < κ := div_pos (Real.sqrt_pos.2 hc) (by positivity)
  refine ⟨κ * (ρ / (B + 1)) ^ 2, by positivity, fun U g p y hg hy => ?_⟩
  set f : E → ℝ := fun x => κ * ‖e (x - p)‖ ^ 2
  set eL : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := e.toContinuousLinearMap
    with heL
  have hfd : ∀ x, HasFDerivAt f (κ • (2 • (innerSL ℝ (e (x - p))).comp
      (eL.comp (ContinuousLinearMap.id ℝ E)))) x := by
    intro x
    have h1 : HasFDerivAt (fun x => e (x - p)) (eL.comp (ContinuousLinearMap.id ℝ E)) x :=
      e.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    exact h1.norm_sq.const_smul κ
  have hfC : ContDiffOn ℝ 1 f (Metric.ball p (2 * ρ)) := by
    refine ContDiff.contDiffOn ?_
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      (e.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hlow : ∀ x, ρ ≤ ‖x - p‖ → κ * (ρ / (B + 1)) ^ 2 ≤ f x := by
    intro x hx
    have h1 : ‖x - p‖ ≤ B * ‖e (x - p)‖ := by
      have := (e.symm : _ →L[ℝ] E).le_opNorm (e (x - p))
      simpa using this
    have h2 : ρ / (B + 1) ≤ ‖e (x - p)‖ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (e (x - p))]
    have h3 : 0 ≤ ρ / (B + 1) := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) hκ.le
  have hfp : f p = 0 := by simp [f]
  refine le_coordEDist_of_calibration (U := U) (g := g) Metric.isOpen_ball hfC
    (fun x hx v => ?_) hρ (Metric.closedBall_subset_ball (by linarith))
    (by rw [hfp, zero_add]; exact hlow y hy)
    (fun z hz => by
      rw [hfp, zero_add]
      exact hlow z (by rw [← dist_eq_norm, Metric.mem_sphere.1 hz]))
  have hxp : ‖x - p‖ < 2 * ρ := by rw [← dist_eq_norm]; exact hx
  have hu : ‖e (x - p)‖ ≤ A * (2 * ρ) :=
    ((e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hxp.le hA)
  have hw : ‖e v‖ ≤ A * ‖v‖ :=
    (e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).le_opNorm _
  have hin : |inner ℝ (e (x - p)) (e v)| ≤ A * (2 * ρ) * (A * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hu hw (norm_nonneg _) (by positivity))
  have hkey : κ * (4 * (A ^ 2 + 1) * ρ) = Real.sqrt c := by
    simp only [κ]; field_simp
  have hsq : Real.sqrt c * ‖v‖ ≤ Real.sqrt (g x v v) := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (hg x hx v)
  have hxv : |κ * (2 * inner ℝ (e (x - p)) (e v))| ≤ Real.sqrt (g x v v) := by
    rw [abs_mul, abs_mul, abs_of_pos hκ, abs_two]
    refine le_trans ?_ hsq
    rw [← hkey]
    have hv := norm_nonneg v
    nlinarith [mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ κ * 2),
      mul_nonneg (mul_nonneg hκ.le hρ.le) hv]
  rw [(hfd x).fderiv]
  simpa [inner_sub_left, heL] using hxv

end Distance

/-- **Child B of local G2, proved.** -/
theorem g2FarEnergy : G2FarEnergyStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv ι _ V τ lam hV hVΩ hτs hτc hlam hlam0 hsum
    K hKV hK L hLΩ hL a η ha hη
  have hKΩ : K ⊆ Ω := hKV.trans hVΩ
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set M := Metric.cthickening δ K ∪ L with hMdef
  have hM : IsCompact M := hK.cthickening.union hL
  have hMΩ : M ⊆ Ω := union_subset hδΩ hLΩ
  obtain ⟨c, hc, C, hC, hcoer⟩ := eventually_coercive_of_conv hGinf.1.continuousOn
    (fun q hq v hv => hGinf.2.2 q hq v hv) hconv hM hMΩ
  set ρ := min (η / 4) (δ / 4) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨L₀, hL₀, hlow⟩ := exists_le_coordEDist_of_coercive (E := E) hc hρ
  set ε := min (min a (η / 2)) (min (δ / 4) (L₀ / (Real.sqrt C + 1))) with hεdef
  have hε : 0 < ε := lt_min (lt_min ha (by positivity)) (lt_min (by positivity) (by positivity))
  have hτε : ∀ᶠ k in atTop, ∀ i, ∀ q ∈ K, dist (τ i k q) q.2 < ε :=
    eventually_all.2 fun i => eventually_dist_lt_of_mapCInf (hτc i) hK hKV hε
  filter_upwards [hcoer, hτε] with k hkc hkτ q hq r har hrL y hy hηy
  set S : Set E := {x | (q.1, x) ∈ Ω} with hS
  set g : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => G k (q.1, x) with hg
  have hball : ∀ x ∈ Metric.closedBall q.2 r, (q.1, x) ∈ L := fun x hx =>
    hrL ⟨mem_singleton _, hx⟩
  have hεa : ε ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hτr : ∀ i, τ i k q ∈ Metric.closedBall q.2 r := fun i =>
    Metric.mem_closedBall.2 ((hkτ i q hq).le.trans (hεa.trans har))
  have hyr : y ∈ Metric.closedBall q.2 r := Metric.ball_subset_closedBall hy
  have hq2r : q.2 ∈ Metric.closedBall q.2 r := Metric.mem_closedBall_self (ha.le.trans har)
  have hup : ∀ x ∈ Metric.closedBall q.2 r, ∀ i,
      coordEDist S g x (τ i k q) ≤ ENNReal.ofReal (Real.sqrt C * ‖τ i k q - x‖) := by
    intro x hx i
    refine coordEDist_le_of_segment (fun t ht => ?_) (fun t ht => ?_)
    · exact hLΩ (hball _ ((convex_closedBall q.2 r).add_smul_sub_mem hx (hτr i) ht))
    · exact (hkc _ (Or.inr (hball _
        ((convex_closedBall q.2 r).add_smul_sub_mem hx (hτr i) ht))) _).2
  have hd0 : ∀ i, (coordEDist S g q.2 (τ i k q)).toReal ^ 2 ≤ (Real.sqrt C * ε) ^ 2 := by
    intro i
    have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hup q.2 hq2r i)
    have h2 : Real.sqrt C * ‖τ i k q - q.2‖ ≤ Real.sqrt C * ε :=
      mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hkτ i q hq).le)
        (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (h1.trans h2) 2
  have hdy : ∀ i, L₀ ^ 2 ≤ (coordEDist S g y (τ i k q)).toReal ^ 2 := by
    intro i
    have hfin : coordEDist S g y (τ i k q) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup y hyr i)
    have hcoer' : ∀ x ∈ Metric.ball (τ i k q) (2 * ρ), ∀ v : E,
        c * ‖v‖ ^ 2 ≤ g x v v := by
      intro x hx v
      refine (hkc (q.1, x) (Or.inl ?_) v).1
      refine Metric.mem_cthickening_of_dist_le (q.1, x) q δ K hq ?_
      rw [Prod.dist_eq, dist_self]
      refine max_le hδ.le ?_
      have h1 := dist_triangle x (τ i k q) q.2
      have h2 : dist x (τ i k q) < 2 * ρ := hx
      have h3 := hkτ i q hq
      have h4 : ρ ≤ δ / 4 := min_le_right _ _
      have h5 : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hyρ : ρ ≤ ‖y - τ i k q‖ := by
      rw [← dist_eq_norm]
      have h1 := dist_triangle y (τ i k q) q.2
      have h3 := hkτ i q hq
      have h4 : ρ ≤ η / 4 := min_le_left _ _
      have h5 : ε ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have h := hlow S g (τ i k q) y hcoer' hyρ
    have h2 : L₀ ≤ (coordEDist S g y (τ i k q)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).1 h
    exact pow_le_pow_left₀ hL₀.le h2 2
  have hCε : (Real.sqrt C * ε) ^ 2 < L₀ ^ 2 := by
    have h1 : ε ≤ L₀ / (Real.sqrt C + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hs := Real.sqrt_nonneg C
    have h2 : Real.sqrt C * ε < L₀ := by
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    exact pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
  have hqV := hKV hq
  change (1 / 2 : ℝ) * ∑ᶠ i, lam i q * (coordEDist S g q.2 (τ i k q)).toReal ^ 2 <
    (1 / 2 : ℝ) * ∑ᶠ i, lam i q * (coordEDist S g y (τ i k q)).toReal ^ 2
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hs1 : ∑ i, lam i q * (coordEDist S g q.2 (τ i k q)).toReal ^ 2 ≤
      (Real.sqrt C * ε) ^ 2 := by
    calc _ ≤ ∑ i, lam i q * (Real.sqrt C * ε) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd0 i) (hlam0 i q hqV)
      _ = (Real.sqrt C * ε) ^ 2 := by rw [← Finset.sum_mul, hsum q hqV, one_mul]
  have hs2 : L₀ ^ 2 ≤ ∑ i, lam i q * (coordEDist S g y (τ i k q)).toReal ^ 2 := by
    calc L₀ ^ 2 = ∑ i, lam i q * L₀ ^ 2 := by rw [← Finset.sum_mul, hsum q hqV, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdy i) (hlam0 i q hqV)
  linarith

end RicciFlow.Analysis.Manifold
