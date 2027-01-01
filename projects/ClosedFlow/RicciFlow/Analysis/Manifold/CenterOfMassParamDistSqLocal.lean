/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamFarEnergy

/-! # The length distance is local, with a radius depending only on the metric bounds

`coordEDistLocal` proves `CoordEDistLocalStatement`: if `c ‖v‖² ≤ g ≤ C ‖v‖²` on `B(x₀, R)`,
then between points of `B(x₀, ρ (c, C, R))` the length distance on any `U ⊇ B(x₀, R)` is the
length distance on `B(x₀, R)`. The radius does not depend on `g`, so it is uniform along a
sequence of metrics with uniform bounds (the localization step of A1, `CenterOfMassParamBranch`).
* `le_length_of_exit`: the path form of `le_coordEDist_of_calibration`; a `C¹` path from `y` to
  `p` that leaves `B̄(p, δ)` has length at least `L` (its part after the last time on the sphere).
* `exists_le_length_of_coercive`: the path form of `exists_le_coordEDist_of_coercive`.
* A path staying in `B(x₀, R)` counts for the distance on the ball; a path leaving it is longer
  than the segment from `y` to `p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open scoped ContDiff Topology ENNReal Manifold

namespace RicciFlow.Analysis.Manifold

/-- **The length distance is local.** For `R, c > 0` and `C` there is `ρ > 0` such
that, whenever `B(x₀, R) ⊆ U` and `c ‖v‖² ≤ g x v v ≤ C ‖v‖²` on `B(x₀, R)`, the length distance
of `g` on `U` between points of `B(x₀, ρ)` equals that on `B(x₀, R)`.

Proof (`coordEDistLocal`): `coordEDist U ≤ coordEDist B(x₀, R)` (more paths); conversely a path
staying in the ball counts for `B(x₀, R)`, and a path leaving it has length at least
`L₀ (c, R / 4)` (calibration), while `coordEDist B(x₀, R) ≤ √C ‖y - p‖ < 2 √C ρ ≤ L₀` along the
segment. -/
def CoordEDistLocalStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E)
    (R c C : ℝ), 0 < R → 0 < c → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ),
      Metric.ball x₀ R ⊆ U →
      (∀ x ∈ Metric.ball x₀ R, ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v ∧ g x v v ≤ C * ‖v‖ ^ 2) →
      ∀ y ∈ Metric.ball x₀ ρ, ∀ p ∈ Metric.ball x₀ ρ,
        coordEDist U g y p = coordEDist (Metric.ball x₀ R) g y p

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The length distance only sees the quadratic form of `g` on `U`. -/
theorem coordEDist_congr_quad {U : Set E} {g g' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ∀ x ∈ U, ∀ v : E, g x v v = g' x v v) (y p : E) :
    coordEDist U g y p = coordEDist U g' y p := by
  unfold coordEDist
  refine iInf_congr fun γ => iInf_congr fun _ => iInf_congr fun hU => ?_
  refine MeasureTheory.lintegral_congr fun t => ?_
  congr 2
  exact hg _ (hU t) _

end Congr

section Exit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Calibration lower bound for a path leaving a ball.** Let `f` be `C¹` on an open
`O ⊇ B̄(p, δ)` with `|df_x v| ≤ |v|_{g x}` on `O` and `f ≥ f p + L` on the sphere `S(p, δ)`.
Then a `C¹` path from `y` to `p` that leaves `B̄(p, δ)` has `g`-length at least `L`. -/
theorem le_length_of_exit {g : E → E →L[ℝ] E →L[ℝ] ℝ} {O : Set E} (hO : IsOpen O) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f O)
    (hcal : ∀ x ∈ O, ∀ v : E, |fderiv ℝ f x v| ≤ Real.sqrt (g x v v)) {p y : E} {δ L : ℝ}
    (hδ : 0 < δ) (hK : Metric.closedBall p δ ⊆ O) (hfs : ∀ z ∈ Metric.sphere p δ, f p + L ≤ f z)
    (η : Path y p) (hη : CMDiff 1 η) (hexit : ∃ t, δ ≤ dist (η t) p) :
    ENNReal.ofReal L ≤
      ∫⁻ t, ENNReal.ofReal (Real.sqrt (g (η t) (mfderiv% η t 1) (mfderiv% η t 1))) := by
  set σ : ℝ → E := fun t => η (projIcc 0 1 zero_le_one t) with hσdef
  have hσ : ContDiffOn ℝ 1 σ (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_comp_projIcc_iff.2 hη)
  have hσd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt σ (derivWithin σ (Icc 0 1) t) (Icc 0 1) t :=
    fun t ht => (hσ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  rw [lintegral_path_speed g η _ hσd]
  have hσ1 : σ 1 = p := by simp [hσdef]
  have hlow : ∀ z, f p + L ≤ f z → ENNReal.ofReal L ≤ ‖f p - f z‖ₑ := fun z hz => by
    rw [Real.enorm_eq_ofReal_abs, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal ((by linarith : L ≤ f z - f p).trans (le_abs_self _))
  set T : Set ℝ := Icc 0 1 ∩ σ ⁻¹' {z | δ ≤ dist z p} with hT
  have hTn : T.Nonempty := by
    obtain ⟨t, ht⟩ := hexit
    refine ⟨t, t.2, ?_⟩
    change δ ≤ dist (η (projIcc 0 1 zero_le_one (t : ℝ))) p
    rw [projIcc_val]
    exact ht
  have hTc : IsClosed T := hσ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hTb : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set τ := sSup T with hτ
  have hτT : τ ∈ T := hTc.csSup_mem hTn hTb
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτT.1.2 fun h => ?_
    have := hτT.2
    simp only [mem_preimage, mem_ofPred_eq, h, hσ1, dist_self] at this
    linarith
  have hafter : ∀ t ∈ Ioc τ 1, dist (σ t) p < δ := by
    intro t ht
    by_contra hc
    have : t ∈ T := ⟨⟨hτT.1.1.trans ht.1.le, ht.2⟩, not_lt.1 hc⟩
    exact absurd (le_csSup hTb this) (not_le.2 ht.1)
  have hS : IsClosed (Icc τ 1 ∩ σ ⁻¹' Metric.closedBall p δ) :=
    (hσ.mono (Icc_subset_Icc hτT.1.1 le_rfl)).continuousOn.preimage_isClosed_of_isClosed
      isClosed_Icc Metric.isClosed_closedBall
  have hsub : Icc τ 1 ⊆ Icc τ 1 ∩ σ ⁻¹' Metric.closedBall p δ := by
    intro t ht
    rw [← closure_Ioc hτ1.ne] at ht
    refine hS.closure_subset_iff.2 (fun t ht => ?_) ht
    exact ⟨Ioc_subset_Icc_self ht, Metric.mem_closedBall.2 (hafter t ht).le⟩
  have hmaps : MapsTo σ (Icc τ 1) O := fun t ht => hK (hsub ht).2
  have hsph : σ τ ∈ Metric.sphere p δ := Metric.mem_sphere.2 (le_antisymm
    (Metric.mem_closedBall.1 (hsub ⟨le_rfl, hτ1.le⟩).2) hτT.2)
  have h := enorm_sub_le_of_calibration (g := g) hO hf hcal hσ hτT.1.1 hτ1 le_rfl hmaps
  rw [hσ1] at h
  exact (hlow _ (hfs _ hsph)).trans h

end Exit

section Coercive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Path form of `exists_le_coordEDist_of_coercive`.** For `c, ρ > 0` there is `L₀ > 0` such
that if `g x v v ≥ c ‖v‖²` on `B(p, 2ρ)`, every `C¹` path from `y` to `p` reaching distance
`ρ` from `p` has `g`-length at least `L₀`. -/
theorem exists_le_length_of_coercive {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ L₀ > (0 : ℝ), ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (p y : E) (η : Path y p), CMDiff 1 η →
      (∀ x ∈ Metric.ball p (2 * ρ), ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v) →
      (∃ t, ρ ≤ dist (η t) p) →
      ENNReal.ofReal L₀ ≤
        ∫⁻ t, ENNReal.ofReal (Real.sqrt (g (η t) (mfderiv% η t 1) (mfderiv% η t 1))) := by
  set e := toEuclidean (E := E)
  set A := ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖
  set B := ‖(e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  set κ := Real.sqrt c / (4 * (A ^ 2 + 1) * ρ)
  have hκ : 0 < κ := div_pos (Real.sqrt_pos.2 hc) (by positivity)
  refine ⟨κ * (ρ / (B + 1)) ^ 2, by positivity, fun g p y η hη hg hexit => ?_⟩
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
  refine le_length_of_exit (g := g) Metric.isOpen_ball hfC
    (fun x hx v => ?_) hρ (Metric.closedBall_subset_ball (by linarith))
    (fun z hz => by
      rw [hfp, zero_add]
      exact hlow z (by rw [← dist_eq_norm, Metric.mem_sphere.1 hz])) η hη hexit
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

end Coercive

/-- **`CoordEDistLocalStatement` holds.** -/
theorem coordEDistLocal : CoordEDistLocalStatement := by
  intro E _ _ _ x₀ R c C hR hc
  obtain ⟨L₀, hL₀, hexit⟩ := exists_le_length_of_coercive (E := E) hc (by positivity : 0 < R / 4)
  set ρ := min (R / 4) (L₀ / (2 * (Real.sqrt C + 1))) with hρdef
  have hsC : 0 < Real.sqrt C + 1 := by positivity
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ ≤ R / 4 := min_le_left _ _
  have hρL : ρ ≤ L₀ / (2 * (Real.sqrt C + 1)) := min_le_right _ _
  refine ⟨ρ, hρ, fun U g hBU hg y hy p hp => le_antisymm ?_ ?_⟩
  · unfold coordEDist
    exact iInf_mono fun γ => iInf_mono fun _ => iInf_mono' fun hB =>
      ⟨fun t => hBU (hB t), le_rfl⟩
  · have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
    have hpR : p ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hp
    have hseg : coordEDist (Metric.ball x₀ R) g y p ≤ ENNReal.ofReal L₀ := by
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (p - y) ∈ Metric.ball x₀ R :=
        fun t ht => (convex_ball x₀ R).add_smul_sub_mem hyR hpR ht
      refine (coordEDist_le_of_segment (C := C) hmem
        (fun t ht => (hg _ (hmem t ht) (p - y)).2)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : ‖p - y‖ < 2 * ρ := by
        rw [← dist_eq_norm]
        have := dist_triangle p x₀ y
        rw [Metric.mem_ball] at hy hp
        rw [dist_comm x₀ y] at this
        linarith
      have h2 : (Real.sqrt C + 1) * (2 * ρ) ≤ L₀ := by
        rw [le_div_iff₀ (by positivity)] at hρL
        linarith
      have h3 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
      nlinarith [norm_nonneg (p - y)]
    refine le_iInf fun η => le_iInf fun hη => le_iInf fun _ => ?_
    by_cases hin : ∀ t, η t ∈ Metric.ball x₀ R
    · exact iInf_le_of_le η (iInf_le_of_le hη (iInf_le _ hin))
    · push Not at hin
      obtain ⟨t, ht⟩ := hin
      have ht' : R ≤ dist (η t) x₀ := not_lt.1 ht
      have hd : R / 4 ≤ dist (η t) p := by
        have := dist_triangle (η t) p x₀
        rw [Metric.mem_ball] at hp
        linarith
      have hcoer : ∀ x ∈ Metric.ball p (2 * (R / 4)), ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v := by
        intro x hx v
        refine (hg x ?_ v).1
        rw [Metric.mem_ball] at hx hp ⊢
        have := dist_triangle x p x₀
        linarith
      exact hseg.trans (hexit g p y η hη hcoer ⟨t, hd⟩)

end RicciFlow.Analysis.Manifold
