/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordDistSqExpInv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! # Short coordinate geodesics minimise: the upper bound and the assembly

`CoordGeodesicMinimizingStatement` is split into two inequalities.
* The upper bound `coordEDist_geodesic_le` (proved here): the speed `g (γ) (γ', γ')` of a
  coordinate geodesic is constant (`IsCoordGeodesic.speed_eq`), so its reversal is a `C¹` path in
  the slice from `γ 1` to `γ 0` of length `√ (g (γ 0) (γ' 0) (γ' 0))`.
* The lower bound `CoordGeodesicLowerStatement` (the Gauss lemma, a child): for short
  geodesics, uniformly near `q₀`, no path in the slice is shorter.

`coordGeodesicMinimizing_of_lower` assembles the two.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff Topology ENNReal Manifold

namespace RicciFlow.Analysis.Manifold

section Upper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Speed conservation.** Along a coordinate geodesic of a symmetric metric `g`, differentiable
on `U`, the speed `g (γ t) (γ' t) (γ' t)` is constant on `[0, 1]`. -/
theorem IsCoordGeodesic.speed_eq {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {γ γ' : ℝ → E}
    (hγ : IsCoordGeodesic U g γ γ') (hg : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hsym : ∀ x ∈ U, ∀ v w : E, g x v w = g x w v) :
    ∀ t ∈ Icc (0 : ℝ) 1, g (γ t) (γ' t) (γ' t) = g (γ 0) (γ' 0) (γ' 0) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => g (γ t) (γ' t) (γ' t)) 0 (Icc 0 1) t := by
    intro t ht
    obtain ⟨hU, hγd, a, ha, hEL⟩ := hγ t ht
    have h1 : HasDerivWithinAt (fun t => g (γ t)) (fderiv ℝ g (γ t) (γ' t)) (Icc 0 1) t :=
      (hg _ hU).hasFDerivAt.comp_hasDerivWithinAt t hγd
    have h3 := (h1.clm_apply ha).clm_apply ha
    convert h3 using 1
    have e := hEL (γ' t)
    have s := hsym _ hU (γ' t) a
    simp only [add_apply]
    linarith
  have hc : ContinuousOn (fun t => g (γ t) (γ' t) (γ' t)) (Icc 0 1) :=
    fun t ht => (hd t ht).continuousWithinAt
  intro t ht
  refine constant_of_has_deriv_right_zero hc (fun x hx => ?_) t ht
  exact (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))

/-- A `C¹` curve `σ` on `[0, 1]` in `U` bounds `coordEDist U g (σ 0) (σ 1)` by its `g`-length. -/
theorem coordEDist_le_lintegral {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {σ σ' : ℝ → E}
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt σ (σ' t) (Icc 0 1) t)
    (hσ' : ContinuousOn σ' (Icc 0 1)) (hU : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U) :
    coordEDist U g (σ 0) (σ 1) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (g (σ t) (σ' t) (σ' t))) := by
  have hdiff : DifferentiableOn ℝ σ (Icc 0 1) := fun t ht => (hσ t ht).differentiableWithinAt
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin σ (Icc 0 1) t = σ' t := fun t ht =>
    (hσ t ht).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
  have hCD : ContDiffOn ℝ 1 σ (Icc 0 1) := by
    have h : ContDiffOn ℝ (0 + 1) σ (Icc 0 1) := by
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨hdiff, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hσ'.congr hderiv
    simpa using h
  let f : unitInterval → E := fun t => σ t
  have hfc : Continuous f :=
    hdiff.continuousOn.comp_continuous continuous_subtype_val (fun t => t.2)
  let η : Path (σ 0) (σ 1) := ⟨⟨f, hfc⟩, rfl, rfl⟩
  have hη : CMDiff 1 η := by
    rw [← contMDiffOn_comp_projIcc_iff]
    refine (contMDiffOn_iff_contDiffOn.2 hCD).congr (fun t ht => ?_)
    simp [η, f, projIcc_of_mem _ ht]
  have hηU : ∀ t, η t ∈ U := fun t => hU t t.2
  refine (iInf_le_of_le η (iInf_le_of_le hη (iInf_le _ hηU))).trans_eq ?_
  have hm : MeasurePreserving (Subtype.val : unitInterval → ℝ) volume
      (volume.restrict (Icc 0 1)) := measurePreserving_subtype_coe measurableSet_Icc
  rw [← hm.lintegral_comp_emb (MeasurableEmbedding.subtype_coe measurableSet_Icc)]
  refine lintegral_congr fun t => ?_
  have key : mfderiv% η t 1 = σ' t := by
    rw [← mfderivWithin_comp_projIcc_one]
    have h1 : HasFDerivWithinAt (η ∘ projIcc 0 1 zero_le_one)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (σ' t)) (Icc 0 1) t :=
      (hσ t t.2).hasFDerivWithinAt.congr (fun x hx => by simp [η, f, projIcc_of_mem _ hx])
        (by simp [η, f])
    have h2 := (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h1).mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t t.2)
    rw [h2]
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (σ' t)) (1 : ℝ) = σ' t
    simp
  rw [key]
  rfl

/-- **The upper bound.** A coordinate geodesic `γ` of a symmetric metric `g`, differentiable on
`U`, bounds the distance from `γ 1` to `γ 0` by its length `√ (g (γ 0) (γ' 0) (γ' 0))`. -/
theorem coordEDist_geodesic_le {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {γ γ' : ℝ → E}
    (hγ : IsCoordGeodesic U g γ γ') (hg : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hsym : ∀ x ∈ U, ∀ v w : E, g x v w = g x w v) :
    coordEDist U g (γ 1) (γ 0) ≤ ENNReal.ofReal (Real.sqrt (g (γ 0) (γ' 0) (γ' 0))) := by
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => γ (1 - t)) (-γ' (1 - t)) (Icc 0 1) t := by
    intro t ht
    have h := ((hγ (1 - t) (hmaps ht)).2.1).scomp t
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt hmaps
    simpa [Function.comp_def] using h
  have hγ'c : ContinuousOn γ' (Icc 0 1) := fun t ht => by
    obtain ⟨-, -, a, ha, -⟩ := hγ t ht
    exact ha.continuousWithinAt
  have hc : ContinuousOn (fun t => -γ' (1 - t)) (Icc 0 1) :=
    (hγ'c.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
  have h := coordEDist_le_lintegral (U := U) (g := g) hd hc (fun t ht => (hγ _ (hmaps ht)).1)
  simp only [sub_zero, sub_self] at h
  refine h.trans_eq ?_
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (g (γ (1 - t)) (-γ' (1 - t)) (-γ' (1 - t)))) =
        ENNReal.ofReal (Real.sqrt (g (γ 0) (γ' 0) (γ' 0))) := by
    intro t ht
    rw [map_neg, map_neg, neg_apply, neg_neg, hγ.speed_eq hg hsym _ (hmaps ht)]
  rw [setLIntegral_congr_fun measurableSet_Icc hconst, setLIntegral_const, Real.volume_Icc]
  simp

end Upper

section Calibration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `g`-length of a `C¹` path `η` on `[0, 1]`, written along its lift `η ∘ projIcc` to `ℝ`
with the derivative `σ'` within `[0, 1]`. -/
theorem lintegral_path_speed (g : E → E →L[ℝ] E →L[ℝ] ℝ) {x y : E} (η : Path x y)
    (σ' : ℝ → E) (hσ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => η (projIcc 0 1 zero_le_one t)) (σ' t) (Icc 0 1) t) :
    ∫⁻ t, ENNReal.ofReal (Real.sqrt (g (η t) (mfderiv% η t 1) (mfderiv% η t 1))) =
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g (η (projIcc 0 1 zero_le_one t)) (σ' t) (σ' t))) := by
  have hm : MeasurePreserving (Subtype.val : unitInterval → ℝ) volume
      (volume.restrict (Icc 0 1)) := measurePreserving_subtype_coe measurableSet_Icc
  rw [← hm.lintegral_comp_emb (MeasurableEmbedding.subtype_coe measurableSet_Icc)]
  refine lintegral_congr fun t => ?_
  have key : mfderiv% η t 1 = σ' t := by
    rw [← mfderivWithin_comp_projIcc_one]
    have h1 : HasFDerivWithinAt (η ∘ projIcc 0 1 zero_le_one)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (σ' t)) (Icc 0 1) t := (hσ t t.2).hasFDerivWithinAt
    have h2 := (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h1).mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t t.2)
    rw [h2]
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (σ' t)) (1 : ℝ) = σ' t
    simp
  rw [key, projIcc_val]

/-- The calibration inequality on a subinterval: if `f` is `C¹` on an open `O` with
`|df_x v| ≤ |v|_{g x}` on `O`, and `σ` maps `[a, b] ⊆ [0, 1]` into `O`, then the `g`-length of
`σ` on `[a, b]` bounds `|f (σ b) - f (σ a)|`. -/
theorem enorm_sub_le_of_calibration {g : E → E →L[ℝ] E →L[ℝ] ℝ} {O : Set E} (hO : IsOpen O)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f O)
    (hcal : ∀ x ∈ O, ∀ v : E, |fderiv ℝ f x v| ≤ Real.sqrt (g x v v)) {σ : ℝ → E}
    (hσ : ContDiffOn ℝ 1 σ (Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hmaps : MapsTo σ (Icc a b) O) :
    ‖f (σ b) - f (σ a)‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
      (g (σ t) (derivWithin σ (Icc 0 1) t) (derivWithin σ (Icc 0 1) t))) := by
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hφ : ContDiffOn ℝ 1 (f ∘ σ) (Icc a b) := hf.comp (hσ.mono hsub) hmaps
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hφ hab.le).trans ?_
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hσd : HasDerivWithinAt σ (derivWithin σ (Icc 0 1) t) (Icc a b) t :=
    ((hσ.differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt).mono hsub
  have hfd : DifferentiableAt ℝ f (σ t) :=
    (hf.differentiableOn one_ne_zero _ (hmaps ht)).differentiableAt (hO.mem_nhds (hmaps ht))
  have hc : HasDerivWithinAt (f ∘ σ) (fderiv ℝ f (σ t) (derivWithin σ (Icc 0 1) t))
      (Icc a b) t := hfd.hasFDerivAt.comp_hasDerivWithinAt t hσd
  rw [hc.derivWithin ((uniqueDiffOn_Icc hab) t ht), Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hcal _ (hmaps ht) _)

/-- **Calibration lower bound.** Let `f` be `C¹` on an open `O ⊇ B̄(p, δ)` with
`|df_x v| ≤ |v|_{g x}` on `O`, and `f ≥ f p + L` on the sphere `S(p, δ)` and at `y`.
Then every `C¹` path from `y` to `p` has `g`-length at least `L`: either it stays in `B̄(p, δ)`,
or its part after the last time on the sphere does. -/
theorem le_coordEDist_of_calibration {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {O : Set E}
    (hO : IsOpen O) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f O)
    (hcal : ∀ x ∈ O, ∀ v : E, |fderiv ℝ f x v| ≤ Real.sqrt (g x v v)) {p y : E} {δ L : ℝ}
    (hδ : 0 < δ) (hK : Metric.closedBall p δ ⊆ O) (hfy : f p + L ≤ f y)
    (hfs : ∀ z ∈ Metric.sphere p δ, f p + L ≤ f z) :
    ENNReal.ofReal L ≤ coordEDist U g y p := by
  refine le_iInf fun η => le_iInf fun hη => le_iInf fun _ => ?_
  set σ : ℝ → E := fun t => η (projIcc 0 1 zero_le_one t) with hσdef
  have hσ : ContDiffOn ℝ 1 σ (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_comp_projIcc_iff.2 hη)
  have hσd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt σ (derivWithin σ (Icc 0 1) t) (Icc 0 1) t :=
    fun t ht => (hσ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  rw [lintegral_path_speed g η _ hσd]
  have hσ0 : σ 0 = y := by simp [hσdef]
  have hσ1 : σ 1 = p := by simp [hσdef]
  have hlow : ∀ z, f p + L ≤ f z → ENNReal.ofReal L ≤ ‖f p - f z‖ₑ := fun z hz => by
    rw [Real.enorm_eq_ofReal_abs, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal ((by linarith : L ≤ f z - f p).trans (le_abs_self _))
  set T : Set ℝ := Icc 0 1 ∩ σ ⁻¹' {z | δ ≤ dist z p} with hT
  by_cases hTe : T = ∅
  · have hmaps : MapsTo σ (Icc 0 1) O := fun t ht => hK (by
      have : t ∉ T := by rw [hTe]; exact notMem_empty t
      simp only [hT, mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and, not_le] at this
      exact (this ht).le)
    have h := enorm_sub_le_of_calibration (g := g) hO hf hcal hσ le_rfl zero_lt_one le_rfl hmaps
    rw [hσ0, hσ1] at h
    exact (hlow y hfy).trans h
  · have hTn : T.Nonempty := nonempty_iff_ne_empty.2 hTe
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

end Calibration

/-- **Child (Gauss lemma): short geodesics are not beaten.** For a `C^∞` family `G` of
coordinate metrics on an open `Ω ⊆ P × E` and `q₀ ∈ Ω` there is `ρ > 0` such that for
`s ∈ B(s₀, ρ)`, `p ∈ B(x₀, ρ)` and `‖w‖ < ρ`, every `G (s, ·)`-geodesic `γ` on `[0, 1]` in the
slice with `γ 0 = p` and `γ' 0 = w` has `|w|_{G(s,p)} ≤ d_s(γ 1, p)`.

True: `γ` stays near `x₀` (constant speed), paths leaving a fixed small ball are long, and
inside a normal ball, of radius bounded below uniformly for `(s, p)` near `q₀`, the radial
function `r = |exp_{s,p}⁻¹ ·|_{G(s,p)}` has `G`-gradient of norm `1` (Gauss lemma), so every
path from `γ 1` to `p` has length at least `r (γ 1) = |w|_{G(s,p)}`. -/
def CoordGeodesicLowerStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ q₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w : E, ‖w‖ < ρ →
        ∀ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G (s, x)) γ γ' →
          γ 0 = p → γ' 0 = w →
            ENNReal.ofReal (Real.sqrt (G (s, p) w w)) ≤
              coordEDist {x | (s, x) ∈ Ω} (fun x => G (s, x)) (γ 1) p

/-- **Child (Gauss lemma, calibration form).** For a `C^∞` family `G` of coordinate metrics on
an open `Ω ⊆ P × E` and `q₀ ∈ Ω` there is `ρ > 0` such that for `s ∈ B(s₀, ρ)`, `p ∈ B(x₀, ρ)`,
`‖w‖ < ρ`, every `G (s, ·)`-geodesic `γ` on `[0, 1]` in the slice with `γ 0 = p`, `γ' 0 = w`
and every `ε > 0`, there are an open `O`, `δ > 0` with `B̄(p, δ) ⊆ O` and a `C¹` function `f` on
`O` with `|df_x v| ≤ |v|_{G(s,x)}` on `O`, and `f ≥ f p + |w|_{G(s,p)} - ε` at `γ 1` and on the
sphere `S(p, δ)`.

True: take `O` a normal ball of `G (s, ·)` at `p` inside the slice, of radius bounded below
uniformly for `(s, p)` near `q₀`, `V = exp_{s,p}⁻¹` on `O`, and
`f = √(|V|²_{G(s,p)} + ε²)`. By the Gauss lemma `d(½|V|²) = G (s, ·) (R, ·)` with `R` the radial
field, `|R|_{G(s,·)} = |V|_{G(s,p)}`, so `|df| ≤ |V| / √(|V|² + ε²) ≤ 1`. Next `f p = ε`,
`V (γ 1) = w` (uniqueness of geodesics), so `f (γ 1) ≥ |w|`, and for `δ` fixed below the normal
radius and `ρ ≪ δ`, `|V| ≥ c δ ≥ |w|` on `S(p, δ)`. -/
def CoordGeodesicCalibrationStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ q₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w : E, ‖w‖ < ρ →
        ∀ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G (s, x)) γ γ' →
          γ 0 = p → γ' 0 = w → ∀ ε : ℝ, 0 < ε →
            ∃ O : Set E, IsOpen O ∧ ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall p δ ⊆ O ∧
              ∃ f : E → ℝ, ContDiffOn ℝ 1 f O ∧
                (∀ x ∈ O, ∀ v : E, |fderiv ℝ f x v| ≤ Real.sqrt (G (s, x) v v)) ∧
                f p + (Real.sqrt (G (s, p) w w) - ε) ≤ f (γ 1) ∧
                ∀ z ∈ Metric.sphere p δ, f p + (Real.sqrt (G (s, p) w w) - ε) ≤ f z

/-- **Child (normal coordinates and the Gauss lemma).** For a `C^∞` family `G` of coordinate
metrics on an open `Ω ⊆ P × E` and `q₀ ∈ Ω` there is `ρ > 0` such that for `s ∈ B(s₀, ρ)` and
`p ∈ B(x₀, ρ)` there are an open `O`, `δ > 0` with `B̄(p, δ) ⊆ O` and a `C¹` map `V` on `O`
(the inverse exponential map `exp_{s,p}⁻¹`) with
* `V p = 0`;
* (Gauss) `|G (s, p) (V x) (dV_x v)| ≤ |V x|_{G(s,p)} |v|_{G(s,x)}` on `O`;
* `V (γ 1) = w` for every `G (s, ·)`-geodesic `γ` on `[0, 1]` in the slice with `γ 0 = p`,
  `γ' 0 = w` and `‖w‖ < ρ`;
* `|w|_{G(s,p)} ≤ |V z|_{G(s,p)}` for `‖w‖ < ρ` and `z` on the sphere `S(p, δ)`.

True: take `O` a normal ball of `G (s, ·)` at `p` in the slice, of radius bounded below uniformly
for `(s, p)` near `q₀`. The Gauss lemma says `d(½ |V|²_{G(s,p)})_x = G (s, x) (R x, ·)` for the
radial field `R`, with `|R x|_{G(s,x)} = |V x|_{G(s,p)}`; Cauchy–Schwarz gives the inequality.
Uniqueness of geodesics gives `γ 1 = exp_{s,p} w`, and `‖exp_{s,p} v - p‖ ≤ C |v|` with `ρ ≪ δ`
gives the sphere bound. -/
def CoordNormalGaussStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ q₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ,
        ∃ O : Set E, IsOpen O ∧ ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall p δ ⊆ O ∧
          ∃ V : E → E, ContDiffOn ℝ 1 V O ∧ V p = 0 ∧
            (∀ x ∈ O, ∀ v : E, |G (s, p) (V x) (fderiv ℝ V x v)| ≤
              Real.sqrt (G (s, p) (V x) (V x)) * Real.sqrt (G (s, x) v v)) ∧
            (∀ w : E, ‖w‖ < ρ → ∀ γ γ' : ℝ → E,
              IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G (s, x)) γ γ' →
                γ 0 = p → γ' 0 = w → V (γ 1) = w) ∧
            ∀ w : E, ‖w‖ < ρ → ∀ z ∈ Metric.sphere p δ, G (s, p) w w ≤ G (s, p) (V z) (V z)

/-- A real inequality for the calibration: if `0 ≤ r ≤ S`, `0 ≤ m` and `|a| ≤ r m`, then
`|(1 / (2 S)) (a + a)| ≤ m`. -/
theorem abs_half_div_le {a r S m : ℝ} (hS : 0 < S) (hr : r ≤ S) (hm : 0 ≤ m)
    (ha : |a| ≤ r * m) : |(1 / (2 * S)) * (a + a)| ≤ m := by
  have h : (1 / (2 * S)) * (a + a) = a / S := by field_simp; ring
  rw [h, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  nlinarith

/-- **The calibration child over the normal-coordinate child**, with
`f = √ (|V|²_{G(s,p)} + ε²)`. -/
theorem coordGeodesicCalibration_of_normal (hn : CoordNormalGaussStatement) :
    CoordGeodesicCalibrationStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG q₀ hq₀
  obtain ⟨ρ, hρ, hN⟩ := hn E P Ω hΩ G hG q₀ hq₀
  refine ⟨ρ, hρ, fun s hs p hp w hw γ γ' hγ h0 h0' ε hε => ?_⟩
  obtain ⟨O, hO, δ, hδ, hK, V, hV, hV0, hGauss, hend, hsph⟩ := hN s hs p hp
  have hpΩ : (s, p) ∈ Ω := by
    have := (hγ 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [h0] at this
  set B := G (s, p) with hB
  have hBnn : ∀ u : E, 0 ≤ B u u := fun u => by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hG.2.2 _ hpΩ u hu).le
  have hBsym : ∀ u v : E, B u v = B v u := hG.2.1 _ hpΩ
  set q : E → ℝ := fun x => B (V x) (V x) + ε ^ 2 with hq
  have hqpos : ∀ x, 0 < q x := fun x => by
    have := hBnn (V x); positivity
  refine ⟨O, hO, δ, hδ, hK, fun x => Real.sqrt (q x), ?_, ?_, ?_, ?_⟩
  · exact (((contDiffOn_const.clm_apply hV).clm_apply hV).add contDiffOn_const).sqrt
      fun x _ => (hqpos x).ne'
  · intro x hx v
    have hVd : HasFDerivAt V (fderiv ℝ V x) x :=
      ((hV.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
    have h1 : HasFDerivAt (fun y => B (V y)) (B.comp (fderiv ℝ V x)) x :=
      B.hasFDerivAt.comp x hVd
    have h2 := ((h1.clm_apply hVd).add_const (ε ^ 2)).sqrt (hqpos x).ne'
    rw [h2.fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hBsym (fderiv ℝ V x v) (V x)]
    refine abs_half_div_le (Real.sqrt_pos.2 (hqpos x)) ?_ (Real.sqrt_nonneg _) (hGauss x hx v)
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  · have hq0 : q p = ε ^ 2 := by simp [hq, hV0]
    have hy : q (γ 1) = B w w + ε ^ 2 := by simp only [hq, hend w hw γ γ' hγ h0 h0']
    change Real.sqrt (q p) + (Real.sqrt (B w w) - ε) ≤ Real.sqrt (q (γ 1))
    rw [hq0, Real.sqrt_sq hε.le, hy]
    have := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : B w w ≤ B w w + ε ^ 2)
    linarith
  · intro z hz
    have hq0 : q p = ε ^ 2 := by simp [hq, hV0]
    change Real.sqrt (q p) + (Real.sqrt (B w w) - ε) ≤ Real.sqrt (q z)
    rw [hq0, Real.sqrt_sq hε.le]
    have : Real.sqrt (B w w) ≤ Real.sqrt (q z) :=
      Real.sqrt_le_sqrt ((hsph w hw z hz).trans (le_add_of_nonneg_right (sq_nonneg ε)))
    linarith

/-- **The lower bound over the calibration child**, by `le_coordEDist_of_calibration` and
`ε → 0`. -/
theorem coordGeodesicLower_of_calibration (hc : CoordGeodesicCalibrationStatement) :
    CoordGeodesicLowerStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG q₀ hq₀
  obtain ⟨ρ, hρ, hcal⟩ := hc E P Ω hΩ G hG q₀ hq₀
  refine ⟨ρ, hρ, fun s hs p hp w hw γ γ' hγ h0 h0' => ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨O, hO, δ, hδ, hK, f, hf, hfc, hfy, hfs⟩ :=
    hcal s hs p hp w hw γ γ' hγ h0 h0' ε (by exact_mod_cast hε)
  have h := le_coordEDist_of_calibration (U := {x | (s, x) ∈ Ω}) hO hf hfc hδ hK hfy hfs
  calc ENNReal.ofReal (Real.sqrt (G (s, p) w w))
      = ENNReal.ofReal ((Real.sqrt (G (s, p) w w) - ε) + ε) := by ring_nf
    _ ≤ ENNReal.ofReal (Real.sqrt (G (s, p) w w) - ε) + ENNReal.ofReal ε :=
      ENNReal.ofReal_add_le
    _ ≤ _ := by rw [ENNReal.ofReal_coe_nnreal]; gcongr

/-- **`CoordGeodesicMinimizingStatement` over the Gauss-lemma child**: the upper bound
`coordEDist_geodesic_le` and the lower bound `CoordGeodesicLowerStatement` give
`d_s(γ 1, p) = |w|_{G(s,p)}`. -/
theorem coordGeodesicMinimizing_of_lower (hl : CoordGeodesicLowerStatement) :
    CoordGeodesicMinimizingStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG q₀ hq₀
  obtain ⟨ρ, hρ, hlow⟩ := hl E P Ω hΩ G hG q₀ hq₀
  refine ⟨ρ, hρ, fun s hs p hp w hw γ γ' hγ h0 h0' => ?_⟩
  have hg : ∀ x ∈ {x | (s, x) ∈ Ω}, DifferentiableAt ℝ (fun x => G (s, x)) x := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ G (s, x) := hG.1.contDiffAt (hΩ.mem_nhds hx)
    exact (h1.comp x (by fun_prop : ContDiffAt ℝ ∞ (fun y : E => (s, y)) x)).differentiableAt
      (by simp)
  have hsym : ∀ x ∈ {x | (s, x) ∈ Ω}, ∀ v w : E, G (s, x) v w = G (s, x) w v :=
    fun x hx v w => hG.2.1 _ hx v w
  have hup := coordEDist_geodesic_le hγ hg hsym
  rw [h0, h0'] at hup
  have heq := le_antisymm hup (hlow s hs p hp w hw γ γ' hγ h0 h0')
  have hpΩ : (s, p) ∈ Ω := by
    have := (hγ 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [h0] at this
  have hnn : 0 ≤ G (s, p) w w := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (hG.2.2 _ hpΩ w hw0).le
  unfold coordDistSq
  rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hnn]


/-- **`CoordGeodesicMinimizingStatement` over its one child**, normal coordinates with the
Gauss lemma `CoordNormalGaussStatement`. -/
theorem coordGeodesicMinimizing_of_children (hn : CoordNormalGaussStatement) :
    CoordGeodesicMinimizingStatement :=
  coordGeodesicMinimizing_of_lower
    (coordGeodesicLower_of_calibration (coordGeodesicCalibration_of_normal hn))

end RicciFlow.Analysis.Manifold
