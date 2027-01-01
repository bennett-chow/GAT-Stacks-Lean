import IndexTheory.Analysis.HeatSymmetry
import IndexTheory.Analysis.GraphDuhamel
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Weak identities pass to the closed span of a core

If a family of continuous linear maps `Φ_x` has derivative `Φ′_x` along every vector of a set `S`,
with locally bounded norms, then it does so along the whole closed span of `S`. We use this for:

* the `y`-side identity `∂_τ Q_τ g = Q_τ (Lg) + R′_τ g` (from smooth tests to the closure `𝒢`);
* the weak heat identity `∂_r ℓ_r(h) = −ℓ_r(Lh)` of the energy argument (`HeatSymmetry.Hyp.hW`);
* the weak initial condition `ℓ_r(h) → P_y(b, h(y))` (`HeatSymmetry.Hyp.hI`), through its
  quantitative form `|ℓ_ε(h) − P_y(b, h(y))| ≤ K ‖Lh‖ ε^(1−β)`, which is closed in `(h, Lh)`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace GraphDuhamel

section Generic

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The vectors along which `x ↦ Φ_x p` has derivative `Φ′_x p` on `U`. -/
def derivSub (Φ Φ' : ℝ → W →L[ℝ] Y) (U : Set ℝ) : Submodule ℝ W where
  carrier := {p | ∀ x ∈ U, HasDerivAt (fun x => Φ x p) (Φ' x p) x}
  add_mem' := by
    intro p q hp hq x hx
    simp only [map_add]
    exact (hp x hx).add (hq x hx)
  zero_mem' := by
    intro x _
    simp only [map_zero]
    exact hasDerivAt_const x (0 : Y)
  smul_mem' := by
    intro c p hp x hx
    simp only [map_smul]
    exact (hp x hx).const_smul c

/-- `derivSub` is closed when the norms of `Φ′_x` are bounded by a continuous function. -/
theorem isClosed_derivSub {Φ Φ' : ℝ → W →L[ℝ] Y} {U : Set ℝ} (hU : IsOpen U) {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ U) (hΦ' : ∀ x ∈ U, ‖Φ' x‖ ≤ ρ x) :
    IsClosed (derivSub Φ Φ' U : Set W) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  show ∀ x ∈ U, HasDerivAt (fun x => Φ x p) (Φ' x p) x
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn (hρ.mono hsub)
  have : (𝓝[(derivSub Φ Φ' U : Set W)] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hsU : Metric.ball x (ε / 2) ⊆ U := Metric.ball_subset_closedBall.trans hsub
  have hρM : ∀ y ∈ Metric.ball x (ε / 2), ρ y ≤ max M 0 := by
    intro y hy
    have h := hM y (Metric.ball_subset_closedBall hy)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  have hev : ∀ δ > 0, ∀ᶠ q in 𝓝[(derivSub Φ Φ' U : Set W)] p, ‖p - q‖ < δ := fun δ hδ =>
    nhdsWithin_le_nhds (by
      filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
      rw [← dist_eq_norm, dist_comm]
      exact hq)
  have hunif : ∀ F : ℝ → W →L[ℝ] Y, (∀ y ∈ U, ‖F y‖ ≤ ρ y) →
      TendstoUniformlyOn (fun q y => F y q) (fun y => F y p) (𝓝[(derivSub Φ Φ' U : Set W)] p)
        (Metric.ball x (ε / 2)) := by
    intro F hF
    refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
    have hM1 : 0 < max M 0 + 1 := by positivity
    filter_upwards [hev (δ / (max M 0 + 1)) (by positivity)] with q hq y hy
    rw [dist_eq_norm, ← map_sub]
    calc ‖F y (p - q)‖ ≤ ‖F y‖ * ‖p - q‖ := (F y).le_opNorm _
      _ ≤ (max M 0 + 1) * ‖p - q‖ := mul_le_mul_of_nonneg_right
          ((hF y (hsU hy)).trans ((hρM y hy).trans (by linarith))) (norm_nonneg _)
      _ < (max M 0 + 1) * (δ / (max M 0 + 1)) := mul_lt_mul_of_pos_left hq hM1
      _ = δ := by field_simp
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun q y => Φ y q) (f' := fun q y => Φ' y q)
    (g := fun y => Φ y p) (g' := fun y => Φ' y p) Metric.isOpen_ball (hunif Φ' hΦ')
    (eventually_nhdsWithin_of_forall fun q hq y hy => hq y (hsU hy))
    (fun y _ => ((Φ y).continuous.tendsto p).mono_left nhdsWithin_le_nhds)
    (Metric.mem_ball_self (by linarith))

/-- **Derivative identities pass to the closed span.** -/
theorem hasDerivAt_of_mem_closure {Φ Φ' : ℝ → W →L[ℝ] Y} {U : Set ℝ} (hU : IsOpen U)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ U) (hΦ' : ∀ x ∈ U, ‖Φ' x‖ ≤ ρ x) {S : Set W}
    (hS : ∀ p ∈ S, ∀ x ∈ U, HasDerivAt (fun x => Φ x p) (Φ' x p) x) {p : W}
    (hp : p ∈ (Submodule.span ℝ S).topologicalClosure) :
    ∀ x ∈ U, HasDerivAt (fun x => Φ x p) (Φ' x p) x :=
  Submodule.topologicalClosure_minimal _ (t := derivSub Φ Φ' U)
    (Submodule.span_le.mpr fun q hq => hS q hq)
    (isClosed_derivSub hU hρ hΦ') hp

end Generic

section YSide

variable {𝔅 : Type*} [NormedAddCommGroup 𝔅] [NormedSpace ℝ 𝔅]

/-- **The `y`-side identity passes from a core `S` to the closed span of `S`.** -/
theorem hy_closure {𝒬 ℛ' : ℝ → 𝔅 →L[ℝ] 𝔅} {T : ℝ}
    (hQc : ContinuousOn 𝒬 (Ioo 0 T)) (hR'c : ContinuousOn ℛ' (Ioo 0 T))
    {S : Set (𝔅 × 𝔅)}
    (hS : ∀ p ∈ S, ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => 𝒬 τ p.1) (-𝒬 τ p.2 + ℛ' τ p.1) τ)
    {p : 𝔅 × 𝔅} (hp : p ∈ (Submodule.span ℝ S).topologicalClosure) :
    ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => 𝒬 τ p.1) (-𝒬 τ p.2 + ℛ' τ p.1) τ := by
  have hfst := ContinuousLinearMap.norm_fst_le ℝ 𝔅 𝔅
  have hsnd := ContinuousLinearMap.norm_snd_le ℝ 𝔅 𝔅
  have hcomp : ∀ (K : 𝔅 →L[ℝ] 𝔅) (Pr : 𝔅 × 𝔅 →L[ℝ] 𝔅), ‖Pr‖ ≤ 1 → ‖K.comp Pr‖ ≤ ‖K‖ :=
    fun K Pr hPr => (K.opNorm_comp_le Pr).trans
      ((mul_le_mul_of_nonneg_left hPr (norm_nonneg _)).trans (le_of_eq (mul_one _)))
  refine hasDerivAt_of_mem_closure (Φ := fun τ => (𝒬 τ).comp (ContinuousLinearMap.fst ℝ 𝔅 𝔅))
    (Φ' := fun τ => -(𝒬 τ).comp (ContinuousLinearMap.snd ℝ 𝔅 𝔅) +
      (ℛ' τ).comp (ContinuousLinearMap.fst ℝ 𝔅 𝔅))
    (ρ := fun τ => ‖𝒬 τ‖ + ‖ℛ' τ‖) isOpen_Ioo (hQc.norm.add hR'c.norm) ?_ hS hp
  intro τ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add (hcomp (𝒬 τ) _ hsnd) (hcomp (ℛ' τ) _ hfst)

end YSide

end GraphDuhamel

namespace HeatSymmetry

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Linear

variable {P : X → V →L[ℝ] V →L[ℝ] ℝ} {E : ℝ → X → X → (V →L[ℝ] V)}
  (hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
include hE

theorem ell_add (hP : Continuous P) {s : ℝ} (hs : 0 < s) (y : X) (b : V) (h₁ h₂ : X →ᵇ V) :
    ell μ P E y b s (h₁ + h₂) = ell μ P E y b s h₁ + ell μ P E y b s h₂ := by
  rw [ell, ell, ell, ← integral_add (integrable_of_cont μ (continuous_integrand hE hP hs y b h₁))
    (integrable_of_cont μ (continuous_integrand hE hP hs y b h₂))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add]

/-- `h ↦ ℓ_s(h)` as a continuous linear functional (zero for `s ≤ 0`). -/
def ellCLM (hP : Continuous P) (s : ℝ) (y : X) (b : V) : (X →ᵇ V) →L[ℝ] ℝ :=
  if hs : 0 < s then
    LinearMap.mkContinuous
      { toFun := fun h => ell μ P E y b s h
        map_add' := fun h₁ h₂ => ell_add μ hE hP hs y b h₁ h₂
        map_smul' := fun c h => by
          simp only [ell_smul μ, smul_eq_mul, RingHom.id_apply] }
      (∫ x, ‖P x (E s x y b)‖ ∂μ) (fun h => by
        have hEc : Continuous fun x => E s x y :=
          hE.comp_continuous (f := fun x : X => ((s, x, y) : ℝ × X × X))
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
            (fun _ => ⟨hs, mem_univ _⟩)
        have hc : Continuous fun x => ‖P x (E s x y b)‖ :=
          (hP.clm_apply (hEc.clm_apply continuous_const)).norm
        show ‖ell μ P E y b s h‖ ≤ _
        rw [ell, ← MeasureTheory.integral_mul_const]
        refine norm_integral_le_of_norm_le ((integrable_of_cont μ hc).mul_const _)
          (Eventually.of_forall fun x => ?_)
        exact ((P x (E s x y b)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) (norm_nonneg _)))
  else 0

theorem ellCLM_apply (hP : Continuous P) {s : ℝ} (hs : 0 < s) (y : X) (b : V) (h : X →ᵇ V) :
    ellCLM μ hE hP s y b h = ell μ P E y b s h := by
  rw [ellCLM, dite_eq_left_of_eq_true (eq_true hs)]
  rfl

theorem norm_ellCLM_le (hP : Continuous P) {T β C M : ℝ} (hC0 : 0 ≤ C) (hM : ∀ x, ‖P x‖ ≤ M)
    (hcolb : ∀ r ∈ Ioc 0 T, ∀ y, ∫ x, ‖E r x y‖ ∂μ ≤ C * r ^ (-β)) {s : ℝ} (hs : s ∈ Ioc 0 T)
    (y : X) (b : V) : ‖ellCLM μ hE hP s y b‖ ≤ M * ‖b‖ * (C * s ^ (-β)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (P y)).trans (hM y)
  have hpos : 0 ≤ M * ‖b‖ * (C * s ^ (-β)) := by
    have := Real.rpow_nonneg hs.1.le (-β)
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hpos fun h => ?_
  rw [ellCLM_apply μ hE hP hs.1, Real.norm_eq_abs]
  exact (abs_ell_le μ hE hM hcolb hs y b h).trans (le_of_eq (by ring))

end Linear

section Closure

variable {P : X → V →L[ℝ] V →L[ℝ] ℝ} {E : ℝ → X → X → (V →L[ℝ] V)}
  (hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
include hE

/-- **The weak heat identity passes from a core `S` to the closed span of `S`.** -/
theorem hW_closure (hP : Continuous P) {T β C : ℝ} (hC0 : 0 ≤ C)
    (hcolb : ∀ r ∈ Ioc 0 T, ∀ y, ∫ x, ‖E r x y‖ ∂μ ≤ C * r ^ (-β)) (y : X) (b : V)
    {S : Set ((X →ᵇ V) × (X →ᵇ V))}
    (hS : ∀ p ∈ S, ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun r => ell μ P E y b r p.1) (-ell μ P E y b r p.2) r)
    {p : (X →ᵇ V) × (X →ᵇ V)} (hp : p ∈ (Submodule.span ℝ S).topologicalClosure) :
    ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => ell μ P E y b r p.1) (-ell μ P E y b r p.2) r := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    hP.continuousOn
  have hM' : ∀ x, ‖P x‖ ≤ max M 0 := fun x => (hM x (mem_univ x)).trans (le_max_left _ _)
  have key : ∀ q : (X →ᵇ V) × (X →ᵇ V), ∀ r ∈ Ioo 0 T,
      (HasDerivAt (fun r => ((ellCLM μ hE hP r y b).comp
          (ContinuousLinearMap.fst ℝ (X →ᵇ V) (X →ᵇ V))) q)
        ((-((ellCLM μ hE hP r y b).comp (ContinuousLinearMap.snd ℝ (X →ᵇ V) (X →ᵇ V)))) q) r ↔
      HasDerivAt (fun r => ell μ P E y b r q.1) (-ell μ P E y b r q.2) r) := by
    intro q r hr
    have he : (fun r => ellCLM μ hE hP r y b q.1) =ᶠ[𝓝 r] (fun r => ell μ P E y b r q.1) := by
      filter_upwards [Ioi_mem_nhds hr.1] with z hz
      exact ellCLM_apply μ hE hP hz y b q.1
    show HasDerivAt (fun r => ellCLM μ hE hP r y b q.1) (-(ellCLM μ hE hP r y b q.2)) r ↔ _
    rw [ellCLM_apply μ hE hP hr.1, he.hasDerivAt_iff]
  have hsnd := ContinuousLinearMap.norm_snd_le ℝ (X →ᵇ V) (X →ᵇ V)
  have hcomp : ∀ (K : (X →ᵇ V) →L[ℝ] ℝ) (Pr : (X →ᵇ V) × (X →ᵇ V) →L[ℝ] (X →ᵇ V)), ‖Pr‖ ≤ 1 →
      ‖K.comp Pr‖ ≤ ‖K‖ :=
    fun K Pr hPr => (K.opNorm_comp_le Pr).trans
      ((mul_le_mul_of_nonneg_left hPr (norm_nonneg _)).trans (le_of_eq (mul_one _)))
  have h := GraphDuhamel.hasDerivAt_of_mem_closure
    (Φ := fun r => (ellCLM μ hE hP r y b).comp (ContinuousLinearMap.fst ℝ (X →ᵇ V) (X →ᵇ V)))
    (Φ' := fun r => -((ellCLM μ hE hP r y b).comp (ContinuousLinearMap.snd ℝ (X →ᵇ V) (X →ᵇ V))))
    (ρ := fun r => max M 0 * ‖b‖ * (C * r ^ (-β))) isOpen_Ioo
    (continuousOn_const.mul (continuousOn_const.mul fun τ hτ =>
      (Real.continuousAt_rpow_const τ (-β) (Or.inl hτ.1.ne')).continuousWithinAt))
    (fun r hr => by
      rw [norm_neg]
      exact (hcomp _ _ hsnd).trans (norm_ellCLM_le μ hE hP hC0 hM' hcolb ⟨hr.1, hr.2.le⟩ y b))
    (S := S) (fun q hq r hr => (key q r hr).mpr (hS q hq r hr)) hp
  exact fun r hr => (key p r hr).mp (h r hr)

/-- The quantitative weak initial condition for a single pair `(h, g)`. -/
theorem abs_ell_sub_le_of (hP : Continuous P) {T β C M : ℝ} (hβ : β < 1) (hC0 : 0 ≤ C)
    (hM : ∀ x, ‖P x‖ ≤ M) (hcolb : ∀ r ∈ Ioc 0 T, ∀ y, ∫ x, ‖E r x y‖ ∂μ ≤ C * r ^ (-β))
    (y : X) (b : V) {h g : X →ᵇ V}
    (hW : ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => ell μ P E y b r h) (-ell μ P E y b r g) r)
    (hI : Tendsto (fun r => ell μ P E y b r h) (𝓝[>] 0) (𝓝 (P y b (h y))))
    {ε : ℝ} (hε : ε ∈ Ioo 0 T) :
    |ell μ P E y b ε h - P y b (h y)| ≤ M * ‖b‖ * ‖g‖ * C * (ε ^ (1 - β) / (1 - β)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (P y)).trans (hM y)
  set K := M * ‖b‖ * ‖g‖ * C with hK
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ a ∈ Ioo 0 ε,
      |ell μ P E y b ε h - ell μ P E y b a h| ≤ K * (ε ^ (1 - β) / (1 - β)) := by
    intro a ha
    have hcont : ContinuousOn (fun r => -ell μ P E y b r g) (Set.uIcc a ε) :=
      ((continuousOn_ell μ hE hP y b g).neg).mono (fun r hr => by
        rw [Set.uIcc_of_le ha.2.le] at hr; exact lt_of_lt_of_le ha.1 hr.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => ell μ P E y b r h)
      (f' := fun r => -ell μ P E y b r g) (fun r hr => by
        rw [Set.uIcc_of_le ha.2.le] at hr
        exact hW r ⟨lt_of_lt_of_le ha.1 hr.1, lt_of_le_of_lt hr.2 hε.2⟩)
      hcont.intervalIntegrable
    rw [← hftc, ← Real.norm_eq_abs]
    have hrp : IntervalIntegrable (fun r : ℝ => K * r ^ (-β)) MeasureTheory.volume 0 ε :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
    calc ‖∫ r in a..ε, -ell μ P E y b r g‖ ≤ ∫ r in a..ε, K * r ^ (-β) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ha.2.le
            (Eventually.of_forall fun r hr => ?_) (hrp.mono_set (by
              rw [Set.uIcc_of_le ha.2.le, Set.uIcc_of_le hε.1.le]
              exact Icc_subset_Icc ha.1.le le_rfl))
          rw [norm_neg, Real.norm_eq_abs]
          refine (abs_ell_le μ hE hM hcolb ⟨lt_trans ha.1 hr.1, hr.2.trans hε.2.le⟩ y b g).trans
            (le_of_eq ?_)
          ring
      _ ≤ ∫ r in (0 : ℝ)..ε, K * r ^ (-β) := by
          refine intervalIntegral.integral_mono_interval ha.1.le ha.2.le le_rfl ?_ hrp
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
          exact mul_nonneg hK0 (Real.rpow_nonneg hr.1.le _)
      _ = K * (ε ^ (1 - β) / (1 - β)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
            Real.zero_rpow (by linarith : (-β + 1) ≠ 0), sub_zero, show -β + 1 = 1 - β by ring]
  have hlim : Tendsto (fun a => |ell μ P E y b ε h - ell μ P E y b a h|) (𝓝[>] 0)
      (𝓝 |ell μ P E y b ε h - P y b (h y)|) :=
    ((tendsto_const_nhds.sub hI).abs)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hε.1] with a ha
  exact hbound a ha

/-- **The weak initial condition passes from a core `S` to the closed span of `S`.** -/
theorem hI_closure (hP : Continuous P) {T β C : ℝ} (hT : 0 < T) (hβ : β < 1) (hC0 : 0 ≤ C)
    (hcolb : ∀ r ∈ Ioc 0 T, ∀ y, ∫ x, ‖E r x y‖ ∂μ ≤ C * r ^ (-β)) (y : X) (b : V)
    {S : Set ((X →ᵇ V) × (X →ᵇ V))}
    (hSW : ∀ p ∈ S, ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun r => ell μ P E y b r p.1) (-ell μ P E y b r p.2) r)
    (hSI : ∀ p ∈ S, Tendsto (fun r => ell μ P E y b r p.1) (𝓝[>] 0) (𝓝 (P y b (p.1 y))))
    {p : (X →ᵇ V) × (X →ᵇ V)} (hp : p ∈ (Submodule.span ℝ S).topologicalClosure) :
    Tendsto (fun r => ell μ P E y b r p.1) (𝓝[>] 0) (𝓝 (P y b (p.1 y))) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    hP.continuousOn
  have hM' : ∀ x, ‖P x‖ ≤ max M 0 := fun x => (hM x (mem_univ x)).trans (le_max_left _ _)
  -- the initial condition (in `ellCLM` form) is linear in the pair
  let IS : Submodule ℝ ((X →ᵇ V) × (X →ᵇ V)) :=
    { carrier := {q | Tendsto (fun r => ellCLM μ hE hP r y b q.1) (𝓝[>] 0) (𝓝 (P y b (q.1 y)))}
      add_mem' := by
        intro q₁ q₂ hq₁ hq₂
        simp only [mem_ofPred_eq, Prod.fst_add, map_add, BoundedContinuousFunction.coe_add,
          Pi.add_apply] at hq₁ hq₂ ⊢
        exact hq₁.add hq₂
      zero_mem' := by
        simp only [mem_ofPred_eq, Prod.fst_zero, map_zero, BoundedContinuousFunction.coe_zero,
          Pi.zero_apply]
        exact tendsto_const_nhds
      smul_mem' := by
        intro c q hq
        simp only [mem_ofPred_eq, Prod.smul_fst, map_smul, BoundedContinuousFunction.coe_smul,
          smul_eq_mul] at hq ⊢
        exact hq.const_mul c }
  have hevq : ∀ q : (X →ᵇ V) × (X →ᵇ V),
      (fun r => ellCLM μ hE hP r y b q.1) =ᶠ[𝓝[>] 0] (fun r => ell μ P E y b r q.1) :=
    fun q => eventually_nhdsWithin_of_forall fun r hr => ellCLM_apply μ hE hP hr y b q.1
  have hspanI : Submodule.span ℝ S ≤ IS := Submodule.span_le.mpr fun q hq =>
    (hSI q hq).congr' (hevq q).symm
  -- the quantitative bound holds on the span, and is a closed condition
  set QS : Set ((X →ᵇ V) × (X →ᵇ V)) := {q | ∀ ε ∈ Ioo 0 T,
    |ellCLM μ hE hP ε y b q.1 - P y b (q.1 y)| ≤
      max M 0 * ‖b‖ * ‖q.2‖ * C * (ε ^ (1 - β) / (1 - β))} with hQS
  have hspanQ : (Submodule.span ℝ S : Set ((X →ᵇ V) × (X →ᵇ V))) ⊆ QS := by
    intro q hq ε hε
    have hqW := hW_closure μ hE hP hC0 hcolb y b hSW
      (Submodule.le_topologicalClosure _ hq)
    have hqI : Tendsto (fun r => ell μ P E y b r q.1) (𝓝[>] 0) (𝓝 (P y b (q.1 y))) :=
      (hspanI hq).congr' (hevq q)
    rw [ellCLM_apply μ hE hP hε.1]
    exact abs_ell_sub_le_of μ hE hP hβ hC0 hM' hcolb y b hqW hqI hε
  have hQSc : IsClosed QS := by
    have e : QS = ⋂ ε ∈ Ioo 0 T, {q : (X →ᵇ V) × (X →ᵇ V) |
        |ellCLM μ hE hP ε y b q.1 - P y b (q.1 y)| ≤
          max M 0 * ‖b‖ * ‖q.2‖ * C * (ε ^ (1 - β) / (1 - β))} := by
      ext q
      simp only [hQS, mem_ofPred_eq, mem_iInter]
    rw [e]
    refine isClosed_biInter fun ε _ => isClosed_le ?_ ?_
    · exact (((ellCLM μ hE hP ε y b).continuous.comp continuous_fst).sub
        ((P y b).continuous.comp
          ((BoundedContinuousFunction.evalCLM ℝ y).continuous.comp continuous_fst))).abs
    · exact (((continuous_const.mul continuous_snd.norm).mul continuous_const).mul
        continuous_const)
  have hpQ : p ∈ QS := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hp
    exact closure_minimal hspanQ hQSc hp
  -- squeeze
  have hpow : Tendsto (fun ε : ℝ => ε ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hbd : Tendsto (fun ε => max M 0 * ‖b‖ * ‖p.2‖ * C * (ε ^ (1 - β) / (1 - β))) (𝓝[>] 0)
      (𝓝 0) := by
    have := (hpow.div_const (1 - β)).const_mul (max M 0 * ‖b‖ * ‖p.2‖ * C)
    rw [zero_div, mul_zero] at this
    exact this
  have herr : Tendsto (fun ε => ell μ P E y b ε p.1 - P y b (p.1 y)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
    rw [Real.norm_eq_abs, ← ellCLM_apply μ hE hP hε.1]
    exact hpQ ε hε
  have h := herr.add_const (P y b (p.1 y))
  rw [zero_add] at h
  exact h.congr fun ε => sub_add_cancel _ _

end Closure

section Assembly

variable [CompleteSpace V] {P : X → V →L[ℝ] V →L[ℝ] ℝ} {E : ℝ → X → X → (V →L[ℝ] V)}
  (hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))

/-- **Assembly of the energy-argument hypotheses** (R2–R4 glued). Let `S` be a core of test pairs
`(h, Lh)` for which the weak heat identity and the weak initial condition of `E` hold, and let
`𝒢` be the closed span of `S`. If the parametrix operators satisfy `GraphDuhamel.Hyp` on `𝒢`, and
the columns of `E` are Levi columns `q_t + ∫₀ᵗ Q_{t−s} c_s ds` (with `c` solving the Volterra
equation), then `HeatSymmetry.Hyp` holds; hence `symmetry` and `pairing_semigroup` apply. -/
theorem hyp_of_levi {T β C A β' : ℝ} (hT : 0 < T) (hβ : β < 1) (hC0 : 0 ≤ C) (hP : Continuous P)
    (hPs : ∀ x u v, P x u v = P x v u)
    (hcolb : ∀ r ∈ Ioc 0 T, ∀ y, ∫ x, ‖E r x y‖ ∂μ ≤ C * r ^ (-β))
    {S : Set ((X →ᵇ V) × (X →ᵇ V))}
    (hSW : ∀ (y : X) (b : V), ∀ p ∈ S, ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun r => ell μ P E y b r p.1) (-ell μ P E y b r p.2) r)
    (hSI : ∀ (y : X) (b : V), ∀ p ∈ S,
      Tendsto (fun r => ell μ P E y b r p.1) (𝓝[>] 0) (𝓝 (P y b (p.1 y))))
    {𝒬 ℛ ℛ' : ℝ → (X →ᵇ V) →L[ℝ] (X →ᵇ V)} {𝒬L : ℝ → (X →ᵇ V) → (X →ᵇ V)}
    (H𝒬 : GraphDuhamel.Hyp (Submodule.span ℝ S).topologicalClosure 𝒬 ℛ ℛ' 𝒬L T A β')
    {c w q qL r : X → V → ℝ → X →ᵇ V}
    (hc : ∀ y b, ContinuousOn (c y b) (Icc 0 T)) (hw : ∀ y b, ContinuousOn (w y b) (Icc 0 T))
    (hcw : ∀ y b, ∀ s ∈ Icc 0 T, (c y b s, w y b s) ∈ (Submodule.span ℝ S).topologicalClosure)
    (hR'v : ∀ y b, ∃ B', ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ℛ' τ (c y b s)‖ ≤ B' * τ ^ (-β'))
    (h0 : ∀ y b, ∀ s ∈ Icc 0 T, Tendsto (fun τ => 𝒬 τ (c y b s)) (𝓝[>] 0) (𝓝 (c y b s)))
    (hq : ∀ y b, ∀ t ∈ Ioo 0 T, (q y b t, qL y b t) ∈ (Submodule.span ℝ S).topologicalClosure)
    (hqd : ∀ y b, ∀ t ∈ Ioo 0 T, HasDerivAt (q y b) (r y b t - qL y b t) t)
    (hqL : ∀ y b, ContinuousOn (qL y b) (Ioo 0 T))
    (hvolt : ∀ y b, ∀ t ∈ Ioo 0 T,
      c y b t = -r y b t - ∫ s in (0 : ℝ)..t, ℛ (t - s) (c y b s))
    (hcol : ∀ y b, ∀ t ∈ Ioo 0 T, col hE t y b = q y b t + GraphDuhamel.duh 𝒬 (c y b) t) :
    Hyp μ P hE T β C ((Submodule.span ℝ S).topologicalClosure : Set ((X →ᵇ V) × (X →ᵇ V)))
      (fun y b t => qL y b t + GraphDuhamel.duhL 𝒬 ℛ ℛ' (c y b) (w y b) t) where
  hT := hT
  hβ := hβ
  hC0 := hC0
  hP := hP
  hPs := hPs
  hcolb := hcolb
  hW := fun y b _ hp => hW_closure μ hE hP hC0 hcolb y b (hSW y b) hp
  hI := fun y b _ hp => hI_closure μ hE hP hT hβ hC0 hcolb y b (hSW y b) (hSI y b) hp
  hmem := fun y b τ hτ => by
    rw [hcol y b τ hτ]
    exact (GraphDuhamel.levi_col H𝒬 (hc y b) (hw y b) (hR'v y b) (hcw y b) (h0 y b) (hq y b)
      (hqd y b) (hvolt y b) hτ).1
  hstrong := fun y b τ hτ => by
    have h := (GraphDuhamel.levi_col H𝒬 (hc y b) (hw y b) (hR'v y b) (hcw y b) (h0 y b) (hq y b)
      (hqd y b) (hvolt y b) hτ).2
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    exact hcol y b t ht
  hLc := fun y b => GraphDuhamel.continuousOn_levi_L H𝒬 (hc y b) (hw y b) (hR'v y b) (hqL y b)

end Assembly

end HeatSymmetry

end IndexTheory
