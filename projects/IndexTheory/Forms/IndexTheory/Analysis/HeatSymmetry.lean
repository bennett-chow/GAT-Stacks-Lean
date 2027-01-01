import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Symmetry of a heat kernel whose columns are strong solutions

Abstract energy argument. The operator is given by a graph relation `𝒢 ⊆ (X →ᵇ V) × (X →ᵇ V)`
(pairs `(h, Lh)`; it need not be a function, so a closure of `D²` from a core may be used). Let
`E_t(x, y)` be a kernel on a compact space satisfying the weak heat equation
`d/dt ⟨E_t(·, y) b, h⟩ = −⟨E_t(·, y) b, g⟩` and the weak initial condition for `(h, g) ∈ 𝒢`, with a
weakly singular column bound `∫ ‖E_t(x, y)‖ dμ(x) ≤ C t^(−β)` (`β < 1`). If the columns
`E_τ(·, y) b` are strong solutions, `(col_τ, Λ_τ) ∈ 𝒢` and `∂_τ col = −Λ_τ` in the sup norm with
`Λ` continuous, then `P_y(b, E_t(y, y') b') = P_{y'}(b', E_t(y', y) b)` and the semigroup law holds
in pairing form.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace HeatSymmetry

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The weak pairing `ℓ_s(h) = ∫ P_x(E_s(x, y) b, h(x)) dμ(x)` of a column with a test. -/
def ell (P : X → V →L[ℝ] V →L[ℝ] ℝ) (E : ℝ → X → X → (V →L[ℝ] V)) (y : X) (b : V) (s : ℝ)
    (h : X →ᵇ V) : ℝ :=
  ∫ x, P x (E s x y b) (h x) ∂μ

/-- The columns as bounded continuous functions (zero for `τ ≤ 0`). -/
def col {E : ℝ → X → X → (V →L[ℝ] V)}
    (hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) (τ : ℝ) (y : X)
    (b : V) : X →ᵇ V :=
  if hτ : 0 < τ then
    BoundedContinuousFunction.mkOfCompact ⟨fun x => E τ x y b,
      (hE.comp_continuous (f := fun x : X => ((τ, x, y) : ℝ × X × X))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun _ => ⟨hτ, mem_univ _⟩)).clm_apply continuous_const⟩
  else 0

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
theorem col_apply {E : ℝ → X → X → (V →L[ℝ] V)}
    {hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)} {τ : ℝ}
    (hτ : 0 < τ) (y : X) (b : V) (x : X) : col hE τ y b x = E τ x y b := by
  rw [col, dite_eq_left_of_eq_true (eq_true hτ)]
  rfl

/-- Hypotheses of the energy argument. -/
structure Hyp (P : X → V →L[ℝ] V →L[ℝ] ℝ) {E : ℝ → X → X → (V →L[ℝ] V)}
    (hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (T β C : ℝ) (𝒢 : Set ((X →ᵇ V) × (X →ᵇ V))) (Λ : X → V → ℝ → X →ᵇ V) : Prop where
  hT : 0 < T
  hβ : β < 1
  hC0 : 0 ≤ C
  hP : Continuous P
  hPs : ∀ x u v, P x u v = P x v u
  hcolb : ∀ r ∈ Ioc 0 T, ∀ y, ∫ x, ‖E r x y‖ ∂μ ≤ C * r ^ (-β)
  hW : ∀ (y : X) (b : V), ∀ p ∈ 𝒢, ∀ r ∈ Ioo 0 T,
    HasDerivAt (fun r => ell μ P E y b r p.1) (-ell μ P E y b r p.2) r
  hI : ∀ (y : X) (b : V), ∀ p ∈ 𝒢,
    Tendsto (fun r => ell μ P E y b r p.1) (𝓝[>] 0) (𝓝 (P y b (p.1 y)))
  hmem : ∀ (y : X) (b : V), ∀ τ ∈ Ioo 0 T, (col hE τ y b, Λ y b τ) ∈ 𝒢
  hstrong : ∀ (y : X) (b : V), ∀ τ ∈ Ioo 0 T,
    HasDerivAt (fun τ => col hE τ y b) (-Λ y b τ) τ
  hLc : ∀ (y : X) (b : V), ContinuousOn (Λ y b) (Ioo 0 T)

section Basic
variable {P : X → V →L[ℝ] V →L[ℝ] ℝ} {E : ℝ → X → X → (V →L[ℝ] V)}
  (hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
include hE

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [FiniteDimensional ℝ V] in
theorem continuous_integrand (hP : Continuous P) {s : ℝ} (hs : 0 < s) (y : X) (b : V)
    (h : X →ᵇ V) : Continuous fun x => P x (E s x y b) (h x) := by
  have h1 : Continuous fun x => E s x y :=
    hE.comp_continuous (f := fun x : X => ((s, x, y) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) (fun _ => ⟨hs, mem_univ _⟩)
  exact (hP.clm_apply (h1.clm_apply continuous_const)).clm_apply h.continuous

omit hE [SecondCountableTopology X] [FiniteDimensional ℝ V] in
theorem integrable_of_cont {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => hM x (mem_univ x))

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
theorem ell_sub (hP : Continuous P) {s : ℝ} (hs : 0 < s) (y : X) (b : V) (h₁ h₂ : X →ᵇ V) :
    ell μ P E y b s (h₁ - h₂) = ell μ P E y b s h₁ - ell μ P E y b s h₂ := by
  rw [ell, ell, ell, ← integral_sub (integrable_of_cont μ (continuous_integrand hE hP hs y b h₁))
    (integrable_of_cont μ (continuous_integrand hE hP hs y b h₂))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, map_sub]

omit hE [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]
  [FiniteDimensional ℝ V] in
theorem ell_smul {s : ℝ} (y : X) (b : V) (c : ℝ) (h : X →ᵇ V) :
    ell μ P E y b s (c • h) = c * ell μ P E y b s h := by
  rw [ell, ell, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [BoundedContinuousFunction.coe_smul, map_smul, smul_eq_mul]

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- `|ℓ_s(h)| ≤ M ‖b‖ C s^(−β) ‖h‖`. -/
theorem abs_ell_le {T β C M : ℝ} (hM : ∀ x, ‖P x‖ ≤ M)
    (hcolb : ∀ r ∈ Ioc 0 T, ∀ y, ∫ x, ‖E r x y‖ ∂μ ≤ C * r ^ (-β))
    {s : ℝ} (hs : s ∈ Ioc 0 T) (y : X) (b : V) (h : X →ᵇ V) :
    |ell μ P E y b s h| ≤ M * ‖b‖ * ‖h‖ * (C * s ^ (-β)) := by
  have hEc : Continuous fun x => E s x y :=
    hE.comp_continuous (f := fun x : X => ((s, x, y) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) (fun _ => ⟨hs.1, mem_univ _⟩)
  rw [ell, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_of_cont μ hEc.norm).const_mul (M * ‖b‖ * ‖h‖))
    (Eventually.of_forall fun x => ?_)).trans ?_
  · have hM0 : 0 ≤ M := (norm_nonneg (P x)).trans (hM x)
    calc ‖P x (E s x y b) (h x)‖ ≤ ‖P x (E s x y b)‖ * ‖h x‖ := (P x (E s x y b)).le_opNorm _
      _ ≤ (M * (‖E s x y‖ * ‖b‖)) * ‖h‖ := mul_le_mul
          (((P x).le_opNorm _).trans (mul_le_mul (hM x) ((E s x y).le_opNorm b) (norm_nonneg _) hM0))
          (BoundedContinuousFunction.norm_coe_le_norm h x) (norm_nonneg _) (by positivity)
      _ = M * ‖b‖ * ‖h‖ * ‖E s x y‖ := by ring
  · rw [integral_const_mul]
    have hM0 : 0 ≤ M := (norm_nonneg (P y)).trans (hM y)
    exact mul_le_mul_of_nonneg_left (hcolb s hs y) (by positivity)

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- `s ↦ ℓ_s(w)` is continuous for `s > 0`, for every bounded continuous `w`. -/
theorem continuousOn_ell (hP : Continuous P) (y : X) (b : V) (w : X →ᵇ V) :
    ContinuousOn (fun s => ell μ P E y b s w) (Ioi 0) := by
  have hF : ContinuousOn (fun q : ℝ × X => P q.2 (E q.1 q.2 y b) (w q.2)) (Ioi 0 ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : ℝ × X => E q.1 q.2 y) (Ioi 0 ×ˢ univ) :=
      hE.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        (fun q hq => ⟨hq.1, mem_univ _⟩)
    exact ((hP.comp continuous_snd).continuousOn.clm_apply (h1.clm_apply continuousOn_const)).clm_apply
      (w.continuous.comp continuous_snd).continuousOn
  intro s₀ hs₀
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s₀ / 2) (b := 2 * s₀)).prod isCompact_univ
    |>.exists_bound_of_continuousOn (hF.mono (prod_mono (fun s hs => by
      show (0 : ℝ) < s; linarith [hs.1]) le_rfl))
  have hnhds : Icc (s₀ / 2) (2 * s₀) ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
  refine (continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_).continuousWithinAt
  · filter_upwards [hnhds] with s hs
    exact (continuous_integrand hE hP (by linarith [hs.1] : 0 < s) y b w).aestronglyMeasurable
  · filter_upwards [hnhds] with s hs
    exact Eventually.of_forall fun x => hM (s, x) ⟨hs, mem_univ _⟩
  · refine Eventually.of_forall fun x => ?_
    have hat : ContinuousAt (fun q : ℝ × X => P q.2 (E q.1 q.2 y b) (w q.2)) (s₀, x) :=
      hF.continuousAt (prod_mem_nhds (Ioi_mem_nhds hs₀') univ_mem)
    exact hat.comp (f := fun s => (s, x)) (continuousAt_id.prodMk continuousAt_const)

end Basic

section Main
variable {P : X → V →L[ℝ] V →L[ℝ] ℝ} {E : ℝ → X → X → (V →L[ℝ] V)}
  {hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)}
  {T β C : ℝ} {𝒢 : Set ((X →ᵇ V) × (X →ᵇ V))} {Λ : X → V → ℝ → X →ᵇ V}

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- **Quantitative weak initial condition.** -/
theorem abs_ell_sub_le (H : Hyp μ P hE T β C 𝒢 Λ) {M : ℝ} (hM : ∀ x, ‖P x‖ ≤ M) (y : X) (b : V)
    {h g : X →ᵇ V} (hh : (h, g) ∈ 𝒢) {ε : ℝ} (hε : ε ∈ Ioo 0 T) :
    |ell μ P E y b ε h - P y b (h y)| ≤
      M * ‖b‖ * ‖g‖ * C * (ε ^ (1 - β) / (1 - β)) := by
  have hβ := H.hβ
  have hM0 : 0 ≤ M := (norm_nonneg (P y)).trans (hM y)
  set K := M * ‖b‖ * ‖g‖ * C with hK
  have hK0 : 0 ≤ K := by have := H.hC0; positivity
  have hbound : ∀ a ∈ Ioo 0 ε, |ell μ P E y b ε h - ell μ P E y b a h| ≤ K * (ε ^ (1 - β) / (1 - β)) := by
    intro a ha
    have hcont : ContinuousOn (fun r => -ell μ P E y b r g) (Set.uIcc a ε) :=
      ((continuousOn_ell μ hE H.hP y b g).neg).mono (fun r hr => by
        rw [Set.uIcc_of_le ha.2.le] at hr; exact lt_of_lt_of_le ha.1 hr.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => ell μ P E y b r h)
      (f' := fun r => -ell μ P E y b r g) (fun r hr => by
        rw [Set.uIcc_of_le ha.2.le] at hr
        exact H.hW y b (h, g) hh r ⟨lt_of_lt_of_le ha.1 hr.1, lt_of_le_of_lt hr.2 hε.2⟩)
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
          refine (abs_ell_le μ hE hM H.hcolb ⟨lt_trans ha.1 hr.1, hr.2.trans hε.2.le⟩ y b g).trans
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
    ((tendsto_const_nhds.sub (H.hI y b (h, g) hh)).abs)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hε.1] with a ha
  exact hbound a ha

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- Joint continuity of the pairing: `ℓ_z(w_z) → ℓ_s(w)` when `z → s` and `w_z → w`. -/
theorem tendsto_ell (H : Hyp μ P hE T β C 𝒢 Λ) (y : X) (b : V) {s : ℝ} (hs : s ∈ Ioo 0 T)
    {l : Filter ℝ} (hl : l ≤ 𝓝 s) {w : ℝ → X →ᵇ V} {w₀ : X →ᵇ V} (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun z => ell μ P E y b z (w z)) l (𝓝 (ell μ P E y b s w₀)) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    H.hP.continuousOn
  have hM' : ∀ x, ‖P x‖ ≤ max M 0 := fun x => (hM x (mem_univ x)).trans (le_max_left _ _)
  have hev : ∀ᶠ z in l, z ∈ Ioo 0 T := hl (Ioo_mem_nhds hs.1 hs.2)
  have h1 : Tendsto (fun z => ell μ P E y b z w₀) l (𝓝 (ell μ P E y b s w₀)) :=
    ((continuousOn_ell μ hE H.hP y b w₀).continuousAt (Ioi_mem_nhds hs.1)).tendsto.mono_left hl
  have h2 : Tendsto (fun z => ell μ P E y b z (w z - w₀)) l (𝓝 0) := by
    have hpow : Tendsto (fun z : ℝ => z ^ (-β)) l (𝓝 (s ^ (-β))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl hs.1.ne')).tendsto).mono_left hl
    have hnorm : Tendsto (fun z => ‖w z - w₀‖) l (𝓝 0) := by
      have := (hw.sub_const w₀).norm
      simpa using this
    have hprod : Tendsto (fun z => max M 0 * ‖b‖ * ‖w z - w₀‖ * (C * z ^ (-β))) l (𝓝 0) := by
      have := ((hnorm.const_mul (max M 0 * ‖b‖)).mul (hpow.const_mul C))
      simpa [mul_assoc] using this
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [hev] with z hz
    rw [Real.norm_eq_abs]
    exact abs_ell_le μ hE hM' H.hcolb ⟨hz.1, hz.2.le⟩ y b _
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with z hz
  rw [ell_sub μ hE H.hP hz.1, add_sub_cancel]

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- **The energy is constant**: `s ↦ ⟨E_s(·, y) b, E_{t−s}(·, y′) b′⟩` has derivative zero. -/
theorem hasDerivAt_energy (H : Hyp μ P hE T β C 𝒢 Λ) (y y' : X) (b b' : V) {t : ℝ} (ht : t < T)
    {s : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun s => ell μ P E y b s (col hE (t - s) y' b')) 0 s := by
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht⟩
  have hts : t - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set k : ℝ → X →ᵇ V := fun z => col hE (t - z) y' b' with hkdef
  have hk : HasDerivAt k (Λ y' b' (t - s)) s := by
    have h1 := H.hstrong y' b' (t - s) hts
    have h2 := h1.scomp s ((hasDerivAt_id s).const_sub t)
    simpa [hkdef, Function.comp_def] using h2
  have hks : (k s, Λ y' b' (t - s)) ∈ 𝒢 := H.hmem y' b' (t - s) hts
  rw [hasDerivAt_iff_tendsto_slope]
  have hT1 := hasDerivAt_iff_tendsto_slope.mp (H.hW y b _ hks s hsT)
  have hT2 : Tendsto (fun z => ell μ P E y b z (slope k s z)) (𝓝[≠] s)
      (𝓝 (ell μ P E y b s (Λ y' b' (t - s)))) :=
    tendsto_ell μ H y b hsT nhdsWithin_le_nhds (hasDerivAt_iff_tendsto_slope.mp hk)
  have hsum := hT1.add hT2
  rw [neg_add_cancel] at hsum
  refine hsum.congr' ?_
  have hev : ∀ᶠ z in 𝓝[≠] s, 0 < z := nhdsWithin_le_nhds (Ioi_mem_nhds hs.1)
  filter_upwards [hev] with z hz
  simp only [slope, vsub_eq_sub]
  rw [ell_smul μ, ell_sub μ hE H.hP hz]
  ring

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- `ℓ_ε(E_{t−ε}(·, y′) b′) → P_y(b, E_t(y, y′) b′)` as `ε → 0⁺`. -/
theorem tendsto_ell_col (H : Hyp μ P hE T β C 𝒢 Λ) (y y' : X) (b b' : V) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    Tendsto (fun ε => ell μ P E y b ε (col hE (t - ε) y' b')) (𝓝[>] 0)
      (𝓝 (P y b (col hE t y' b' y))) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    H.hP.continuousOn
  have hM' : ∀ x, ‖P x‖ ≤ max M 0 := fun x => (hM x (mem_univ x)).trans (le_max_left _ _)
  have hβ := H.hβ
  -- continuity of the columns and of `L` of the columns at `t`
  have hcolc : Tendsto (fun ε => col hE (t - ε) y' b') (𝓝[>] 0) (𝓝 (col hE t y' b')) := by
    have h := (H.hstrong y' b' t ht).continuousAt.tendsto.comp
      (Continuous.tendsto' (f := fun ε : ℝ => t - ε) (continuous_const.sub continuous_id) 0 t (by simp))
    exact h.mono_left nhdsWithin_le_nhds
  have hLc : Tendsto (fun ε => Λ y' b' (t - ε)) (𝓝[>] 0) (𝓝 (Λ y' b' t)) := by
    have h := ((H.hLc y' b').continuousAt (Ioo_mem_nhds ht.1 ht.2)).tendsto.comp
      (Continuous.tendsto' (f := fun ε : ℝ => t - ε) (continuous_const.sub continuous_id) 0 t (by simp))
    exact h.mono_left nhdsWithin_le_nhds
  have hval : Tendsto (fun ε => P y b (col hE (t - ε) y' b' y)) (𝓝[>] 0)
      (𝓝 (P y b (col hE t y' b' y))) :=
    ((P y b).continuous.tendsto _).comp
      (((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _).comp hcolc)
  -- the error term
  have herr : Tendsto (fun ε => ell μ P E y b ε (col hE (t - ε) y' b') -
      P y b (col hE (t - ε) y' b' y)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ε : ℝ => ε ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hbd : Tendsto (fun ε => max M 0 * ‖b‖ * ‖Λ y' b' (t - ε)‖ * C *
        (ε ^ (1 - β) / (1 - β))) (𝓝[>] 0) (𝓝 0) := by
      have := ((hLc.norm.const_mul (max M 0 * ‖b‖)).mul_const C).mul (hpow.div_const (1 - β))
      simpa [mul_assoc] using this
    refine squeeze_zero_norm' ?_ hbd
    have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1
    filter_upwards [hev1] with ε hε
    rw [Real.norm_eq_abs]
    exact abs_ell_sub_le μ H hM' y b (H.hmem y' b' (t - ε) ⟨by linarith [hε.2], by linarith [hε.1, ht.2]⟩)
      ⟨hε.1, hε.2.trans ht.2⟩
  have h := herr.add hval
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  ring

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- **Symmetry of the kernel**: `P_y(b, E_t(y, y′) b′) = P_{y′}(b′, E_t(y′, y) b)`. -/
theorem symmetry (H : Hyp μ P hE T β C 𝒢 Λ) (y y' : X) (b b' : V) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    P y b (E t y y' b') = P y' b' (E t y' y b) := by
  set f : ℝ → ℝ := fun s => ell μ P E y b s (col hE (t - s) y' b') with hfdef
  -- `f` is constant on `(0, t)`
  have hconst : ∀ s₁ ∈ Ioo 0 t, ∀ s₂ ∈ Ioo 0 t, f s₁ = f s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have hd : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s := fun s hs =>
      hasDerivAt_energy μ H y y' b b' ht.2 hs
    wlog h12 : s₁ < s₂ generalizing s₁ s₂
    · rcases (not_lt.mp h12).eq_or_lt with h | h
      · rw [h]
      · exact (this s₂ hs₂ s₁ hs₁ h).symm
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) h12
      (fun s hs => (hd s ⟨lt_of_lt_of_le hs₁.1 hs.1, lt_of_le_of_lt hs.2 hs₂.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => hd s ⟨lt_trans hs₁.1 hs.1, lt_trans hs.2 hs₂.2⟩)
    have : f s₂ - f s₁ = 0 := by
      have hne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
      field_simp at hcd
      linarith
    linarith
  set c := f (t / 2)
  have hc : ∀ s ∈ Ioo 0 t, f s = c := fun s hs => hconst s hs (t / 2) ⟨by linarith [ht.1], by linarith [ht.1]⟩
  -- the limit at `0⁺`
  have hlim0 : Tendsto f (𝓝[>] 0) (𝓝 (P y b (col hE t y' b' y))) := tendsto_ell_col μ H y y' b b' ht
  -- the limit at `t⁻`, by the symmetry of `P`
  have hlimt : Tendsto (fun ε => f (t - ε)) (𝓝[>] 0) (𝓝 (P y' b' (col hE t y b y'))) := by
    have h := tendsto_ell_col μ H y' y b' b ht
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
    simp only [hfdef, ell, sub_sub_cancel]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [col_apply (by linarith [hε.2] : 0 < t - ε), col_apply hε.1]
    exact H.hPs x _ _
  have hc0 : Tendsto f (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds.congr'
    (by filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs; exact (hc s hs).symm)
  have hct : Tendsto (fun ε => f (t - ε)) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds.congr'
    (by filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
        exact (hc (t - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩).symm)
  have e1 := tendsto_nhds_unique hlim0 hc0
  have e2 := tendsto_nhds_unique hlimt hct
  rw [col_apply ht.1] at e1 e2
  rw [e1, e2]

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- The energy equals its limit at `0⁺`: for `0 < s < t < T`,
`⟨E_s(·, y) b, E_{t−s}(·, y′) b′⟩ = P_y(b, E_t(y, y′) b′)`. -/
theorem energy_eq (H : Hyp μ P hE T β C 𝒢 Λ) (y y' : X) (b b' : V) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {s : ℝ} (hs : s ∈ Ioo 0 t) :
    ell μ P E y b s (col hE (t - s) y' b') = P y b (E t y y' b') := by
  set f : ℝ → ℝ := fun s => ell μ P E y b s (col hE (t - s) y' b') with hfdef
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s := fun s hs =>
    hasDerivAt_energy μ H y y' b b' ht.2 hs
  have hconst : ∀ s₁ ∈ Ioo 0 t, f s₁ = f s := by
    intro s₁ hs₁
    have key : ∀ a ∈ Ioo 0 t, ∀ c ∈ Ioo 0 t, a < c → f a = f c := by
      intro a ha c hc hac
      obtain ⟨d, hd', hcd⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hac
        (fun r hr => (hd r ⟨lt_of_lt_of_le ha.1 hr.1, lt_of_le_of_lt hr.2 hc.2⟩).continuousAt.continuousWithinAt)
        (fun r hr => hd r ⟨lt_trans ha.1 hr.1, lt_trans hr.2 hc.2⟩)
      have hne : c - a ≠ 0 := sub_ne_zero.mpr hac.ne'
      field_simp at hcd
      linarith
    rcases lt_trichotomy s₁ s with h | h | h
    · exact key s₁ hs₁ s hs h
    · rw [h]
    · exact (key s hs s₁ hs₁ h).symm
  have hlim0 : Tendsto f (𝓝[>] 0) (𝓝 (P y b (col hE t y' b' y))) := tendsto_ell_col μ H y y' b b' ht
  have hc0 : Tendsto f (𝓝[>] 0) (𝓝 (f s)) := tendsto_const_nhds.congr'
    (by filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr; exact (hconst r hr).symm)
  have e := tendsto_nhds_unique hlim0 hc0
  rw [col_apply ht.1] at e
  exact e.symm

omit [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- **Semigroup law in pairing form**: for `s, t > 0` with `t + s < T`,
`P_y(b, E_{t+s}(y, y′) b′) = ∫ P_x(E_s(x, y) b, E_t(x, y′) b′) dμ(x)`. -/
theorem pairing_semigroup (H : Hyp μ P hE T β C 𝒢 Λ) (y y' : X) (b b' : V) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hts : t + s < T) :
    P y b (E (t + s) y y' b') = ∫ x, P x (E s x y b) (E t x y' b') ∂μ := by
  have h := energy_eq μ H y y' b b' ⟨by linarith, hts⟩ (s := s) ⟨hs, by linarith⟩
  rw [← h, ell]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [show t + s - s = t by ring, col_apply ht]

end Main

end HeatSymmetry

end IndexTheory
