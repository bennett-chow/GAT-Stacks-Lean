import IndexTheory.Analysis.GraphDuhamel
import IndexTheory.Analysis.VolterraKernelSeries

/-!
# Kernel operators on bounded continuous sections

Glue between continuous kernels on a compact space and the operator form of `GraphDuhamel`:

* `GraphDuhamel.Hyp.tendsto_of_weak`: the strong initial condition `Q_τ g → g` (sup norm) follows from
  the `y`-side identity and a weak initial condition tested against a separating family;
* `KernelBCF.kOp`: the bounded bilinear map `(k, g) ↦ (x ↦ ∫ k(x, z) g(z) dμ(z))`, with the row bound;
* `KernelBCF.kOp_mem`: if all columns `x ↦ (k(x, z)v, kL(x, z)v)` lie in a closed graph, so does
  `(k g, kL g)` (Hille over `z`);
* `KernelBCF.opHat`: the operator family `τ ↦ kOp (kernelHat K τ)`, its norm continuity, row bounds and
  its strong derivative from a pointwise one.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace GraphDuhamel

section Weak

variable {𝔅 : Type*} [NormedAddCommGroup 𝔅] [NormedSpace ℝ 𝔅] [CompleteSpace 𝔅]
  {𝒢 : Submodule ℝ (𝔅 × 𝔅)} {𝒬 ℛ ℛ' : ℝ → 𝔅 →L[ℝ] 𝔅} {𝒬L : ℝ → 𝔅 → 𝔅} {T A β : ℝ}

/-- **The strong initial condition from the weak one.** For `(g, w) ∈ 𝒢` the `y`-side identity makes
`τ ↦ Q_τ g` Cauchy as `τ → 0⁺`; a weak initial condition against a separating family of functionals
identifies the limit as `g`. -/
theorem Hyp.tendsto_of_weak (H : Hyp 𝒢 𝒬 ℛ ℛ' 𝒬L T A β) {p : 𝔅 × 𝔅} (hp : p ∈ 𝒢)
    {B' : ℝ} (hR'p : ∀ τ ∈ Ioo 0 T, ‖ℛ' τ p.1‖ ≤ B' * τ ^ (-β))
    {Λ : Set (𝔅 →L[ℝ] ℝ)} (hsep : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (hweak : ∀ ℓ ∈ Λ, Tendsto (fun τ => ℓ (𝒬 τ p.1)) (𝓝[>] 0) (𝓝 (ℓ p.1))) :
    Tendsto (fun τ => 𝒬 τ p.1) (𝓝[>] 0) (𝓝 p.1) := by
  set f' : ℝ → 𝔅 := fun τ => -𝒬 τ p.2 + ℛ' τ p.1 with hf'
  have hT := H.hT
  set τ₁ := T / 2 with hτ₁
  have hτ₁0 : 0 < τ₁ := by positivity
  have hτ₁T : τ₁ < T := by linarith
  set B := A * ‖p.2‖ + B' with hBdef
  have hB : ∀ τ ∈ Ioo 0 T, ‖f' τ‖ ≤ B * τ ^ (-β) := by
    intro τ hτ
    have h1 := ((𝒬 τ).le_opNorm p.2).trans
      (mul_le_mul_of_nonneg_right (H.hQb τ hτ) (norm_nonneg _))
    have h2 := hR'p τ hτ
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [hBdef]
    ring
  have hf'c : ContinuousOn f' (Ioo 0 T) :=
    (H.hQc.clm_apply continuousOn_const).neg.add (H.hR'c.clm_apply continuousOn_const)
  have hint : IntervalIntegrable f' volume 0 τ₁ := by
    have hb : IntervalIntegrable (fun r : ℝ => B * r ^ (-β)) volume 0 τ₁ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [H.hβ])).const_mul B
    refine hb.mono_fun' ?_ ?_
    · rw [uIoc_of_le hτ₁0.le]
      exact (hf'c.mono fun r hr => ⟨hr.1, hr.2.trans_lt hτ₁T⟩).aestronglyMeasurable
        measurableSet_Ioc
    · rw [uIoc_of_le hτ₁0.le]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
      exact hB r ⟨hr.1, hr.2.trans_lt hτ₁T⟩
  have hftc : ∀ a ∈ Ioo 0 τ₁, 𝒬 a p.1 = 𝒬 τ₁ p.1 - ∫ r in a..τ₁, f' r := by
    intro a ha
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => 𝒬 τ p.1) (f' := f')
      (fun r hr => by
        rw [uIcc_of_le ha.2.le] at hr
        exact H.hy r ⟨ha.1.trans_le hr.1, hr.2.trans_lt hτ₁T⟩ p hp)
      (hint.mono_set (by
        rw [uIcc_of_le ha.2.le, uIcc_of_le hτ₁0.le]
        exact Icc_subset_Icc ha.1.le le_rfl))
    rw [h]
    abel
  have hIcc : IntegrableOn f' (uIcc 0 τ₁) volume := by
    rw [uIcc_of_le hτ₁0.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₁0.le).mp hint)
  have hprim : ContinuousOn (fun a => ∫ r in a..τ₁, f' r) (uIcc 0 τ₁) :=
    intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hmem : uIcc 0 τ₁ ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hτ₁0) (fun r hr => by
      rw [uIcc_of_le hτ₁0.le]; exact ⟨hr.1.le, hr.2.le⟩)
  have hlim1 : Tendsto (fun a => ∫ r in a..τ₁, f' r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..τ₁, f' r)) :=
    ((hprim 0 left_mem_uIcc).tendsto).mono_left (nhdsWithin_le_of_mem hmem)
  set L := 𝒬 τ₁ p.1 - ∫ r in (0 : ℝ)..τ₁, f' r with hLdef
  have hlim : Tendsto (fun τ => 𝒬 τ p.1) (𝓝[>] 0) (𝓝 L) := by
    refine (tendsto_const_nhds.sub hlim1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hτ₁0] with a ha
    exact (hftc a ha).symm
  have hL : L = p.1 := by
    refine sub_eq_zero.mp (hsep _ fun ℓ hℓ => ?_)
    have h1 : Tendsto (fun τ => ℓ (𝒬 τ p.1)) (𝓝[>] 0) (𝓝 (ℓ L)) :=
      (ℓ.continuous.tendsto L).comp hlim
    rw [map_sub, tendsto_nhds_unique h1 (hweak ℓ hℓ), sub_self]
  rw [hL] at hlim
  exact hlim

/-- **Strong derivatives from pointwise ones.** If a separating family of continuous linear maps
`ev_i` sees the derivative `F′` of `F` on `(0, T)` and `F′` is continuous there, then `F′` is the
strong derivative of `F`. -/
theorem hasDerivAt_of_eval {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ι : Type*} (ev : ι → 𝔅 →L[ℝ] W) (hsep : ∀ v, (∀ i, ev i v = 0) → v = 0) {F F' : ℝ → 𝔅}
    {T : ℝ} (hF' : ContinuousOn F' (Ioo 0 T))
    (hd : ∀ i, ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => ev i (F τ)) (ev i (F' τ)) τ) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioo 0 T) : HasDerivAt F (F' τ₀) τ₀ := by
  set σ := τ₀ / 2 with hσ
  have hσ0 : 0 < σ := by linarith [hτ₀.1]
  have hsub : ∀ τ ∈ Ioo 0 T, uIcc σ τ ⊆ Ioo 0 T := fun τ hτ r hr => by
    rcases le_total σ τ with h | h
    · rw [uIcc_of_le h] at hr
      exact ⟨hσ0.trans_le hr.1, hr.2.trans_lt hτ.2⟩
    · rw [uIcc_of_ge h] at hr
      exact ⟨hτ.1.trans_le hr.1, hr.2.trans_lt (by linarith [hτ₀.2])⟩
  have hrep : ∀ τ ∈ Ioo 0 T, F τ = F σ + ∫ ρ in σ..τ, F' ρ := by
    intro τ hτ
    have hint : IntervalIntegrable F' volume σ τ := (hF'.mono (hsub τ hτ)).intervalIntegrable
    refine sub_eq_zero.mp (hsep _ fun i => ?_)
    rw [map_sub, map_add, ← (ev i).intervalIntegral_comp_comm hint]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => ev i (F τ))
      (f' := fun τ => ev i (F' τ)) (fun r hr => hd i r (hsub τ hτ hr))
      (((ev i).continuous.comp_continuousOn (hF'.mono (hsub τ hτ))).intervalIntegrable)
    rw [hftc]
    abel
  have hint0 : IntervalIntegrable F' volume σ τ₀ := (hF'.mono (hsub τ₀ hτ₀)).intervalIntegrable
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint0
    (hF'.stronglyMeasurableAtFilter isOpen_Ioo τ₀ hτ₀)
    (hF'.continuousAt (Ioo_mem_nhds hτ₀.1 hτ₀.2))).const_add (F σ)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ hτ
  exact hrep τ hτ

end Weak

end GraphDuhamel

namespace KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

section Slice

variable {W : Type*} [NormedAddCommGroup W]

/-- The slice `x ↦ G(x, z)` of a continuous function on `X × X`. -/
def slice (G : X × X → W) (hG : Continuous G) (z : X) : X →ᵇ W :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => G (x, z),
    hG.comp (continuous_id.prodMk continuous_const)⟩

theorem slice_apply' {G : X × X → W} {hG : Continuous G} (z x : X) :
    slice G hG z x = G (x, z) := rfl

/-- The slices depend continuously on `z` in the sup norm (tube lemma). -/
theorem continuous_slice (G : X × X → W) (hG : Continuous G) : Continuous (slice G hG) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hP : ∀ x ∈ (univ : Set X), ∀ᶠ q : X × X in 𝓝 (z₀, x),
      dist (G (q.2, q.1)) (G (q.2, z₀)) < ε / 2 := by
    intro x _
    have hf : ContinuousAt (fun q : X × X => G (q.2, q.1)) (z₀, x) :=
      (hG.comp continuous_swap).continuousAt
    have hg : ContinuousAt (fun q : X × X => G (q.2, z₀)) (z₀, x) :=
      (hG.comp (continuous_snd.prodMk continuous_const)).continuousAt
    have h1 := Metric.tendsto_nhds.mp hf (ε / 4) (by linarith)
    have h2 := Metric.tendsto_nhds.mp hg (ε / 4) (by linarith)
    filter_upwards [h1, h2] with q hq1 hq2
    calc dist (G (q.2, q.1)) (G (q.2, z₀))
        ≤ dist (G (q.2, q.1)) (G (x, z₀)) + dist (G (q.2, z₀)) (G (x, z₀)) :=
          dist_triangle_right _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hq1 hq2
      _ = ε / 2 := by ring
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun z x => dist (G (x, z)) (G (x, z₀)) < ε / 2) hP] with z hz
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by linarith)).mpr fun x => ?_)
    (by linarith : ε / 2 < ε)
  exact (hz x (mem_univ _)).le

end Slice

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [T2Space X] [CompleteSpace V] in
theorem integrable_of_continuous' {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => hM x (mem_univ x))

/-- The column `x ↦ k(x, z) v` of a bounded continuous kernel. -/
def kcol (k : X × X →ᵇ (V →L[ℝ] V)) (z : X) (v : V) : X →ᵇ V :=
  slice (fun q => k q v) (k.continuous.clm_apply continuous_const) z

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace V] in
theorem kcol_apply (k : X × X →ᵇ (V →L[ℝ] V)) (z : X) (v : V) (x : X) :
    kcol k z v x = k (x, z) v := rfl

/-- The function `x ↦ ∫ k(x, z) g(z) dμ(z)`. -/
def kFun (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) : X →ᵇ V :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => ∫ z, k (x, z) (g z) ∂μ, by
    have h : Continuous (Function.uncurry fun x z => k (x, z) (g z)) :=
      k.continuous.clm_apply (g.continuous.comp continuous_snd)
    have := continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
    simpa only [Measure.restrict_univ] using this⟩

omit [CompleteSpace V] in
theorem kFun_apply (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) (x : X) :
    kFun μ k g x = ∫ z, k (x, z) (g z) ∂μ := rfl

omit [T2Space X] [CompleteSpace V] in
theorem integrable_kernel_apply (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) (x : X) :
    Integrable (fun z => k (x, z) (g z)) μ :=
  integrable_of_continuous' μ ((k.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
    g.continuous)

omit [CompleteSpace V] in
theorem norm_kFun_le (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) :
    ‖kFun μ k g‖ ≤ μ.real univ * ‖k‖ * ‖g‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [kFun_apply]
  refine (norm_integral_le_of_norm_le_const (C := ‖k‖ * ‖g‖)
    (Eventually.of_forall fun z => ?_)).trans
    (le_of_eq (by ring))
  exact ((k (x, z)).le_opNorm _).trans (mul_le_mul (k.norm_coe_le_norm _) (g.norm_coe_le_norm _)
    (norm_nonneg _) (by positivity))

/-- The kernel operator, bilinear and bounded in `(k, g)`. -/
def kOp : (X × X →ᵇ (V →L[ℝ] V)) →L[ℝ] (X →ᵇ V) →L[ℝ] (X →ᵇ V) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (kFun μ (V := V))
      (fun (k₁ k₂ : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) => BoundedContinuousFunction.ext fun x => by
        change ∫ z, (k₁ + k₂) (x, z) (g z) ∂μ =
          (∫ z, k₁ (x, z) (g z) ∂μ) + ∫ z, k₂ (x, z) (g z) ∂μ
        rw [← integral_add (integrable_kernel_apply μ k₁ g x) (integrable_kernel_apply μ k₂ g x)]
        rfl)
      (fun (c : ℝ) (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) => BoundedContinuousFunction.ext fun x => by
        change ∫ z, (c • k) (x, z) (g z) ∂μ = c • ∫ z, k (x, z) (g z) ∂μ
        rw [← MeasureTheory.integral_smul]
        rfl)
      (fun (k : X × X →ᵇ (V →L[ℝ] V)) (g₁ g₂ : X →ᵇ V) => BoundedContinuousFunction.ext fun x => by
        change ∫ z, k (x, z) ((g₁ + g₂) z) ∂μ =
          (∫ z, k (x, z) (g₁ z) ∂μ) + ∫ z, k (x, z) (g₂ z) ∂μ
        rw [← integral_add (integrable_kernel_apply μ k g₁ x) (integrable_kernel_apply μ k g₂ x)]
        exact integral_congr_ae (Eventually.of_forall fun z => map_add (k (x, z)) (g₁ z) (g₂ z)))
      (fun (c : ℝ) (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) => BoundedContinuousFunction.ext fun x => by
        change ∫ z, k (x, z) ((c • g) z) ∂μ = c • ∫ z, k (x, z) (g z) ∂μ
        rw [← MeasureTheory.integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun z => map_smul (k (x, z)) c (g z))))
    (μ.real univ) (fun k g => norm_kFun_le μ k g)

omit [CompleteSpace V] in
theorem kOp_apply (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) (x : X) :
    kOp μ k g x = ∫ z, k (x, z) (g z) ∂μ := rfl

omit [CompleteSpace V] in
/-- The row bound: `sup_x ∫ ‖k(x, z)‖ dμ(z) ≤ B` gives `‖kOp k‖ ≤ B`. -/
theorem norm_kOp_le_of_row (k : X × X →ᵇ (V →L[ℝ] V)) {B : ℝ} (hB0 : 0 ≤ B)
    (hrow : ∀ x, ∫ z, ‖k (x, z)‖ ∂μ ≤ B) : ‖kOp μ k‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun g => ?_
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hB0 (norm_nonneg g))).mpr fun x => ?_
  rw [kOp_apply]
  have hi : Integrable (fun z => ‖k (x, z)‖ * ‖g‖) μ :=
    (integrable_of_continuous' μ
      (k.continuous.comp (continuous_const.prodMk continuous_id)).norm).mul_const _
  refine (MeasureTheory.norm_integral_le_of_norm_le hi (Eventually.of_forall fun z => ?_)).trans ?_
  · exact ((k (x, z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _))
  · rw [MeasureTheory.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hrow x) (norm_nonneg _)

/-- `k g = ∫ (column of k at z applied to g(z)) dμ(z)` in `X →ᵇ V`. -/
theorem kOp_eq_integral (k : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) :
    kOp μ k g = ∫ z, kcol k z (g z) ∂μ := by
  have hc : Continuous fun z => kcol k z (g z) :=
    continuous_slice (fun q => k q (g q.2)) (k.continuous.clm_apply (g.continuous.comp continuous_snd))
  refine BoundedContinuousFunction.ext fun x => ?_
  rw [kOp_apply, ← BoundedContinuousFunction.evalCLM_apply ℝ x,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_of_continuous' μ hc)]
  rfl

/-- **Hille over `z`.** If every column pair `(k(·, z)v, kL(·, z)v)` lies in a closed graph `𝒢`, so does
`(k g, kL g)`. -/
theorem kOp_mem (𝒢 : Submodule ℝ ((X →ᵇ V) × (X →ᵇ V))) (hG : IsClosed (𝒢 : Set ((X →ᵇ V) × (X →ᵇ V))))
    (k kL : X × X →ᵇ (V →L[ℝ] V)) (hcol : ∀ z v, (kcol k z v, kcol kL z v) ∈ 𝒢) (g : X →ᵇ V) :
    (kOp μ k g, kOp μ kL g) ∈ 𝒢 := by
  have hc : ∀ k' : X × X →ᵇ (V →L[ℝ] V), Continuous fun z => kcol k' z (g z) := fun k' =>
    continuous_slice (fun q => k' q (g q.2))
      (k'.continuous.clm_apply (g.continuous.comp continuous_snd))
  rw [kOp_eq_integral, kOp_eq_integral]
  exact GraphDuhamel.integral_prod_mem 𝒢 hG (integrable_of_continuous' μ (hc k))
    (integrable_of_continuous' μ (hc kL)) (Eventually.of_forall fun z => hcol z (g z))

section Comp

variable [TopologicalSpace.MetrizableSpace X] [FiniteDimensional ℝ V]

omit [CompleteSpace V] in
/-- **Operator composition is kernel composition**: `k₁ (k₂ g) = (k₁ ∘ k₂) g` (Fubini). -/
theorem kOp_kcomp (k₁ k₂ : X × X →ᵇ (V →L[ℝ] V)) (g : X →ᵇ V) :
    kOp μ k₁ (kOp μ k₂ g) = kOp μ (Volterra.kcomp μ V k₁ k₂) g := by
  refine BoundedContinuousFunction.ext fun x => ?_
  rw [kOp_apply, kOp_apply]
  have hF : Continuous fun q : X × X => k₁ (x, q.1) (k₂ (q.1, q.2) (g q.2)) :=
    (k₁.continuous.comp (continuous_const.prodMk continuous_fst)).clm_apply
      (k₂.continuous.clm_apply (g.continuous.comp continuous_snd))
  have hFi : Integrable (fun q : X × X => k₁ (x, q.1) (k₂ (q.1, q.2) (g q.2))) (μ.prod μ) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact Integrable.mono' (integrable_const M) hF.aestronglyMeasurable
      (Eventually.of_forall fun q => hM q (mem_univ q))
  have h1 : ∀ z, k₁ (x, z) (kOp μ k₂ g z) = ∫ w, k₁ (x, z) (k₂ (z, w) (g w)) ∂μ := by
    intro z
    rw [kOp_apply]
    exact ((k₁ (x, z)).integral_comp_comm (integrable_of_continuous' μ
      ((k₂.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply g.continuous))).symm
  have h2 : ∀ w, Volterra.kcomp μ V k₁ k₂ (x, w) (g w) =
      ∫ z, k₁ (x, z) (k₂ (z, w) (g w)) ∂μ := by
    intro w
    have hint : Integrable (fun z => (ContinuousLinearMap.compL ℝ V V V) (k₁ (x, z)) (k₂ (z, w)))
        μ := integrable_of_continuous' μ
      ((k₁.continuous.comp (continuous_const.prodMk continuous_id)).clm_comp
        (k₂.continuous.comp (continuous_id.prodMk continuous_const)))
    rw [Volterra.kernelComp_apply, ContinuousLinearMap.integral_apply hint]
    rfl
  simp_rw [h1, h2]
  exact integral_integral_swap hFi

omit [CompleteSpace V] in
/-- A uniform bound `‖(k₁ ∘ k₂)(x, w)‖ ≤ M` on the composed kernel bounds `‖k₁ (k₂ g)‖`. -/
theorem norm_kOp_kOp_le (k₁ k₂ : X × X →ᵇ (V →L[ℝ] V)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x w, ‖Volterra.kcomp μ V k₁ k₂ (x, w)‖ ≤ M) (g : X →ᵇ V) :
    ‖kOp μ k₁ (kOp μ k₂ g)‖ ≤ μ.real univ * M * ‖g‖ := by
  rw [kOp_kcomp]
  have hrow : ‖kOp μ (Volterra.kcomp μ V k₁ k₂)‖ ≤ μ.real univ * M := by
    refine norm_kOp_le_of_row μ _ (mul_nonneg measureReal_nonneg hM0) fun x => ?_
    calc ∫ w, ‖Volterra.kcomp μ V k₁ k₂ (x, w)‖ ∂μ ≤ ∫ _w, M ∂μ :=
          integral_mono (integrable_of_continuous' μ
            ((Volterra.kcomp μ V k₁ k₂).continuous.comp
              (continuous_const.prodMk continuous_id)).norm) (integrable_const M) fun w => hM x w
      _ = μ.real univ * M := by rw [MeasureTheory.integral_const, smul_eq_mul]
  exact ((kOp μ (Volterra.kcomp μ V k₁ k₂)).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right hrow (norm_nonneg _))

end Comp

section Hat

variable {K : ℝ → X → X → (V →L[ℝ] V)}

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace V] in
/-- `kernelHat` is continuous at positive times (tube lemma). -/
theorem continuousAt_kernelHat
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {t₀ : ℝ}
    (hpos : 0 < t₀) : ContinuousAt (Volterra.kernelHat K hK) t₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hP : ∀ p ∈ (univ : Set (X × X)), ∀ᶠ z : ℝ × (X × X) in 𝓝 (t₀, p),
      dist (K z.1 z.2.1 z.2.2) (K t₀ z.2.1 z.2.2) < ε / 2 := by
    intro p _
    have hf : ContinuousAt (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (t₀, p) :=
      hK.continuousAt (prod_mem_nhds (Ioi_mem_nhds hpos) univ_mem)
    have hg : ContinuousAt (fun q : ℝ × X × X => K t₀ q.2.1 q.2.2) (t₀, p) :=
      (hf.comp (f := fun q : ℝ × X × X => (t₀, q.2))
        (continuousAt_const.prodMk continuousAt_snd)).congr (Eventually.of_forall fun _ => rfl)
    have h1 := Metric.tendsto_nhds.mp hf (ε / 4) (by linarith)
    have h2 := Metric.tendsto_nhds.mp hg (ε / 4) (by linarith)
    filter_upwards [h1, h2] with z hz1 hz2
    calc dist (K z.1 z.2.1 z.2.2) (K t₀ z.2.1 z.2.2)
        ≤ dist (K z.1 z.2.1 z.2.2) (K t₀ p.1 p.2) + dist (K t₀ z.2.1 z.2.2) (K t₀ p.1 p.2) :=
          dist_triangle_right _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hz1 hz2
      _ = ε / 2 := by ring
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t (p : X × X) => dist (K t p.1 p.2) (K t₀ p.1 p.2) < ε / 2) hP, Ioi_mem_nhds hpos]
    with t ht htpos
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by linarith)).mpr fun p => ?_)
    (by linarith : ε / 2 < ε)
  rw [Volterra.kernelHat_apply htpos, Volterra.kernelHat_apply hpos]
  exact (ht p (mem_univ _)).le

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace V] in
theorem continuousOn_kernelHat
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (Volterra.kernelHat K hK) (Ioi 0) := fun _ ht =>
  (continuousAt_kernelHat hK ht).continuousWithinAt

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace V] in
theorem hasDerivAt_eval_kernelHat {K' : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hK' : ContinuousOn (fun q : ℝ × X × X => K' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {T : ℝ}
    (hd : ∀ τ ∈ Ioo 0 T, ∀ x z, HasDerivAt (fun τ => K τ x z) (K' τ x z) τ) (p : X × X)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 T) :
    HasDerivAt (fun τ => BoundedContinuousFunction.evalCLM ℝ p (Volterra.kernelHat K hK τ))
      (BoundedContinuousFunction.evalCLM ℝ p (Volterra.kernelHat K' hK' τ₀)) τ₀ := by
  rw [BoundedContinuousFunction.evalCLM_apply, Volterra.kernelHat_apply hτ₀.1]
  refine (hd τ₀ hτ₀ p.1 p.2).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hτ₀.1] with τ hτ
  rw [BoundedContinuousFunction.evalCLM_apply, Volterra.kernelHat_apply hτ]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- **Strong derivative of `kernelHat`** from a pointwise derivative with a continuous derivative. -/
theorem hasDerivAt_kernelHat {K' : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hK' : ContinuousOn (fun q : ℝ × X × X => K' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {T : ℝ}
    (hd : ∀ τ ∈ Ioo 0 T, ∀ x z, HasDerivAt (fun τ => K τ x z) (K' τ x z) τ) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioo 0 T) :
    HasDerivAt (Volterra.kernelHat K hK) (Volterra.kernelHat K' hK' τ₀) τ₀ :=
  GraphDuhamel.hasDerivAt_of_eval (𝔅 := X × X →ᵇ (V →L[ℝ] V)) (W := V →L[ℝ] V)
    (fun p => BoundedContinuousFunction.evalCLM ℝ p)
    (fun _ hv => BoundedContinuousFunction.ext fun p => hv p)
    ((continuousOn_kernelHat hK').mono fun _ (h : _ ∈ Ioo (0 : ℝ) T) => h.1)
    (fun p _ hτ => hasDerivAt_eval_kernelHat hK hK' hd p hτ) hτ₀

/-- The operator family `τ ↦ kOp (kernelHat K τ)`. -/
def opHat (K : ℝ → X → X → (V →L[ℝ] V))
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) (τ : ℝ) :
    (X →ᵇ V) →L[ℝ] (X →ᵇ V) :=
  kOp μ (Volterra.kernelHat K hK τ)

omit [CompleteSpace V] in
theorem opHat_apply (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {τ : ℝ} (hτ : 0 < τ) (g : X →ᵇ V) (x : X) :
    opHat μ K hK τ g x = ∫ z, K τ x z (g z) ∂μ := by
  rw [opHat, kOp_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Volterra.kernelHat_apply hτ]

omit [CompleteSpace V] in
theorem continuousOn_opHat
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (opHat μ K hK) (Ioi 0) :=
  (kOp μ).continuous.comp_continuousOn (continuousOn_kernelHat hK)

omit [CompleteSpace V] in
/-- Row bounds give operator bounds. -/
theorem norm_opHat_le (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {T A β : ℝ} (hA : 0 ≤ A) (hrow : ∀ τ ∈ Ioc 0 T, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β)) :
    ∀ τ ∈ Ioo 0 T, ‖opHat μ K hK τ‖ ≤ A * τ ^ (-β) := by
  intro τ hτ
  refine norm_kOp_le_of_row μ _ (mul_nonneg hA (Real.rpow_nonneg hτ.1.le _)) fun x => ?_
  refine le_of_eq_of_le ?_ (hrow τ ⟨hτ.1, hτ.2.le⟩ x)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Volterra.kernelHat_apply hτ.1]

/-- **Strong derivative of the operator family**, applied to a fixed section. -/
theorem hasDerivAt_opHat_apply {K' : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hK' : ContinuousOn (fun q : ℝ × X × X => K' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {T : ℝ}
    (hd : ∀ τ ∈ Ioo 0 T, ∀ x z, HasDerivAt (fun τ => K τ x z) (K' τ x z) τ) (g : X →ᵇ V)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 T) :
    HasDerivAt (fun τ => opHat μ K hK τ g) (opHat μ K' hK' τ₀ g) τ₀ := by
  have hk : HasDerivAt (𝕜 := ℝ) (F := X × X →ᵇ (V →L[ℝ] V)) (Volterra.kernelHat K hK)
      (Volterra.kernelHat K' hK' τ₀) τ₀ := hasDerivAt_kernelHat hK hK' hd hτ₀
  have h := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := X × X →ᵇ (V →L[ℝ] V))
    (E := (X →ᵇ V) →L[ℝ] (X →ᵇ V)) τ₀ (kOp (V := V) μ).hasFDerivAt hk
  exact (((ContinuousLinearMap.apply ℝ (X →ᵇ V) g).hasFDerivAt).comp_hasDerivAt τ₀ h)

end Hat

end KernelBCF

end IndexTheory
