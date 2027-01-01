/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Poisson summation on `ℤⁿ`

For a continuous function `f : ℝⁿ → ℂ` such that the translates `f (· + v)`, `v ∈ ℤⁿ`,
have summable sup norms on every compact set, and such that the Fourier transform
`𝓕 f (ξ) = ∫_{ℝⁿ} e^{-2πi⟨x,ξ⟩} f(x) dx` is summable over `ℤⁿ`, Poisson summation holds:
`∑_{v ∈ ℤⁿ} f(v) = ∑_{w ∈ ℤⁿ} 𝓕 f (w)`.
This is the `n`-dimensional version of Mathlib's `Real.tsum_eq_tsum_fourier`, with the same
hypotheses. Proof: the periodization of `f` descends to a continuous function `G` on the torus
`ℝⁿ/ℤⁿ`; its Fourier coefficients are `𝓕 f (m)`; these are summable, so the Fourier series of
`G` converges to `G` everywhere (`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`);
evaluating at `0` gives the formula.
-/

noncomputable section

open scoped FourierTransform

open MeasureTheory Set

namespace RicciFlow.Analysis.PoissonSummationZn

/-- The integer lattice point `v ∈ ℤⁿ` as a vector of Euclidean space `ℝⁿ`. -/
abbrev latticePt {n : ℕ} (v : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (v i : ℝ)

/-- **The periodization descends to the torus.** Under the locally uniform summability
hypothesis `h_norm`, the periodization `P f (x) = ∑_{v ∈ ℤⁿ} f (x + v)` is continuous
(a locally uniformly convergent series of continuous functions) and `ℤⁿ`-periodic, so it is the
pull-back of a continuous function `G` on the torus `ℝⁿ / ℤⁿ = UnitAddTorus (Fin n)`. -/
theorem exists_torus_lift {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (h_norm : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun v : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addRight (latticePt v))).restrict K‖) :
    ∃ G : C(UnitAddTorus (Fin n), ℂ), ∀ x : Fin n → ℝ,
      G (fun i => (x i : UnitAddCircle)) = ∑' v : Fin n → ℤ, f (WithLp.toLp 2 x + latticePt v) := by
  set q : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun x i => (x i : UnitAddCircle) with hq_def
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap (f := fun _ => ((↑) : ℝ → UnitAddCircle))
      fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have hS := ContinuousMap.summable_of_locally_summable_norm h_norm
  set P : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' v : Fin n → ℤ, f.comp (ContinuousMap.addRight (latticePt v)) with hP
  have hPx : ∀ x, P x = ∑' v : Fin n → ℤ, f (x + latticePt v) := by
    intro x
    rw [hP, ← ContinuousMap.tsum_apply hS]
    rfl
  set F : (Fin n → ℝ) → ℂ := fun x => P (WithLp.toLp 2 x) with hF
  have hFc : Continuous F := P.continuous.comp (PiLp.continuous_toLp 2 _)
  have hper : ∀ x (w : Fin n → ℤ), F (x + fun i => (w i : ℝ)) = F x := by
    intro x w
    simp only [hF, hPx]
    refine Eq.trans ?_ ((Equiv.addLeft w).tsum_eq (fun v => f (WithLp.toLp 2 x + latticePt v)))
    refine tsum_congr fun v => ?_
    congr 1
    ext i
    simp [latticePt]
    ring
  have hfib : ∀ x y, q x = q y → F x = F y := by
    intro x y hxy
    have : ∀ i, ∃ k : ℤ, y i = x i + k := by
      intro i
      have h := congrFun hxy i
      simp only [hq_def] at h
      have h0 : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, h, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h0
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using this
    have : y = x + fun i => (k i : ℝ) := funext hk
    rw [this, hper]
  let G0 : UnitAddTorus (Fin n) → ℂ := fun y => F (Function.surjInv hq.surjective y)
  have hG0 : ∀ x, G0 (q x) = F x := fun x =>
    hfib _ _ (Function.surjInv_eq hq.surjective (q x))
  have hGc : Continuous G0 := by
    rw [← hq.continuous_comp_iff]
    have : G0 ∘ q = F := funext hG0
    rw [this]; exact hFc
  refine ⟨⟨G0, hGc⟩, fun x => ?_⟩
  change G0 (q x) = _
  rw [hG0]
  exact hPx _

/-- **Fourier coefficients of the periodization** (the key analytic step).
If `G` on the torus pulls back to the periodization of `f`, then its `m`-th Fourier coefficient
`∫_{[0,1]ⁿ} e^{-2πi⟨m,x⟩} G(x) dx` equals the Fourier transform
`𝓕 f (m) = ∫_{ℝⁿ} e^{-2πi⟨x,m⟩} f(x) dx` at the lattice point `m`. Proof sketch: swap the sum
and the integral over the unit cube (allowed by `h_norm` on the closed cube), translate each
term, and reassemble the integral over `ℝⁿ` from the cube's `ℤⁿ`-translates. -/
theorem mFourierCoeff_eq_fourier {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (h_norm : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun v : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addRight (latticePt v))).restrict K‖)
    (G : UnitAddTorus (Fin n) → ℂ)
    (hG : ∀ x : Fin n → ℝ,
      G (fun i => (x i : UnitAddCircle)) = ∑' v : Fin n → ℤ, f (WithLp.toLp 2 x + latticePt v))
    (m : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff G m = 𝓕 (⇑f) (latticePt m) := by
  -- notation
  set g : (Fin n → ℝ) → ℂ := fun x => f (WithLp.toLp 2 x) with hg_def
  set ch : (Fin n → ℝ) → ℂ := fun x => UnitAddTorus.mFourier (-m) (fun i => (x i : UnitAddCircle))
    with hch_def
  set lv : (Fin n → ℤ) → (Fin n → ℝ) := fun v i => (v i : ℝ) with hlv_def
  set S : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1} with hS_def
  set T : (Fin n → ℤ) → Set (Fin n → ℝ) := fun v => {y | ∀ i, y i - v i ∈ Ioc (0 : ℝ) 1}
    with hT_def
  have hg_add : ∀ x v, g (x + lv v) = f (WithLp.toLp 2 x + latticePt v) := fun x v => rfl
  have hch_per : ∀ x v, ch (x + lv v) = ch x := by
    intro x v
    simp only [hch_def, hlv_def, Pi.add_apply]
    congr 1
    funext i
    rw [AddCircle.coe_add]
    have : (((v i : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨v i, by simp⟩
    rw [this, add_zero]
  have hch_norm : ∀ x, ‖ch x‖ ≤ 1 := by
    intro x
    have := (UnitAddTorus.mFourier (-m)).norm_coe_le_norm (fun i => (x i : UnitAddCircle))
    rwa [UnitAddTorus.mFourier_norm] at this
  have hch_cont : Continuous ch := by
    refine (UnitAddTorus.mFourier (-m)).continuous.comp ?_
    exact continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  have hg_cont : Continuous g := f.continuous.comp (PiLp.continuous_toLp 2 _)
  have hg_int : Integrable g := by
    let gC : C(Fin n → ℝ, ℂ) := ⟨g, hg_cont⟩
    let K0 : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)) :=
      ⟨WithLp.toLp 2 '' Icc (0 : Fin n → ℝ) 1,
        isCompact_Icc.image (PiLp.continuous_toLp 2 _)⟩
    let s : (Fin n → ℤ) → TopologicalSpace.Compacts (Fin n → ℝ) :=
      fun v => ⟨Icc (lv v) (lv v + 1), isCompact_Icc⟩
    have hvol : ∀ v, volume.real (s v : Set (Fin n → ℝ)) = 1 := by
      intro v
      simp [s, Measure.real, Real.volume_Icc_pi]
    have hbd : ∀ v, ‖gC.restrict (s v)‖ ≤
        ‖(f.comp (ContinuousMap.addRight (latticePt v))).restrict K0‖ := by
      intro v
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ⟨x, hx⟩ => ?_
      have hx' : x - lv v ∈ Icc (0 : Fin n → ℝ) 1 := by
        obtain ⟨h1, h2⟩ := hx
        exact ⟨sub_nonneg.mpr h1, by
          intro i; have := h2 i; simp only [Pi.add_apply, Pi.one_apply] at this
          simp only [Pi.sub_apply, Pi.one_apply]; linarith⟩
      have := ((f.comp (ContinuousMap.addRight (latticePt v))).restrict K0).norm_coe_le_norm
        ⟨WithLp.toLp 2 (x - lv v), ⟨_, hx', rfl⟩⟩
      convert this using 2
      simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_addRight, gC, ContinuousMap.coe_mk, hg_def, latticePt]
      congr 1
      ext i
      simp [lv]
    refine integrable_of_summable_norm_restrict (f := gC) (s := s) ?_ ?_
    · simp only [hvol, mul_one]
      exact (h_norm K0).of_nonneg_of_le (fun _ => norm_nonneg _) hbd
    · refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, ?_⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [lv]; push_cast; linarith [Int.ceil_lt_add_one (x i)]
      · simp only [lv, Pi.add_apply, Pi.one_apply]; push_cast; linarith [Int.le_ceil (x i)]
  have hh_int : Integrable (fun y => ch y * g y) := by
    refine hg_int.norm.mono' (hch_cont.mul hg_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hch_norm y)
  have hS_meas : MeasurableSet S := by
    simp only [hS_def, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
  have hT_meas : ∀ v, MeasurableSet (T v) := by
    intro v
    simp only [hT_def, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ioc.preimage ((measurable_pi_apply i).sub_const _)
  have hT_disj : Pairwise (Function.onFun Disjoint T) := by
    have key : ∀ (y : Fin n → ℝ) (v : Fin n → ℤ), y ∈ T v → ∀ i, v i = ⌈y i⌉ - 1 := by
      intro y v hy i
      obtain ⟨h1, h2⟩ := hy i
      have : ⌈y i⌉ = v i + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      omega
    intro v w hvw
    refine Set.disjoint_left.mpr fun y hv hw => hvw ?_
    funext i
    rw [key y v hv i, key y w hw i]
  have hT_cover : (⋃ v, T v) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (x i), Int.le_ceil (x i)]
  have hT_pre : ∀ v, (fun x => x + lv v) ⁻¹' (T v) = S := by
    intro v
    ext x
    simp [hT_def, hS_def, lv]
  have h_swap : ∑' v, ∫ x in S, ch x * g (x + lv v) = ∫ x in S, ∑' v, ch x * g (x + lv v) := by
    have hcube : S ⊆ Icc (0 : Fin n → ℝ) 1 := fun x hx =>
      ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
    have hSfin : volume S < ⊤ :=
      (measure_mono hcube).trans_lt (isCompact_Icc.measure_lt_top)
    let K0 : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)) :=
      ⟨WithLp.toLp 2 '' Icc (0 : Fin n → ℝ) 1,
        isCompact_Icc.image (PiLp.continuous_toLp 2 _)⟩
    refine integral_tsum_of_summable_integral_norm (fun v => ?_) ?_
    · have := (hh_int.comp_add_right (lv v)).integrableOn (s := S)
      simpa only [hch_per, IntegrableOn] using this
    · refine Summable.of_nonneg_of_le (fun v => integral_nonneg fun _ => norm_nonneg _)
        (fun v => ?_) (((h_norm K0).mul_right (volume.real S)))
      refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hSfin
        fun x hx => ?_)
      rw [norm_norm, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hch_norm x)).trans ?_
      exact ((f.comp (ContinuousMap.addRight (latticePt v))).restrict K0).norm_coe_le_norm
        (⟨WithLp.toLp 2 x, ⟨x, hcube hx, rfl⟩⟩ : (K0 : Set (EuclideanSpace ℝ (Fin n))))
  have h_last : ∫ y, ch y * g y = 𝓕 (⇑f) (latticePt m) := by
    rw [Real.fourier_eq, ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hch_def, hg_def, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Pi.neg_apply,
      PiLp.inner_apply, latticePt, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  calc UnitAddTorus.mFourierCoeff G m
      = ∫ x in S, ch x * ∑' v, g (x + lv v) := by
        rw [UnitAddTorus.mFourierCoeff_eq_integral G m 0]
        simp only [Pi.zero_apply, zero_add, smul_eq_mul, hG]
        rfl
    _ = ∑' v, ∫ x in S, ch x * g (x + lv v) := by
        rw [h_swap]; simp_rw [tsum_mul_left]
    _ = ∑' v, ∫ x in S, ch (x + lv v) * g (x + lv v) := by
        simp_rw [hch_per]
    _ = ∑' v, ∫ y in T v, ch y * g y := by
        refine tsum_congr fun v => ?_
        rw [← hT_pre v]
        exact (measurePreserving_add_right volume (lv v)).setIntegral_preimage_emb
          (measurableEmbedding_addRight (lv v)) (fun y => ch y * g y) (T v)
    _ = ∫ y, ch y * g y := by
        rw [← integral_iUnion hT_meas hT_disj hh_int.integrableOn, hT_cover, Measure.restrict_univ]
    _ = 𝓕 (⇑f) (latticePt m) := h_last

/-- **Poisson summation on `ℤⁿ`.** For `f : C(ℝⁿ, ℂ)`, with `ℝⁿ` the Euclidean space
`EuclideanSpace ℝ (Fin n)` and `𝓕` the unitary Fourier transform with kernel `e^{-2πi⟨x,ξ⟩}`:
`h_norm` (locally uniform summability of the integer translates) makes the periodization a
continuous function on the torus with Fourier coefficients `𝓕 f (m)`, and `h_sum` (summability
of `𝓕 f` on `ℤⁿ`) makes its Fourier series converge pointwise; then
`∑_{v ∈ ℤⁿ} f(v) = ∑_{w ∈ ℤⁿ} 𝓕 f (w)`. -/
theorem tsum_eq_tsum_fourier {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (h_norm : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun v : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addRight (WithLp.toLp 2 fun i => (v i : ℝ)))).restrict K‖)
    (h_sum : Summable fun w : Fin n → ℤ => 𝓕 (⇑f) (WithLp.toLp 2 fun i => (w i : ℝ))) :
    ∑' v : Fin n → ℤ, f (WithLp.toLp 2 fun i => (v i : ℝ)) =
      ∑' w : Fin n → ℤ, 𝓕 (⇑f) (WithLp.toLp 2 fun i => (w i : ℝ)) := by
  obtain ⟨G, hG⟩ := exists_torus_lift f h_norm
  have hc : ∀ m, UnitAddTorus.mFourierCoeff G m = 𝓕 (⇑f) (latticePt m) :=
    mFourierCoeff_eq_fourier f h_norm G hG
  have hs : Summable (UnitAddTorus.mFourierCoeff G) := by
    have : UnitAddTorus.mFourierCoeff G = fun w => 𝓕 (⇑f) (latticePt w) := funext hc
    rw [this]; exact h_sum
  have h0 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs 0
  have hG0 : G 0 = ∑' v : Fin n → ℤ, f (latticePt v) := by
    have := hG 0
    simp only [WithLp.toLp_zero, zero_add] at this
    exact this
  rw [← hG0, ← h0.tsum_eq]
  refine tsum_congr fun w => ?_
  rw [hc]
  simp [UnitAddTorus.mFourier]

end RicciFlow.Analysis.PoissonSummationZn
