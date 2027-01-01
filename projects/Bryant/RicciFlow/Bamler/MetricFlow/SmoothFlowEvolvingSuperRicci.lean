/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingPhi

/-!
# The `Φ`-gradient estimate of an evolving super Ricci flow, conditional on heat-kernel existence

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
first assertion (the tuple (3.11) is a metric flow), on a compact time slab `[a, b]`. The flow
is an evolving super Ricci flow `∂_t g ≥ -2 Ric` on a compact connected boundaryless manifold.

This file proves the `Φ`-gradient estimate of [7, Theorem 4.1] for the evolving conjugate
heat-kernel measures (`phiGradientEstimate_evolving_of_superRicciFlow`). The metric flow is
assembled from it in `SmoothFlowEvolvingSmooth` (`evolvingMetricFlowOfSuperRicciFlow`). The
estimate is the Lipschitz form of journal Definition 3.1(6) only up to the passage between
gradient and Lipschitz forms already carried out in `restrictedGaussianLaw_of_phiGradientEstimate`.

Hypotheses of the estimate, separated honestly:
- **Heat-kernel existence (unproved contract).** `K` satisfies `IsEvolvingHeatKernel g a b K`.
- **The flow.** `IsSuperRicciFlowOn g (Ioo a b)` and the smoothness hypothesis
  `hdiff : MetricFamilyTimeDifferentiableOn g (Ioo a b)`.
- **Regularity contract.** `hcont : MetricFamilyGradientNormContinuousOn g a b`: continuity of
  `|∇V_r|²_{g_{s+r}}` on the closed slab for jointly smooth `V`.

For a smooth flow (`MetricFamilySmoothOn` on the closed slab) both `hdiff` and `hcont` are derived
in `SmoothFlowEvolvingSmooth`.

Everything else is proved:
- the Bochner inequality and the super Ricci flow sign;
- the time derivative of `|∇W|²_{g_t}`, including the inverse-metric term;
- the transformed heat equation;
- the drift maximum principle;
- smoothing of Lipschitz data, the approximation limit, and the gradient/Lipschitz conversions.

The `H_n`-concentration, PDE-correspondence and natural-topology assertions of Theorem 3.36 are
not addressed.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
  (abs_mvfderiv_le_of_eventually_riemannian_distance_bound)
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

attribute [local instance] borelOf

/-- **The estimate for smooth data along a super Ricci flow.** Under the heat-kernel contract,
the super Ricci flow inequality, time differentiability of the metric and the gradient-norm
continuity contract, smooth data with `|dh(v)| ≤ A |v|_{g_s}` evolve, after time `D`, to
`Φ⁻¹(U(D))` that is `(D + A⁻²)^{-1/2}`-Lipschitz for `d_{g_{s+D}}`. -/
theorem abs_quantile_sub_le_of_smooth_evolving (hK : IsEvolvingHeatKernel g a b K)
    (hsrf : IsSuperRicciFlowOn g (Ioo a b)) (hdiff : MetricFamilyTimeDifferentiableOn g (Ioo a b))
    (hcont : MetricFamilyGradientNormContinuousOn g a b) {s : ℝ} (hs : s ∈ Ico a b) {D : ℝ}
    (hD : 0 < D) (hDb : D ≤ b - s) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {A : ℝ}
    (hA : 0 < A)
    (hb : ∀ x (v : TangentSpace I x), |mvfderiv I h x v| ≤ A * Real.sqrt ((g s).inner x v v))
    (x y : M) :
    |gaussianQuantileReal (evolvingPhiEvolution g K s h D x) -
        gaussianQuantileReal (evolvingPhiEvolution g K s h D y)| ≤
      (Real.sqrt (D + (A ^ 2)⁻¹))⁻¹ * (riemannianEDistOf (I := I) (g (s + D)) x y).toReal := by
  set c : ℝ := (A ^ 2)⁻¹ with hc_def
  have hc : 0 < c := by positivity
  set W := evolvingPhiCoordinate g K s h c with hWdef
  set g' : ℝ → SmoothRiemannianMetric I M := fun r => g (s + r) with hg'
  have hsub : Ioo 0 D ⊆ Icc 0 (b - s) := fun r hr => ⟨hr.1.le, by linarith [hr.2]⟩
  have hw : ∀ r ∈ Ioo 0 D, ContMDiff I 𝓘(ℝ, ℝ) ∞ (W r) :=
    fun r hr => contMDiff_evolvingPhiCoordinate hK hs hh c (hsub hr)
  have hint (r : ℝ) (hr : r ∈ Ioo 0 D) : r ∈ Ioo 0 (b - s) := ⟨hr.1, by linarith [hr.2]⟩
  have hmemJ (r : ℝ) (hr : r ∈ Ioo 0 D) : s + r ∈ Ioo a b :=
    ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
  -- the metric derivative and its pairing with `∇W`
  set Q : ℝ → M → ℝ := fun r z => (deriv (fun u => (g u).inner z) (s + r))
    (gradFun (I := I) (g (s + r)) (W r) z) (gradFun (I := I) (g (s + r)) (W r) z) with hQdef
  have hgd (r : ℝ) (hr : r ∈ Ioo 0 D) (z : M) :
      HasDerivAt (fun r' => (g' r').inner z) (deriv (fun u => (g u).inner z) (s + r)) r := by
    have h1 : HasDerivAt (fun u => (g u).inner z)
        (deriv (fun u => (g u).inner z) (s + r)) (s + r) :=
      DifferentiableAt.hasDerivAt (𝕜 := ℝ)
        (F := TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
        (hdiff (s + r) (hmemJ r hr) z)
    have := HasDerivAt.scomp (F := TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
      r h1 ((hasDerivAt_id' r).const_add s)
    rw [one_smul] at this
    exact this
  have hΨt : ∀ r ∈ Ioo 0 D, ∀ z, HasDerivAt (fun r' => normGradSqFun (I := I) (g' r') (W r') z)
      (2 * mvfderiv I (fun y => deriv (fun r' => W r' y) r) z
        (gradFun (I := I) (g' r) (W r) z) - Q r z) r := fun r hr z =>
    hasDerivAt_normGradSqFun_evolving (hgd r hr z)
      ((contMDiffOn_evolvingPhiCoordinate hK hs hh hc).mono (prod_mono hsub subset_rfl)) hr
  have hQ : ∀ r ∈ Ioo 0 D, ∀ z, -2 * ricciTensor (I := I) (g' r) z
      (gradFun (I := I) (g' r) (W r) z) (gradFun (I := I) (g' r) (W r) z) ≤ Q r z := by
    intro r hr z
    set v := gradFun (I := I) (g (s + r)) (W r) z
    have hA' : HasDerivAt (fun u => (g u).inner z)
        (deriv (fun u => (g u).inner z) (s + r)) (s + r) :=
      DifferentiableAt.hasDerivAt (𝕜 := ℝ)
        (F := TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
        (hdiff (s + r) (hmemJ r hr) z)
    have hq : HasDerivAt (fun u => (g u).inner z v v)
        ((deriv (fun u => (g u).inner z) (s + r)) v v) (s + r) := by
      have := (hA'.clm_apply (hasDerivAt_const (s + r) v)).clm_apply
        (hasDerivAt_const (s + r) v)
      simpa using this
    exact hsrf.neg_two_ricci_le_of_hasDerivAt (Ioo_mem_nhds (hmemJ r hr).1 (hmemJ r hr).2) z v hq
  -- continuity of `|∇W|²` on the closed slab, from the gradient-norm contract
  have hΨc : ContinuousOn (fun p : ℝ × M => normGradSqFun (I := I) (g' p.1) (W p.1) p.2)
      (Icc 0 D ×ˢ univ) := by
    have hUc := (contMDiffOn_evolvingPhiEvolution hK hs hh).continuousOn
    have hNc := hcont s hs (evolvingPhiEvolution g K s h)
      (contMDiffOn_evolvingPhiEvolution hK hs hh)
    have hmem (p : ℝ × M) (hp : p ∈ Icc 0 (b - s) ×ˢ (univ : Set M)) :
        evolvingPhiEvolution g K s h p.1 p.2 ∈ Ioo (0 : ℝ) 1 :=
      evolvingPhiEvolution_mem_Ioo hK hs.1 hp.1.1 (by linarith [hp.1.2]) hh.continuous p.2
    have hform : ∀ p ∈ Icc 0 (b - s) ×ˢ (univ : Set M),
        (p.1 + c) * quantileSlope (gaussianQuantileReal (evolvingPhiEvolution g K s h p.1 p.2)) ^ 2
          * normGradSqFun (I := I) (g (s + p.1)) (evolvingPhiEvolution g K s h p.1) p.2 =
        normGradSqFun (I := I) (g' p.1) (W p.1) p.2 := by
      intro p hp
      have hsm := contMDiff_evolvingPhiEvolution hK hs hh hp.1
      have hWfun : W p.1 = fun z =>
          Real.sqrt (p.1 + c) * gaussianQuantileReal (evolvingPhiEvolution g K s h p.1 z) := rfl
      change _ = normGradSqFun (I := I) (g (s + p.1)) (W p.1) p.2
      rw [hWfun, normGradSqFun_const_mul_quantile (g (s + p.1)) _
        ((hsm p.2).mdifferentiableAt (by simp)) (hmem p hp), Real.sq_sqrt (by linarith [hp.1.1])]
    have hq : ContinuousOn
        (fun p : ℝ × M => gaussianQuantileReal (evolvingPhiEvolution g K s h p.1 p.2))
        (Icc 0 (b - s) ×ˢ univ) :=
      continuousOn_gaussianQuantileReal.comp hUc fun p hp => hmem p hp
    have hall : ContinuousOn (fun p : ℝ × M => normGradSqFun (I := I) (g' p.1) (W p.1) p.2)
        (Icc 0 (b - s) ×ˢ univ) := by
      refine ContinuousOn.congr ?_ fun p hp => (hform p hp).symm
      exact ((continuous_fst.add continuous_const).continuousOn.mul
        ((contDiff_quantileSlope.continuous.comp_continuousOn hq).pow 2)).mul hNc
    exact hall.mono (prod_mono (Icc_subset_Icc le_rfl hDb) subset_rfl)
  -- the initial bound
  have hW0 : W 0 = fun z => Real.sqrt c * h z := by
    funext z
    simp only [hWdef, evolvingPhiCoordinate, evolvingPhiEvolution_zero, zero_add,
      gaussianQuantileReal_gaussianProfile]
  have hΨ0 : ∀ z, normGradSqFun (I := I) (g' 0) (W 0) z ≤ 1 := by
    intro z
    change normGradSqFun (I := I) (g (s + 0)) (W 0) z ≤ 1
    rw [add_zero, hW0, normGradSqFun_const_mul (g s) _ ((hh z).mdifferentiableAt (by simp)),
      Real.sq_sqrt hc.le]
    have := normGradSqFun_le_sq_of_bound (g s) hA.le z (hb z)
    calc c * normGradSqFun (I := I) (g s) h z ≤ c * A ^ 2 :=
          mul_le_mul_of_nonneg_left this hc.le
      _ = 1 := by rw [hc_def]; field_simp
  have hweq : ∀ r (hr : r ∈ Ioo 0 D), ∀ z, deriv (fun r' => W r' z) r =
      ΔG (I := I) (g' r) ⟨W r, hw r hr⟩ z -
        (2 * (r + c))⁻¹ * (W r z * (normGradSqFun (I := I) (g' r) (W r) z - 1)) :=
    fun r hr z => deriv_evolvingPhiCoordinate hK hs hh hc (hint r hr) (hw r hr) z
  have hcore := normGradSqFun_le_one_of_phiEvolution_evolving g' hc (w := W)
    (wdot := fun r y => deriv (fun r' => W r' y) r) (Q := Q) hw hweq hΨt hQ hΨc hΨ0
  -- the gradient bound at time `D` and the Lipschitz bound for `d_{g_{s+D}}`
  have hgrad : GradientBound (g (s + D)) (W D) ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one]
    exact gradientBound_of_normGradSqFun_le (g (s + D)) zero_le_one fun z => by
      rw [one_pow]; exact hcore D ⟨hD.le, le_rfl⟩ z
  have hWD := contMDiff_evolvingPhiCoordinate hK hs hh c ⟨hD.le, hDb⟩
  have hLip := abs_sub_le_mul_riemannianEDistOf (g (s + D)) (hWD.of_le (by simp)) hgrad x y
  rw [NNReal.coe_one, one_mul] at hLip
  have hpos : 0 < Real.sqrt (D + c) := Real.sqrt_pos.mpr (by linarith)
  simp only [evolvingPhiCoordinate, ← mul_sub, abs_mul, abs_of_pos hpos] at hLip
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact hLip

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- At positive times the evolution of continuous data is smooth in space, from the contract
field `smoothPositiveTimeData`. -/
theorem contMDiff_evolvingPhiEvolution_of_continuous (hK : IsEvolvingHeatKernel g a b K)
    {s : ℝ} (hs : s ∈ Ico a b) {f : M → ℝ} (hf : Continuous f) {r : ℝ}
    (hr : r ∈ Ioc 0 (b - s)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (evolvingPhiEvolution g K s f r) := by
  have hsm := hK.smoothPositiveTimeData s hs (fun y => gaussianProfile (f y))
    (continuous_gaussianProfile.comp hf)
  have hmem : s + r ∈ Ioc s b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  intro x
  have hj := hsm (s + r, x) ⟨hmem, mem_univ _⟩
  have hin : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun y : M => (s + r, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hc := (hj.comp x (hin x).contMDiffWithinAt
    (fun y _ => (⟨hmem, mem_univ _⟩ : (s + r, y) ∈ Ioc s b ×ˢ (univ : Set M)))).contMDiffAt
    univ_mem
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact integral_timeKernel_eq_kernelEvolution hK hs.1 (by linarith [hr.1]) hmem.2 _ y

/-- **The `Φ`-gradient estimate along a super Ricci flow, conditional on heat-kernel existence and
one regularity contract.** For the evolving conjugate heat-kernel measures of a kernel satisfying
the heat-kernel contract on `[a, b]`, under the super Ricci flow inequality and time
differentiability of the metric on `(a, b)`, and given the gradient-norm continuity contract,
the estimate holds on `[a, b]`. -/
theorem phiGradientEstimate_evolving_of_superRicciFlow (hK : IsEvolvingHeatKernel g a b K)
    (hsrf : IsSuperRicciFlowOn g (Ioo a b)) (hdiff : MetricFamilyTimeDifferentiableOn g (Ioo a b))
    (hcont : MetricFamilyGradientNormContinuousOn g a b) :
    PhiGradientEstimate g (timeKernel (sliceVolume g) K) (Icc a b) := by
  intro s hs t ht hst T hT f hf
  have := borelSpace_borelOf M
  have hsI : s ∈ Ico a b := ⟨hs.1, hst.trans_le ht.2⟩
  set D := t - s with hDdef
  have hD : 0 < D := sub_pos.mpr hst
  have hDb : D ≤ b - s := by rw [hDdef]; linarith [ht.2]
  have hst' : s + D = t := by rw [hDdef]; ring
  set L : ℝ := (((NNReal.sqrt T)⁻¹ : ℝ≥0) : ℝ) with hLdef
  have hL : 0 < L := by
    rw [hLdef]
    exact_mod_cast inv_pos.mpr (NNReal.sqrt_pos.mpr hT)
  have hLT : (L ^ 2)⁻¹ = (T : ℝ) := by
    rw [hLdef, NNReal.coe_inv, Real.coe_sqrt, inv_pow, Real.sq_sqrt T.coe_nonneg, inv_inv]
  have hfL : LipschitzWith (NNReal.sqrt T)⁻¹ (f ∘ (RiemannianSlice.ofManifold (g s)).symm) :=
    fun x y => hf x y
  have hfc : Continuous f := hfL.continuous
  set U : M → ℝ := evolvingPhiEvolution g K s f D with hUdef
  have hUmem (x : M) : U x ∈ Ioo (0 : ℝ) 1 :=
    evolvingPhiEvolution_mem_Ioo hK hs.1 hD.le (by linarith) hfc x
  -- smooth approximations in the metric `g_s`
  have happrox (k : ℕ) :=
    DifferentialGeometry.Geometry.exists_contMDiff_approximation_of_lipschitz_hasCompactSupport
      (g s) hf (HasCompactSupport.of_compactSpace f) isOpen_univ (subset_univ _)
      (Nat.one_div_pos_of_nat (n := k))
  choose h hhs _hcs _hsub hclose hhb using happrox
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hε
  have hεpos (k : ℕ) : 0 < ε k := Nat.one_div_pos_of_nat
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set A : ℕ → ℝ := fun k => L + ε k with hA
  have hApos (k : ℕ) : 0 < A k := add_pos hL (hεpos k)
  have hk (k : ℕ) (x y : M) :
      |gaussianQuantileReal (evolvingPhiEvolution g K s (h k) D x) -
          gaussianQuantileReal (evolvingPhiEvolution g K s (h k) D y)| ≤
        (Real.sqrt (D + (A k ^ 2)⁻¹))⁻¹ * (riemannianEDistOf (I := I) (g t) x y).toReal := by
    rw [← hst']
    exact abs_quantile_sub_le_of_smooth_evolving hK hsrf hdiff hcont hsI hD hDb (hhs k)
      (hApos k) (fun x v => hhb k x v) x y
  -- passage to the limit
  have hUk (x : M) :
      Tendsto (fun k => evolvingPhiEvolution g K s (h k) D x) atTop (𝓝 (U x)) := by
    have hbound (k : ℕ) :
        |evolvingPhiEvolution g K s (h k) D x - U x| ≤ gaussianSlope * ε k :=
      abs_evolvingPhiEvolution_sub_le hK hs.1 hD.le (by linarith) hfc (hhs k).continuous
        (fun y => (hclose k y).le) x
    have hlim : Tendsto (fun k => (gaussianSlope : ℝ) * ε k) atTop (𝓝 0) := by
      simpa using hεlim.const_mul (gaussianSlope : ℝ)
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (hbound k)) hlim)
  have hqk (x : M) :
      Tendsto (fun k => gaussianQuantileReal (evolvingPhiEvolution g K s (h k) D x))
        atTop (𝓝 (gaussianQuantileReal (U x))) :=
    ((continuousOn_gaussianQuantileReal (U x) (hUmem x)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hUk x, Eventually.of_forall fun k =>
        evolvingPhiEvolution_mem_Ioo hK hs.1 hD.le (by linarith) (hhs k).continuous x⟩))
  have hconst : Tendsto (fun k => (Real.sqrt (D + (A k ^ 2)⁻¹))⁻¹) atTop
      (𝓝 (Real.sqrt (D + T))⁻¹) := by
    have hA_lim : Tendsto A atTop (𝓝 L) := by simpa using hεlim.const_add L
    have h1 : Tendsto (fun k => D + (A k ^ 2)⁻¹) atTop (𝓝 (D + (L ^ 2)⁻¹)) :=
      ((hA_lim.pow 2).inv₀ (pow_ne_zero 2 hL.ne')).const_add D
    rw [hLT] at h1
    exact (Real.continuous_sqrt.tendsto _ |>.comp h1).inv₀
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hLip (x y : M) : |gaussianQuantileReal (U x) - gaussianQuantileReal (U y)| ≤
      (Real.sqrt (D + T))⁻¹ * (riemannianEDistOf (I := I) (g t) x y).toReal :=
    le_of_tendsto_of_tendsto' (((hqk x).sub (hqk y)).abs)
      (hconst.mul_const _) fun k => hk k x y
  -- the conclusion at time `t`
  have hwsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun z => gaussianQuantileReal (U z) :=
    contMDiff_gaussianQuantileReal_comp
      (contMDiff_evolvingPhiEvolution_of_continuous hK hsI hfc ⟨hD, hDb⟩) hUmem
  refine ⟨fun x => gaussianQuantileReal (U x), hwsm.of_le (by simp), ?_, fun x => ?_⟩
  · intro x v
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => gaussianQuantileReal (U z)) x :=
      (hwsm x).mdifferentiableAt (by simp)
    have := abs_mvfderiv_le_of_eventually_riemannian_distance_bound (g t)
      (fun z => gaussianQuantileReal (U z)) x _ hmd (Eventually.of_forall fun z => hLip z x) v
    have hcoe : (((NNReal.sqrt (Real.toNNReal (t - s) + T))⁻¹ : ℝ≥0) : ℝ) =
        (Real.sqrt (D + T))⁻¹ := by
      rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_add, Real.coe_toNNReal _ hD.le]
    rw [hcoe]
    exact this
  · change ∫ y, gaussianProfile (f y) ∂timeKernel (sliceVolume g) K s t x =
      gaussianProfile (gaussianQuantileReal (U x))
    rw [gaussianProfile_gaussianQuantileReal (hUmem x), hUdef, evolvingPhiEvolution, hst']

end Bamler.SmoothFlow

end
