/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarCoordSplit
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.ConservedMean
import RicciFlow.Bamler.Structure.FinalPoleSecondMoment

/-! # The far coordinate second moment over a pole Poincaré bound and a gradient energy bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7262–7276, steps (i)–(ii). The frozen target is
`WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement` (`WeakBckwdsDevNoExpansionFarCoordSplit`):
for rows with (i)–(v), slices of age `τᵢ = Tᵢ - tᵢ ∈ [1, 2]` and poles `x'ᵢ` with
`d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` and `yᵢ(x'ᵢ, Tᵢ) = 0`, eventually `∫ yᵢₐ(·, tᵢ)² dν'_{tᵢ} ≤ 5`, where
`ν' = ν_{x'ᵢ, Tᵢ}`.

**Route.** Instead of the energy identity with gradient monotonicity, use the sharp conjugate
Poincaré inequality at the pole `x'ᵢ` (Hein–Naber; Bamler I) and the heat reproduction
`∫ yₐ(·, t) dν'_t = yₐ(x', T)`. They give, at one slice,
`∫ yₐ(·, t)² dν'_t ≤ 2 (T - t) ∫ |∇yₐ|²(·, t) dν'_t + yₐ(x', T)²`. This is the same reduction
as `caloric_second_moment_le_final_pole_error` (`FinalPoleSecondMoment.lean`, `n = 4`, `T = 0`).
The children are:

* (SM-1) `WeakBckwdsDevFarCoordPolePoincareStatement`: that inequality for one closed source,
  any pole and any heat solution smooth on `[t, T]`. **Proved here**
  (`weakBckwdsDevFarCoordPolePoincare`).
* (SM-2) `WeakBckwdsDevFarCoordPoleGradEnergyStatement` (open): the gradient energy at the
  pole `x'ᵢ` is `≤ 1 + η` eventually, for every `η > 0` (inheritance of the Gram bound).

`weakBckwdsDevNoExpansionFarCoordSecondMoment_of_children`: (SM-1) and (SM-2) give the frozen
target with `2 τᵢ (1 + 1/4) ≤ 5`. Toward (SM-2), `integral_abs_le_pole_l2_gen` (proved) is
the general-`n`, general-`T` port of `integral_abs_le_final_pole_l2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

/-- **(SM-1) Pole Poincaré bound for a heat solution.** On a closed source whose kernel slab
`[kernelStart, T]` is regular, a heat solution `u` smooth on `[t, T]` (`kernelStart ≤ t < T`)
satisfies, at every pole `q`,
`∫ u(·, t)² dν_{q,T; t} ≤ 2 (T - t) ∫ |∇u|²(·, t) dν_{q,T; t} + u(q, T)²`.

*Why true.* Sharp conjugate Poincaré (`kernelEvolution_two_poincare`, Ricci flow on `(t, T)`)
bounds the variance; heat reproduction (`eq_kernelEvolution_of_heat_solution_on_subinterval`)
identifies the mean with `u(q, T)`. -/
def WeakBckwdsDevFarCoordPolePoincareStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (u : ℝ → X.data.M → ℝ) (t : ℝ),
    X.kernelStart ≤ t → t < X.time → Icc X.kernelStart X.time ⊆ X.domain.regular →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc t X.time ×ˢ univ) →
    (∀ s ∈ Icc t X.time, ∀ x, HasDerivWithinAt (fun r => u r x)
      (sliceLaplacian X.data.S.base.metric s (u s) x) (Icc t X.time) s) →
    ∀ q : X.data.M,
      ∫ z, u t z ^ 2 ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time q t) ≤
        2 * (X.time - t) * ∫ z, (X.data.S.base.metric t).inner z
            (gradientFun (X.data.S.base.metric t) (u t) z)
            (gradientFun (X.data.S.base.metric t) (u t) z)
          ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time q t) +
        u X.time q ^ 2

/-- **(SM-2) Gradient energy of the splitting coordinates at a far pole** (Bamler III,
lines 7262–7276, with `Prop_inheriting_bounds` l.2586 and `Prop_properties_splitting_map`
l.3824). For rows with (i)–(v), slices of age `τᵢ ∈ [1, 2]` and poles `x'ᵢ` with
`d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` eventually, for every `η > 0`, eventually
`∫ |∇yᵢₐ|²(·, tᵢ) dν_{x'ᵢ,Tᵢ; tᵢ} ≤ 1 + η` for every `a`.

*Why true.* Put `δᵢ = max εᵢ Dᵢ⁻¹ → 0`; `IsStrongSplittingMap.mono` moves the splitting band
inside the kernel slab. `gram_rpow_integral_le_on_epsilon_band` bounds the squared diagonal
Gram error at `(xᵢ, Tᵢ)` at the slice `tᵢ` by `9 √(18 δᵢ)`. The scalar curvature is
`≥ -n / (2 (Dᵢ - 2))` at `tᵢ` (`scalar_lower_bound_from_earlier_slice`); Nash entropy at
scale `τᵢ ≤ 2` is `≥ -Y - (n/2) log 2 - 1` (`pointedNashEntropy_two_scale`). The weighted
kernel comparison (`weighted_kernel_measure_comparison_bound`, `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`), the
exponential moment and Cauchy–Schwarz then give
`∫ ||∇yₐ|² - 1| dν' ≤ C(n, Y, R) √(9 √(18 δᵢ)) → 0`: this transfer is
`integral_abs_le_pole_l2_gen` below (proved; the general-`n`, general-`T` port of
`integral_abs_le_final_pole_l2`), with `ψ = |∇yₐ|² - 1`, `p = xᵢ`, `q = x'ᵢ`, `s = tᵢ`.

*Refute notes.* Static flat `ℝⁿ`, `yₐ = xₐ`: the energy is `1` at every pole. No `A`, no far
hypothesis and no `yᵢ(x'ᵢ, Tᵢ) = 0` enter. *Estimate.* 120–180 lines of row bookkeeping
(the δᵢ band, Gram `L²` error, scalar and entropy bounds; `WeakBckwdsDevPoleHEControlProof.lean`
and `IsStrongSplittingMap.caloric_second_moment_le_at_final_pole` have the set-up). -/
def WeakBckwdsDevFarCoordPoleGradEnergyStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ a : Fin (n - 2),
      ∫ z, ((X i).data.S.base.metric (t i)).inner z
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z)
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z)
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)) ≤
        1 + η

/-! ## (SM-1), proved -/

/-- **(SM-1), proved.** Poincaré and heat reproduction at the pole `q`. -/
theorem weakBckwdsDevFarCoordPolePoincare :
    WeakBckwdsDevFarCoordPolePoincareStatement.{u} E := by
  intro X u t hks htT hreg hsm hheat q
  set g := X.data.S.base.metric
  set μ := conjugateKernelMeasure g X.kernel X.time q t
  have hK := X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hks htT.le le_rfl q
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t) := contMDiffOn_univ.mp
    (hsm.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨le_rfl, htT.le⟩, mem_univ x⟩))
  have hSR : ∀ r ∈ Ioo t X.time, ∀ (x : X.data.M) (V : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (g r) x V V ≤ deriv (fun r => (g r).inner x V V) r := by
    intro r hr x V
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hflow ⟨hks.trans_lt hr.1, hr.2⟩⟩ x V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hp := (kernelEvolution_two_poincare hK hg hks htT le_rfl (u t) hφ hSR q).2
  have hmean : (∫ x, u t x ∂μ) = u X.time q := by
    have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval hks htT le_rfl
      (isHeatSolution_of_contMDiffOn g t X.time u hsm hheat) X.time ⟨htT.le, le_rfl⟩ q
    rw [hK.kernelEvolution_eq_integral hks htT.le le_rfl q (u t)] at hh
    exact hh.symm
  have hLp : MemLp (u t) 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.variance_eq_sub hLp] at hp
  change (∫ x, u t x ^ 2 ∂μ) - (∫ x, u t x ∂μ) ^ 2 ≤ _ at hp
  rw [hmean] at hp
  linarith

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement` over (SM-1) and (SM-2).** At
`η = 1/4`: `∫ yₐ(·, tᵢ)² dν' ≤ 2 τᵢ (1 + 1/4) + yₐ(x'ᵢ, Tᵢ)² ≤ 5`. -/
theorem weakBckwdsDevNoExpansionFarCoordSecondMoment_of_children
    (hpoinc : WeakBckwdsDevFarCoordPolePoincareStatement.{u} E)
    (hgrad : WeakBckwdsDevFarCoordPoleGradEnergyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht R x' hx'
  have hG := hgrad n hdim h2n Y X D ε y U ψ hrows t ht R x' (hx'.mono fun i hi => hi.1)
    (1 / 4) (by norm_num)
  filter_upwards [hG, hx', hrows.window_tendsto.eventually_ge_atTop 2] with i hGi hxi hDi a
  have h1 := (ht i).1
  have h2 := (ht i).2
  have h3 := hrows.kernel_start i
  have hsub : Icc (t i) (X i).time ⊆ Icc ((X i).time - D i) (X i).time :=
    Icc_subset_Icc (by linarith) le_rfl
  have hP := hpoinc (X i) (y i a) (t i) (by linarith) (by linarith) (hrows.regular i)
    ((hrows.smooth i a).mono (prod_mono hsub Subset.rfl))
    (fun s hs x => (hrows.heat i a s (hsub hs) x).mono hsub) (x' i)
  rw [hxi.2 a] at hP
  have hτ : 0 ≤ 2 * ((X i).time - t i) := by linarith
  have hm := mul_le_mul_of_nonneg_left (hGi a) hτ
  nlinarith

/-! ## A general-dimension, general-time `L²`-to-`L¹` pole transfer (toward (SM-2)) -/

section PoleTransfer

variable {E₁ H M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NeZero (Module.finrank ℝ E₁)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₁ H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance instPoleTransferMeas : MeasurableSpace M := borel M
private local instance instPoleTransferBorel : BorelSpace M := ⟨rfl⟩

/-- The comparison coefficient of `integral_abs_le_pole_l2_gen` in dimension `n`. -/
def poleL2TransferConstantGen (n : ℕ) (Y : ℝ) (D : ℝ≥0) : ℝ :=
  weightedKernelComparisonConstant n (1 / 4) 0 (-2) Y D 0 0 *
    Real.sqrt (Real.exp (((n : ℝ) + 2) / 2))

/-- **Pole transfer, general dimension and time.** For poles `p, q` with
`d_T(p, q) ≤ D`, a slice `s` of age `T - s ∈ [1, 2]` with `R(s) ≥ -1`, and
`𝒩_{p,T}(T - s) ≥ -Y`: `∫ |ψ| dν_{q,T; s} ≤ C(n, Y, D) (∫ ψ² dν_{p,T; s})^{1/2}`
(`Prop_inheriting_bounds` at `α₀ = 1/4`, `Prop_int_ealphaf`, Cauchy–Schwarz). The port of
`integral_abs_le_final_pole_l2` (`n = 4`, `T = 0`). -/
theorem integral_abs_le_pole_l2_gen (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s T : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (has : a ≤ s) (hs : T - s ∈ Icc (1 : ℝ) 2) (p q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s T p)
    (hD : (riemannianEDistOf (S.base.metric T) p q).toReal ≤ D)
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K T q s) ≤
      poleL2TransferConstantGen (Module.finrank ℝ E₁) Y D *
        Real.sqrt (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K T p s) := by
  let g := S.base.metric
  let ν := conjugateKernelMeasure g K T p s
  let μ := conjugateKernelMeasure g K T q s
  let f := kernelPotential g K s T p
  let w := fun x => Real.exp ((1 / 4 : ℝ) * f x)
  let C := weightedKernelComparisonConstant (Module.finrank ℝ E₁) (1 / 4) 0 (-2) Y D 0 0
  have hs0 : s < T := by linarith only [hs.1]
  have ha0 : a ≤ T := has.trans hs0.le
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl p
  have hC : 0 < C := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hf : Continuous f := (kernelPotential_contMDiff hK has hs0 le_rfl p).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : M) : 0 ≤ w x := Real.exp_nonneg _
  have hR' (x : M) : -2 / (T - s) ≤ metricScalarAt (g s) x := by
    have hτ : 0 < T - s := sub_pos.mpr hs0
    exact ((div_le_iff₀ hτ).mpr (by linarith only [hs.2] : (-2 : ℝ) ≤ -1 * (T - s))).trans
      (hR x)
  have hW : (riemannianWassersteinOne (g T)
      (conjugateKernelProbability g K hK ha0 le_rfl le_rfl p)
      (conjugateKernelProbability g K hK ha0 le_rfl le_rfl q)).toReal ≤
        D * Real.sqrt (T - s) := by
    simp only [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac]
    have hroot : (1 : ℝ) ≤ Real.sqrt (T - s) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [hs.1]
    exact hD.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hroot D.coe_nonneg)
  have hcomp := weighted_kernel_measure_comparison_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (-2) Y D 0 0 (by simp) S hS hK hg hflow hcarrier has hs0
    le_rfl le_rfl le_rfl le_rfl p q hR' (by simp) (by simp) hW (Or.inl hN)
  have hdom : μ ≤ ENNReal.ofReal C • ν.withDensity (fun x => ENNReal.ofReal (w x)) := by
    have hh := hcomp
    simp only [SolutionOn.family_metric, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      withDensity_const, one_smul] at hh
    convert! (postTransparency := .all) hh using 1
  let _ : IsFiniteMeasureOnCompacts ν := inferInstance
  have hiw : Integrable (fun x => |ψ x|) (ν.withDensity (fun x => ENNReal.ofReal (w x))) := by
    apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal (by simp)).mpr
    have hi : Integrable (fun x => |ψ x| * w x) ν := by
      convert! (postTransparency := .all)
        (hψ.abs.mul hw).integrable_of_hasCompactSupport (μ := ν)
          (HasCompactSupport.of_compactSpace _) using 1
    simpa only [ENNReal.toReal_ofReal (hw0 _)] using hi
  have hmeasure := integral_mono_measure hdom
    (Eventually.of_forall (fun x => abs_nonneg (ψ x)))
    (hiw.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal (by simp)] at hmeasure
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] at hmeasure
  have he : Continuous (fun x => Real.exp ((1 / 2 : ℝ) * f x)) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  have hcs := integral_sqrt_mul_sqrt_le (μ := ν)
    ((hψ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => sq_nonneg (ψ x)) (fun x => Real.exp_nonneg ((1 / 2 : ℝ) * f x))
  have hsqrt (x : M) : Real.sqrt (Real.exp ((1 / 2 : ℝ) * f x)) = w x := by
    apply (Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [Pi.pow_apply, Real.sqrt_sq_eq_abs, hsqrt] at hcs
  have hexp := integral_exp_kernelPotential_le S hS hflow hg hK has hs0 le_rfl p
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR
  have hexp3 : (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) ≤
      Real.exp (((Module.finrank ℝ E₁ : ℝ) + 2) / 2) := by
    apply hexp.trans
    apply Real.exp_le_exp.mpr
    linarith only [hs.2]
  have hcs3 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp3)
    (Real.sqrt_nonneg (∫ x, ψ x ^ 2 ∂ν)))
  have hcomm : (∫ x, w x * |ψ x| ∂ν) = ∫ x, |ψ x| * w x ∂ν := by
    congr 1
    funext x
    exact mul_comm _ _
  rw [hcomm] at hmeasure
  change (∫ x, |ψ x| ∂μ) ≤ _
  calc
    _ ≤ C * (∫ x, |ψ x| * w x ∂ν) := hmeasure
    _ ≤ C * (Real.sqrt (∫ x, ψ x ^ 2 ∂ν) *
        Real.sqrt (Real.exp (((Module.finrank ℝ E₁ : ℝ) + 2) / 2))) :=
      mul_le_mul_of_nonneg_left hcs3 hC.le
    _ = _ := by dsimp only [poleL2TransferConstantGen, C]; ring

end PoleTransfer

end RicciFlow.Bamler.Structure
