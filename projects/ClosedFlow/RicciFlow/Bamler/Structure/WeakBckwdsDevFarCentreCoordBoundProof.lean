/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCentreEarlyChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarSliceGradBoundProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof
import RicciFlow.Analysis.Manifold.RiemannianLocalLipGradProof

/-! # (CB-y): the splitting coordinates are bounded at the centres of the far points (J592)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7262–7276 (line 7272); `Prop_inheriting_bounds` (l.2586).

Target: J581's `WeakBckwdsDevFarCentreCoordBoundStatement`
(`WeakBckwdsDevFarCentreEarlyChartProof.lean`). Route, with the pole at the centre `z`:

* (CBy-1) `weakBckwdsDevSliceGradBound_of_baseMoment`: (lip-G) with the concentration
  hypothesis at `x'` replaced by a base-moment bound `∫ d_{tᵢ}(w, ·) dν_{xᵢ,Tᵢ; tᵢ} ≤ D₀` at
  the point `w` itself (the proof of J579's `weakBckwdsDevFarSliceGradBound` used the
  concentration only to produce this bound).
* (CBy-2) `weakBckwdsDevFarCentreGoodPoint`: the proved second moment
  `∫ Σⱼ yⱼ(tᵢ)² dν_{x'ᵢ; tᵢ} ≤ 5 (n - 2)`, Chebyshev, and the centre mass ball
  `weakBckwdsDevCentre_mass_ball` give `w ∈ B_{tᵢ}(z, r₀)` with `|yⱼ(tᵢ, w)| ≤ K(n)`.
* (CBy-3) the glue: on `B_{tᵢ}(z, r₀)` the base moment is `≤ r₀ + √(2Hₙ) + R` (J567's
  `integral_weakBckwdsDevDist_base_le_pole_add` and `IsHnCenter.mean_distance_le`), so
  (CBy-1) gives `|∇yⱼ|² ≤ 4` there and (lip-I) `riemannianLocalLipOfGradBound` gives
  `|yⱼ(tᵢ, z)| ≤ K + 2 r₀`.

Non-circularity: no concentration at `x'` is used, hence no (WC-x′), (SC-E) or (E12); no
lemma proved through SC, SC-a, FX, WC1/WC2, PW-*, K′, D, D-K, K1, K1-a, `CurvBall` or
`Lem_weak_bckwds_pseudo`; no `hstar`, no `hessTensorAt` in any statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

variable (E) in
/-- **Child (CBy-1): (lip-G) at a point with bounded base moment.** For rows with (i)–(v),
slices of age `Tᵢ - tᵢ ∈ [1, 2]` and `D₀`: eventually `|∇yᵢₐ|²(w, tᵢ) ≤ 4` for every `a` and
every `w` with `∫ d_{tᵢ}(w, ·) dν_{xᵢ,Tᵢ; tᵢ} ≤ D₀`. -/
def WeakBckwdsDevSliceGradBoundOfBaseMomentStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ D₀ : ℝ, ∀ᶠ i in atTop, ∀ (a : Fin (n - 2)) (w : (X i).data.M),
    (∫ z, weakBckwdsDevDist (X i) (t i) w z
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) ≤ D₀ →
    ((X i).data.S.base.metric (t i)).inner w
      (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) w)
      (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) w) ≤ 4

variable (E) in
/-- **Child (CBy-2): a good point near each centre.** For rows with (i)–(v) and slices of age
`Tᵢ - tᵢ ∈ [1, 2]` there are `K`, `r₀` (independent of `R`) such that for far points `x'ᵢ`
with, eventually, `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` and `yᵢ(Tᵢ, x'ᵢ) = 0`, eventually every `Hₙ`-centre
`z` of `(x'ᵢ, Tᵢ)` at `tᵢ` has a point `w` with `d_{tᵢ}(z, w) < r₀` and `|yᵢⱼ(tᵢ, w)| ≤ K`. -/
def WeakBckwdsDevFarCentreGoodPointStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ K r₀ : ℝ, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ z : (X i).data.M,
      IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time (t i) z →
      ∃ w : (X i).data.M, weakBckwdsDevDist (X i) (t i) z w < r₀ ∧ ∀ j, |y i j (t i) w| ≤ K

/-- The slice `yᵢₐ(tᵢ, ·)` is smooth once `Dᵢ ≥ 2`. -/
theorem WeakBckwdsRowHyps.contMDiff_slice {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {i : ℕ} {s : ℝ} (hs1 : (X i).time - D i ≤ s)
    (hs2 : s ≤ (X i).time) (a : Fin (n - 2)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i a s) :=
  contMDiffOn_univ.mp ((h.smooth i a).comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun x _ => ⟨⟨hs1, hs2⟩, mem_univ x⟩))

/-! ## (CBy-1) -/

/-- **(CBy-1), proved.** J579's proof of `weakBckwdsDevFarSliceGradBound` with the base moment
of `w` as the input of the pole transfer (G-2): `sᵢ = tᵢ - 1`, `Dc = D₀⁺`, `C` the shifted
transfer constant at entropy `Y + (n/2) log 9`, `κ = (3 / C)²`. -/
theorem weakBckwdsDevSliceGradBound_of_baseMoment :
    WeakBckwdsDevSliceGradBoundOfBaseMomentStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht D₀
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hts : ∀ i, (X i).time - (t i - 1) ∈ Icc (1 : ℝ) 3 := fun i =>
    ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
  set Y' : ℝ := Y + (n : ℝ) / 2 * Real.log ((3 : ℝ) ^ 2)
  set Dc : ℝ≥0 := D₀.toNNReal
  set C : ℝ := poleL2TransferConstantShift (Module.finrank ℝ E) Y' Dc with hC_def
  have hC : 0 < C := poleL2TransferConstantShift_pos _ _ _
  filter_upwards [hrows.eventually_scalar_ge_neg_one_age hdim h2n hts,
    hrows.eventually_nash_age hdim h2n hts,
    hrows.eventually_gram_l2_age (by norm_num) hts (κ := (3 / C) ^ 2) (by positivity),
    hrows.window_tendsto.eventually_ge_atTop 4] with i hRi hNi hGi hDi a w hw
  have h1 := (ht i).1
  have h2 := (ht i).2
  have hks := hrows.kernel_start i
  have hreg := hrows.regular i
  have htT : t i ≤ (X i).time := by linarith
  have has : (X i).kernelStart ≤ t i - 1 := by linarith
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart
      (X i).time := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.carrier :=
    hreg.trans (X i).domain.regular_subset
  have h3 := gradSq_le_integral_of_heat (X i) hreg (a := (X i).time - D i) (by linarith)
    (by linarith) (by linarith : t i - 1 < t i) htT (y i a) (hrows.smooth i a)
    (hrows.heat i a) w
  refine h3.trans ?_
  have hD : ∫ z, (riemannianEDistOf ((X i).data.S.base.metric (t i)) w z).toReal
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) ≤ (Dc : ℝ) :=
    hw.trans (Real.le_coe_toNNReal D₀)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i a (t i - 1)) :=
    hrows.contMDiff_slice (by linarith) (by linarith) a
  set G : (X i).data.M → ℝ := fun z => ((X i).data.S.base.metric (t i - 1)).inner z
    (gradientFun ((X i).data.S.base.metric (t i - 1)) (y i a (t i - 1)) z)
    (gradientFun ((X i).data.S.base.metric (t i - 1)) (y i a (t i - 1)) z)
  have hGc : Continuous G :=
    (RicciFlow.Geometry.Operator.contMDiff_gradient_pairing _ hf hf).continuous
  have htr := integral_abs_le_pole_l2_shift Y' Dc (X i).data.S (X i).data.isSolution
    (X i).isKernel hg hflow hcar has (by ring) htT (by linarith) (X i).data.basepoint w hRi
    hNi hD (fun z => G z - 1) (hGc.sub continuous_const)
  rw [← hC_def] at htr
  have hsq : Real.sqrt (∫ z, (G z - 1) ^ 2 ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint (t i - 1)) ≤ 3 / C := by
    calc _ ≤ Real.sqrt ((3 / C) ^ 2) := Real.sqrt_le_sqrt (hGi a)
      _ = 3 / C := Real.sqrt_sq (div_nonneg (by norm_num) hC.le)
  have hL1 : (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (t i) w (t i - 1)) ≤ 3 := by
    calc _ ≤ _ := htr
      _ ≤ C * (3 / C) := mul_le_mul_of_nonneg_left hsq hC.le
      _ = 3 := mul_div_cancel₀ 3 hC.ne'
  have : IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (t i) w (t i - 1)) :=
    (X i).isKernel.isProbabilityMeasure_conjugate has (by linarith) htT w
  have hint : Integrable (fun z => |G z - 1|) (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (t i) w (t i - 1)) :=
    (hGc.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGint : Integrable G (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (t i) w (t i - 1)) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, G z ∂_) ≤ 4
  calc (∫ z, G z ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) w
        (t i - 1))
      ≤ ∫ z, (|G z - 1| + 1) ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (t i) w (t i - 1) :=
        integral_mono hGint (hint.add (integrable_const _)) (fun z => by
          have := le_abs_self (G z - 1)
          linarith)
    _ = (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (t i) w (t i - 1)) + 1 := by
        rw [integral_add hint (integrable_const _)]
        simp
    _ ≤ 4 := by linarith

/-! ## (CBy-2) -/

/-- **(CBy-2), proved.** `K = √(10 (n - 2) + 10)`, `r₀ = (160 Hₙ + 1)/4`. With
`F = Σⱼ yⱼ(tᵢ)²`, `∫ F dν_{x'ᵢ; tᵢ} ≤ 5 (n - 2)` (the proved second moment), so Chebyshev gives
`ν{F ≥ K²} ≤ 1/2 < 4/5 ≤ ν(B_{tᵢ}(z, r₀))` (`weakBckwdsDevCentre_mass_ball`). -/
theorem weakBckwdsDevFarCentreGoodPoint :
    WeakBckwdsDevFarCentreGoodPointStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht
  set m : ℝ := ((n - 2 : ℕ) : ℝ) with hm_def
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨Real.sqrt (10 * m + 10), (160 * Hn (Module.finrank ℝ E) + 1) / 4,
    fun R x' hx' => ?_⟩
  filter_upwards [weakBckwdsDevNoExpansionFarCoordSecondMoment n hdim h2n Y X D ε y U ψ h t ht
    R x' hx', h.eventually_slice ht, h.window_tendsto.eventually_ge_atTop 2]
    with i hM hsl hDi
  intro z hz
  have : IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (x' i) (t i)) :=
    (X i).isKernel.isProbabilityMeasure_conjugate hsl.1 hsl.2 le_rfl (x' i)
  have hball := weakBckwdsDevCentre_mass_ball (X i) hsl.1 (ht i).2 le_rfl hz
  have hc : ∀ j, Continuous (y i j (t i)) := fun j =>
    (h.contMDiff_slice (by linarith [(ht i).2]) hsl.2 j).continuous
  have hFint : Integrable (fun w => ∑ j, y i j (t i) w ^ 2) (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)) :=
    (continuous_finsetSum _ fun j _ => (hc j).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFle : (∫ w, ∑ j, y i j (t i) w ^ 2 ∂(conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i))) ≤ 5 * m := by
    rw [integral_finsetSum _ (f := fun j w => y i j (t i) w ^ 2) fun j _ =>
      ((hc j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    calc _ ≤ ∑ _j : Fin (n - 2), (5 : ℝ) := Finset.sum_le_sum fun j _ => hM j
      _ = 5 * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_def, mul_comm]
  have hcheb := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun w => Finset.sum_nonneg fun j _ => sq_nonneg (y i j (t i) w))
    hFint (10 * m + 10)
  by_contra hno
  push Not at hno
  have hsub : {w | weakBckwdsDevDist (X i) (t i) z w < (160 * Hn (Module.finrank ℝ E) + 1) / 4}
      ⊆ {w | 10 * m + 10 ≤ ∑ j, y i j (t i) w ^ 2} := by
    intro w hw
    obtain ⟨j, hj⟩ := hno w hw
    have hK : 10 * m + 10 ≤ y i j (t i) w ^ 2 := by
      have h0 : Real.sqrt (10 * m + 10) ^ 2 = 10 * m + 10 := Real.sq_sqrt (by linarith)
      have h1 : Real.sqrt (10 * m + 10) ^ 2 ≤ |y i j (t i) w| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hj.le 2
      rw [sq_abs] at h1
      linarith
    exact hK.trans (Finset.single_le_sum (fun j _ => sq_nonneg (y i j (t i) w))
      (Finset.mem_univ j))
  have hle := measureReal_mono (μ := conjugateKernelMeasure (X i).data.S.base.metric
    (X i).kernel (X i).time (x' i) (t i)) hsub (measure_ne_top _ _)
  have := mul_le_mul_of_nonneg_left (hball.trans hle) (by linarith : (0 : ℝ) ≤ 10 * m + 10)
  linarith

/-! ## The glue -/

/-- **(CB-y) over (CBy-1) and (CBy-2)** (with the proved (lip-I)). `C = K + 2 r₀`; on
`B_{tᵢ}(z, r₀)` the base moment is at most `r₀ + √(2Hₙ) + R`. -/
theorem weakBckwdsDevFarCentreCoordBound_of_children
    (hgrad : WeakBckwdsDevSliceGradBoundOfBaseMomentStatement.{u} E)
    (hgood : WeakBckwdsDevFarCentreGoodPointStatement.{u} E) :
    WeakBckwdsDevFarCentreCoordBoundStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht
  obtain ⟨K, r₀, hK⟩ := hgood n hdim h2n Y X D ε y U ψ h t ht
  refine ⟨K + 2 * r₀, fun R x' hx' => ?_⟩
  filter_upwards [hK R x' hx',
    hgrad n hdim h2n Y X D ε y U ψ h t ht (r₀ + Real.sqrt (Hn (Module.finrank ℝ E) * 2) + R),
    hx', h.eventually_slice ht, h.window_tendsto.eventually_ge_atTop 2]
    with i hKi hGi hxi hsl hDi
  intro z hz j
  obtain ⟨w, hzw, hyw⟩ := hKi z hz
  have : IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (x' i) (t i)) :=
    (X i).isKernel.isProbabilityMeasure_conjugate hsl.1 hsl.2 le_rfl (x' i)
  have hint : ∀ q, Integrable (fun u => weakBckwdsDevDist (X i) (t i) q u)
      (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)) :=
    fun q => (continuous_riemannianEDistOf_toReal ((X i).data.S.base.metric (t i)) q
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hball : ∀ w', (riemannianEDistOf ((X i).data.S.base.metric (t i)) z w').toReal < r₀ →
      ((X i).data.S.base.metric (t i)).inner w'
        (gradientFun ((X i).data.S.base.metric (t i)) (y i j (t i)) w')
        (gradientFun ((X i).data.S.base.metric (t i)) (y i j (t i)) w') ≤ 2 ^ 2 := by
    intro w' hw'
    refine (hGi j w' ?_).trans (by norm_num)
    have h1 := integral_weakBckwdsDevDist_base_le_pole_add (X i) (h.regular i) hsl.1 hsl.2
      (x' i) w'
    have h2 : (∫ u, weakBckwdsDevDist (X i) (t i) w' u ∂(conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i))) ≤
        weakBckwdsDevDist (X i) (t i) w' z + ∫ u, weakBckwdsDevDist (X i) (t i) z u
          ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i)
            (t i)) := by
      calc _ ≤ ∫ u, (weakBckwdsDevDist (X i) (t i) w' z + weakBckwdsDevDist (X i) (t i) z u)
            ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i)
              (t i)) :=
            integral_mono (hint w') ((integrable_const _).add (hint z)) fun u =>
              ENNReal.toReal_le_add (riemannianEDistOf_triangle _ w' z u)
                (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
        _ = _ := by
            rw [integral_add (integrable_const _) (hint z)]
            simp
    have h3 := IsHnCenter.mean_distance_le (X i).isKernel hsl.1 le_rfl hz
    have h4 : Real.sqrt (Hn (Module.finrank ℝ E) * ((X i).time - t i)) ≤
        Real.sqrt (Hn (Module.finrank ℝ E) * 2) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ht i).2 (Hn_pos _).le)
    have h5 : weakBckwdsDevDist (X i) (t i) w' z < r₀ := by
      unfold weakBckwdsDevDist
      rwa [riemannianEDistOf_comm]
    change (∫ u, weakBckwdsDevDist (X i) (t i) z u ∂_) ≤ _ at h3
    linarith [hxi.1]
  have hlip := RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound (X i).data.M
    ((X i).data.S.base.metric (t i)) (y i j (t i))
    (h.contMDiff_slice (by linarith [(ht i).2]) hsl.2 j) z r₀ 2 (by norm_num) hball w hzw
  have hd : (riemannianEDistOf ((X i).data.S.base.metric (t i)) z w).toReal < r₀ := hzw
  have hyz := abs_sub_abs_le_abs_sub (y i j (t i) z) (y i j (t i) w)
  rw [abs_sub_comm] at hyz
  linarith [hyw j]

/-- **(CB-y), proved** (over the proved (CBy-1), (CBy-2) and (lip-I)). -/
theorem weakBckwdsDevFarCentreCoordBound : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E :=
  weakBckwdsDevFarCentreCoordBound_of_children weakBckwdsDevSliceGradBound_of_baseMoment
    weakBckwdsDevFarCentreGoodPoint

/-- **(E12) over (CB-lo), (CB-up) and (FP)** ((CB-y) is the proved
`weakBckwdsDevFarCentreCoordBound`). -/
theorem weakBckwdsDevFarCentreEarlyChart_of_lo_up_fp
    (hlo : WeakBckwdsDevCentreKernelDistLowerStatement.{u} E)
    (hup : WeakBckwdsDevCentreKernelDistUpperStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevFarCentreEarlyChartStatement.{u} E :=
  weakBckwdsDevFarCentreEarlyChart_of_children hlo hup weakBckwdsDevFarCentreCoordBound hFP

end RicciFlow.Bamler.Structure
