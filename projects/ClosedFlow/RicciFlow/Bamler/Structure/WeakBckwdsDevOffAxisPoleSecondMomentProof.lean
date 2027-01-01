/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisEarlyChartProof
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.ConservedMean

/-! # (OAy-2a): the pole second moment of the splitting coordinates (J613)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, line 7258;
`Prop_inheriting_bounds` (l.2586), `Prop_properties_splitting_map` (l.3824).

Target: (OAy-2a) `WeakBckwdsDevOffAxisPoleSecondMomentStatement`
(`WeakBckwdsDevOffAxisEarlyChartProof.lean`). For a pole `(p, T')`, `tᵢ ≤ T' ≤ Tᵢ`:

* `T' = tᵢ`: `ν_{p, tᵢ; tᵢ} = δ_p` and the integrand vanishes at `p`.
* `tᵢ < T'`: (Q-2) `weakBckwdsDevPolePoincareAt` (**proved**, the sharp Poincaré inequality and
  heat reproduction at the pole time `T'`) bounds the variance by
  `2 (T' - tᵢ) ∫ |∇yₐ|²(tᵢ) dν_{p, T'; tᵢ}`; (Q-1a) moves the gradient energy back to the slice
  `tᵢ - σ`; (Q-1b) bounds it there by `5/4`; so the variance is `≤ 2 · 2 · 5/4 = 5`.

* (Q-1a) `WeakBckwdsDevPoleGradEnergyAntitoneStatement`: `r ↦ ∫ |∇u|²(r) dν_{q, T'; r}` is
  nonincreasing for a heat solution (`□|∇u|² ≤ 0`; `kernelHeatEnergy_antitoneOn`). **Proved**
  (`weakBckwdsDevPoleGradEnergyAntitone`).
* (Q-1b) `WeakBckwdsDevOffAxisPoleShiftedGradEnergyStatement`, the remaining child: the
  slice-`W₁` transfer of the Gram bound at `(xᵢ, Tᵢ)` to the pole `(p, T')` at a slice `tᵢ - σ`,
  `σ > 0` chosen by the child (a large `σ` keeps the comparison's `L₁ = (T' - tᵢ)/σ` small).

Guard: no hDevWA, no spine box, no SC/FX/WC/PW/K′/D/K1/CurvBall/`Lem_weak_bckwds_pseudo` lemma,
no `hstar`, no `hessTensorAt`.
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

variable (E) in
/-- **Child (Q-1a): the gradient energy along a conjugate kernel is nonincreasing.** On a
closed source with regular kernel slab, a heat solution `u` smooth on `[s, T]`
(`kernelStart ≤ s < t < T' ≤ T`) satisfies, at every pole `q`,
`∫ |∇u|²(t) dν_{q, T'; t} ≤ ∫ |∇u|²(s) dν_{q, T'; s}`.

*Why true.* `u(r) = P_{s → r} u(s)` on `[s, T']` (heat uniqueness,
`eq_kernelEvolution_of_heat_solution_on_subinterval`), so the two sides are
`kernelHeatEnergy g K s T' (u s) q` at `r = t` and `r = s` (`kernelEvolution_eq_integral`), and
`kernelHeatEnergy_antitoneOn` (Bochner under Ricci flow, `□|∇u|² ≤ 0`) compares them.
*Refute note.* Static flat `ℝⁿ`, `u = x₁`: both sides are `1`. *Size.* 40–70 lines. -/
def WeakBckwdsDevPoleGradEnergyAntitoneStatement : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (u : ℝ → X.data.M → ℝ) (s t T' : ℝ),
    X.kernelStart ≤ s → s < t → t < T' → T' ≤ X.time →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc s X.time ×ˢ univ) →
    (∀ r ∈ Icc s X.time, ∀ x, HasDerivWithinAt (fun r => u r x)
      (sliceLaplacian X.data.S.base.metric r (u r) x) (Icc s X.time) r) →
    ∀ q : X.data.M,
      ∫ z, (X.data.S.base.metric t).inner z (gradientFun (X.data.S.base.metric t) (u t) z)
          (gradientFun (X.data.S.base.metric t) (u t) z)
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel T' q t) ≤
      ∫ z, (X.data.S.base.metric s).inner z (gradientFun (X.data.S.base.metric s) (u s) z)
          (gradientFun (X.data.S.base.metric s) (u s) z)
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel T' q s)

variable (E) in
/-- **Child (Q-1b): gradient energy at a `W₁`-near pole, `σ` before the slice** (Bamler III,
`Prop_inheriting_bounds` l.2586 with `Prop_properties_splitting_map` l.3824). For rows with
(i)–(v), slices of age `Tᵢ - tᵢ ∈ [1, 2]` and every `D₁` there is `σ > 0` such that, eventually,
for every pole `(p, T')` with `tᵢ < T' ≤ Tᵢ` whose time-`tᵢ` kernel has a point `q` with
`∫ d_{tᵢ}(q, ·) dν_{xᵢ, Tᵢ; tᵢ} ≤ D₁` and `∫ d_{tᵢ}(q, ·) dν_{p, T'; tᵢ} ≤ D₁`, and every `a`:
`∫ |∇yₐ|²(tᵢ - σ) dν_{p, T'; tᵢ - σ} ≤ 5/4`.

*Why true.* Via `δ_q`, `d_{W₁}^{g_{tᵢ}}(ν_{xᵢ, Tᵢ; tᵢ}, ν_{p, T'; tᵢ}) ≤ 2 D₁`. Apply
`weighted_kernel_measure_comparison_bound` with `r = tᵢ` (the `W₁` slice, hypothesis `hW` with
`D = 2 D₁ / √σ`), `s = tᵢ - σ`, `x₀ = xᵢ`, `t₀ = Tᵢ`, `x₁ = p`, `t₁ = T'`, `α₀ = 1/4`,
`α₁ = 0`, `L₀ = L₁ = 2/σ`, `R = -1` (eventually `R(s) ≥ -1/σ`, scalar lower bound from the
window), entropy at `(xᵢ, Tᵢ)` (`h.entropy`). `hsmall` reads
`96 · kernelProfileLipschitz(n, 1, -1)² · 2/σ ≤ 1`, so take `σ = 192 Lip²` (`Lip ≥ 1`; at
`σ = 1`, `L₁` up to `2` would force `α₁ ≤ -31` and the transfer fails). Then Cauchy–Schwarz
with the exponential moment of `e^{f/2}` under `ν_{xᵢ, Tᵢ; s}` (as in
`integral_abs_le_pole_l2_shift`) gives
`∫ ||∇yₐ|² - 1| dν_{p, T'; s} ≤ C(n, Y, D₁, σ) (∫ (|∇yₐ|² - 1)² dν_{xᵢ, Tᵢ; s})^{1/2}`, and
`eventually_gram_l2_age` (ages in `[σ + 1, σ + 2]`, `τ₀ = σ + 2`) makes the right side `≤ 1/4`.
*Refute note.* Static flat `ℝⁿ`, `yₐ = xₐ`: the energy is `1`. *Size.* 120–200 lines. -/
def WeakBckwdsDevOffAxisPoleShiftedGradEnergyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ D₁ : ℝ, ∃ σ : ℝ, 0 < σ ∧
  ∀ᶠ i in atTop, ∀ (p q : (X i).data.M) (T' : ℝ), t i < T' → T' ≤ (X i).time →
    (∫ w, weakBckwdsDevDist (X i) (t i) q w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) ≤ D₁ →
    (∫ w, weakBckwdsDevDist (X i) (t i) q w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel T' p (t i))) ≤ D₁ →
    ∀ a, ∫ z, ((X i).data.S.base.metric (t i - σ)).inner z
        (gradientFun ((X i).data.S.base.metric (t i - σ)) (y i a (t i - σ)) z)
        (gradientFun ((X i).data.S.base.metric (t i - σ)) (y i a (t i - σ)) z)
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel T' p (t i - σ)) ≤ 5 / 4

/-! ## (Q-2), proved: the pole Poincaré bound at a pole time `T' ≤ T` -/

/-- **(Q-2) Pole Poincaré bound at an intermediate pole time.** On a closed source whose kernel
slab is regular, a heat solution `u` smooth on `[t, T']` (`kernelStart ≤ t < T' ≤ T`) satisfies,
at every pole `q`, `∫ (u(t) - u(T', q))² dν_{q, T'; t} ≤ 2 (T' - t) ∫ |∇u|²(t) dν_{q, T'; t}`.
The port of (SM-1) `weakBckwdsDevFarCoordPolePoincare` from `T' = T` to `T' ≤ T`. -/
theorem weakBckwdsDevPolePoincareAt (X : ClosedUnitRicciSource.{u} E)
    (u : ℝ → X.data.M → ℝ) {t T' : ℝ} (hks : X.kernelStart ≤ t) (htT : t < T')
    (hT : T' ≤ X.time) (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc t T' ×ˢ univ))
    (hheat : ∀ s ∈ Icc t T', ∀ x, HasDerivWithinAt (fun r => u r x)
      (sliceLaplacian X.data.S.base.metric s (u s) x) (Icc t T') s)
    (q : X.data.M) :
    ∫ z, (u t z - u T' q) ^ 2 ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel T' q t) ≤
      2 * (T' - t) * ∫ z, (X.data.S.base.metric t).inner z
          (gradientFun (X.data.S.base.metric t) (u t) z)
          (gradientFun (X.data.S.base.metric t) (u t) z)
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel T' q t) := by
  set g := X.data.S.base.metric
  set μ := conjugateKernelMeasure g X.kernel T' q t
  have hK := X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hks htT.le hT q
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t) := contMDiffOn_univ.mp
    (hsm.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨le_rfl, htT.le⟩, mem_univ x⟩))
  have hSR : ∀ r ∈ Ioo t T', ∀ (x : X.data.M) (V : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (g r) x V V ≤ deriv (fun r => (g r).inner x V V) r := by
    intro r hr x V
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hflow ⟨hks.trans_lt hr.1, hr.2.trans_le hT⟩⟩ x V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hp := (kernelEvolution_two_poincare hK hg hks htT hT (u t) hφ hSR q).2
  have hmean : (∫ x, u t x ∂μ) = u T' q := by
    have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval hks htT hT
      (isHeatSolution_of_contMDiffOn g t T' u hsm hheat) T' ⟨htT.le, le_rfl⟩ q
    rw [hK.kernelEvolution_eq_integral hks htT.le hT q (u t)] at hh
    exact hh.symm
  have hLp : MemLp (u t) 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.variance_eq_sub hLp] at hp
  change (∫ x, u t x ^ 2 ∂μ) - (∫ x, u t x ∂μ) ^ 2 ≤ _ at hp
  have h1 : Integrable (u t) μ :=
    hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun z => u t z ^ 2) μ :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : (∫ z, (u t z - u T' q) ^ 2 ∂μ) =
      (∫ z, u t z ^ 2 ∂μ) - 2 * u T' q * (∫ z, u t z ∂μ) + u T' q ^ 2 := by
    have hfun : (fun z => (u t z - u T' q) ^ 2) =
        fun z => (u t z ^ 2 - (2 * u T' q) * u t z) + u T' q ^ 2 := by
      funext z
      ring
    have h3 : Integrable (fun z => u t z ^ 2 - (2 * u T' q) * u t z) μ := h2.sub (h1.const_mul _)
    have e1 : (∫ z, (u t z ^ 2 - (2 * u T' q) * u t z) + u T' q ^ 2 ∂μ) =
        (∫ z, u t z ^ 2 - (2 * u T' q) * u t z ∂μ) + ∫ _z, u T' q ^ 2 ∂μ :=
      integral_add h3 (integrable_const _)
    have e2 : (∫ z, u t z ^ 2 - (2 * u T' q) * u t z ∂μ) =
        (∫ z, u t z ^ 2 ∂μ) - ∫ z, (2 * u T' q) * u t z ∂μ :=
      integral_sub h2 (h1.const_mul _)
    have e3 : (∫ z, (2 * u T' q) * u t z ∂μ) = (2 * u T' q) * ∫ z, u t z ∂μ :=
      integral_const_mul _ _
    have e4 : (∫ _z, u T' q ^ 2 ∂μ) = u T' q ^ 2 := by simp
    rw [hfun, e1, e2, e3, e4]
  rw [hexp, hmean]
  rw [hmean] at hp
  linarith

/-! ## (Q-1a), proved -/

/-- **(Q-1a), proved.** Heat uniqueness identifies `u` with the kernel evolution of `u(s)` on
`[s, T']`, and `kernelHeatEnergy_antitoneOn` compares the gradient energies at `t` and `s`. -/
theorem weakBckwdsDevPoleGradEnergyAntitone :
    WeakBckwdsDevPoleGradEnergyAntitoneStatement.{u} E := by
  intro X u s t T' hks hst htT' hT' hreg hsm hheat q
  have hK := X.isKernel
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hsT : s < T' := hst.trans htT'
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u s) := contMDiffOn_univ.mp
    (hsm.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨le_rfl, hsT.le.trans hT'⟩, mem_univ x⟩))
  have hSR : ∀ r ∈ Ioo s T', ∀ (x : X.data.M) (V : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x V V ≤
        deriv (fun r => (X.data.S.base.metric r).inner x V V) r := by
    intro r hr x V
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hflow ⟨hks.trans_lt hr.1, hr.2.trans_le hT'⟩⟩ x V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hsub : Icc s T' ⊆ Icc s X.time := Icc_subset_Icc le_rfl hT'
  have hu := hK.eq_kernelEvolution_of_heat_solution_on_subinterval hks hsT hT'
    (isHeatSolution_of_contMDiffOn X.data.S.base.metric s T' u
      (hsm.mono (prod_mono hsub Subset.rfl)) (fun r hr x => (hheat r (hsub hr) x).mono hsub))
  have et : kernelEvolution X.data.S.base.metric X.kernel s (u s) t = u t :=
    funext fun x => (hu t ⟨hst.le, htT'.le⟩ x).symm
  have es : kernelEvolution X.data.S.base.metric X.kernel s (u s) s = u s :=
    funext fun x => (hu s ⟨le_rfl, hsT.le⟩ x).symm
  have hle := kernelHeatEnergy_antitoneOn hK hg hks hsT hT' (u s) hφ hSR q
    ⟨le_rfl, hsT.le⟩ ⟨hst.le, htT'.le⟩ hst.le
  unfold kernelHeatEnergy at hle
  rw [et, es, hK.kernelEvolution_eq_integral (hks.trans hst.le) htT'.le hT' q,
    hK.kernelEvolution_eq_integral hks hsT.le hT' q] at hle
  exact hle

/-! ## (OAy-2a) over (Q-1a) and (Q-1b) -/

/-- **(OAy-2a) over (Q-1a) and (Q-1b)** (with the proved (Q-2)). At `T' = tᵢ` the kernel is
`δ_p`. For `tᵢ < T'`: variance `≤ 2 (T' - tᵢ) G(tᵢ) ≤ 2 (T' - tᵢ) G(tᵢ - σ) ≤ 4 · 5/4 = 5`,
where `G(r) = ∫ |∇yₐ|²(r) dν_{p, T'; r}`; eventually `Dᵢ ≥ σ + 2`, so `[tᵢ - σ, Tᵢ]` lies in the
splitting band. -/
theorem weakBckwdsDevOffAxisPoleSecondMoment_of_children
    (hA : WeakBckwdsDevPoleGradEnergyAntitoneStatement.{u} E)
    (hB : WeakBckwdsDevOffAxisPoleShiftedGradEnergyStatement.{u} E) :
    WeakBckwdsDevOffAxisPoleSecondMomentStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht D₁
  obtain ⟨σ, hσ, hBσ⟩ := hB n hdim h2n Y X D ε y U ψ h t ht D₁
  filter_upwards [hBσ, h.window_tendsto.eventually_ge_atTop (σ + 2)] with i hBi hDi
  intro p q T' htT' hT'T hq1 hq2 a
  rcases htT'.eq_or_lt with heq | hlt
  · subst heq
    rw [conjugateKernelMeasure_self, integral_dirac]
    norm_num
  have h1 := (ht i).1
  have h2 := (ht i).2
  have h3 := h.kernel_start i
  have hsub : Icc (t i - σ) (X i).time ⊆ Icc ((X i).time - D i) (X i).time :=
    Icc_subset_Icc (by linarith) le_rfl
  have hsub' : Icc (t i) T' ⊆ Icc ((X i).time - D i) (X i).time :=
    Icc_subset_Icc (by linarith) hT'T
  have hP := weakBckwdsDevPolePoincareAt (X i) (y i a) (by linarith) hlt hT'T (h.regular i)
    ((h.smooth i a).mono (prod_mono hsub' Subset.rfl))
    (fun s hs x => (h.heat i a s (hsub' hs) x).mono hsub') p
  have hG := hA (X i) (y i a) (t i - σ) (t i) T' (by linarith) (by linarith) hlt hT'T
    (h.regular i) ((h.smooth i a).mono (prod_mono hsub Subset.rfl))
    (fun s hs x => (h.heat i a s (hsub hs) x).mono hsub) p
  have hm := mul_le_mul_of_nonneg_left ((hG.trans (hBi p q T' hlt hT'T hq1 hq2 a)))
    (by linarith : (0 : ℝ) ≤ 2 * (T' - t i))
  linarith

/-- **(OAy-2a) over (Q-1b) alone** (with the proved (Q-1a) and (Q-2)). -/
theorem weakBckwdsDevOffAxisPoleSecondMoment_of_shiftedGradEnergy
    (hB : WeakBckwdsDevOffAxisPoleShiftedGradEnergyStatement.{u} E) :
    WeakBckwdsDevOffAxisPoleSecondMomentStatement.{u} E :=
  weakBckwdsDevOffAxisPoleSecondMoment_of_children weakBckwdsDevPoleGradEnergyAntitone hB

end RicciFlow.Bamler.Structure
