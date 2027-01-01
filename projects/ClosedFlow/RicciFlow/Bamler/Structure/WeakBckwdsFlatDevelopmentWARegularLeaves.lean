/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineDeathKernelProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusDeathProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarPointLimitRegularProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCentreCoordBoundProof

/-! # hDevWA over its regular leaves; the (F-1) leaves (F1-D), (F1-0) (J606)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`.

* **(F1-D)** `WeakBckwdsDevSlabRadiusDeathStatement` is PROVED: it is the instance
  `Z := weakBckwdsDevSlabRows h L hξ hD`, `φ := κ₀` of the proved, hypothesis-free
  `thm1560SlabRadiusDeath` (`Lem_tdrrm` (g), the death clause, l.4752–4760, over Bamler II
  Theorem 9.24), with the tolerances `WeakBckwdsRowHyps.limitRow_tolerance_tendsto`
  (coordinator ruling for J606: that kernel-checked theorem is admissible).
* **(F1-0)** `WeakBckwdsDevSlabKernelVanishLaterBaseStatement` is closed over two children:
  (F1-0a) the pointwise reproduction formula `K(x''; y) = ∫ K(w; y) dν_{x'';s}(w)` on `ℛ`, and
  (F1-0b) a uniform heat kernel bound `K(w; y) ≤ C(η, a)` for `a ≤ 𝔱(y)`, `𝔱(y) + η ≤ 𝔱(w)`
  (Bamler HK Theorem 7.1 passed to the limit). Glue: for `𝔱(x'') = 0` reproduce at
  `s = T/2`; along any sequence of worldline points `z_k = x(t_k)`, `t_k ↗ T`, the integrands
  tend to `0` (the hypothesis at the base points `w` of time `T/2`) and are bounded by `C`, so
  dominated convergence against the probability measure `ν_{x'';T/2}` gives `K(x''; z_k) → 0`.
* **Assembly.** `weakBckwdsFlatDevelopmentWA_of_regularLeaves`: J598's
  `weakBckwdsFlatDevelopmentWA_of_coordBound` with hFCQ (J558) and hCy (J592) discharged.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, SC / FX / WC1 / WC2 / PW-* / K′ / D / D-K /
K1 / K1-a / `LemWeakBckwdsPseudo` / `CurvBall` lemma or spine box is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (F1-D), proved -/

/-- **(F1-D), proved**: the instance `Z := weakBckwdsDevSlabRows h L hξ hD`, `φ := κ₀` of the
proved `thm1560SlabRadiusDeath` (`Lem_tdrrm` (g), death clause). -/
theorem weakBckwdsDevSlabRadiusDeath : WeakBckwdsDevSlabRadiusDeathStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat κ Rad hRad z r
    T hr hrR hzT hT0 hTr hIco hTS x'' hx1 hx2
  exact thm1560SlabRadiusDeath Y (weakBckwdsDevSlabRows h L hξ hD)
    ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD) κ₀ Rl Cr hlim
    hI hIn hcompat κ Rad hRad z r T hr hrR hzT hT0 hTr hIco hTS x'' hx1 hx2

/-! ## (F1-0) over its two children -/

variable (E) in
/-- **(F1-0a) The reproduction formula for `K` on `ℛ`, pointwise** (Bamler II, Definition 3.2
reproduction `ν_{x;s} = ∫ ν_{w;s} dν_{x;s'}(w)` with Theorem 9.12(f), densities on `ℛ`). In the
setting of `WeakBckwdsDevSlabKernelVanishLaterBaseStatement`, for `x''`, a time `s ≤ 𝔱(x'')`
and `y ∈ ℛ` with `𝔱(y) < s`, the function `w ↦ K((s, w); y)` is `ν_{x'';s}`-integrable and
`K(x''; y) = ∫ K((s, w); y) dν_{x'';s}(w)`.

*Why true.* The kernel composition `kernel_comp` gives `ν_{x'';𝔱(y)} = ∫ ν_{w;𝔱(y)} dν_{x'';s}`;
read in a regular chart at `y`, both sides have continuous densities (`comap_kernel_eq_
withDensity_regularPartHeatKernel`); by Fubini the densities agree a.e. (the existing
`ae_integral_regularPartHeatKernel_eq_of_kernel`, `Box211NashBasedCore.lean:75`); the right side
is continuous in `y` by dominated convergence under the local uniform bound (F1-0b), so they
agree everywhere. Size: 150–250. -/
def WeakBckwdsDevSlabKernelReproductionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (x'' : Rl.flow.SpaceTime) (s : Rl.times) (hs : s ≤ x''.time) (y : Rl.flow.SpaceTime),
    y ∈ Rl.flow.regularPart → (y.time : ℝ) < s →
    Integrable (fun w => Rl.flow.regularPartHeatKernel ⟨s, w⟩ y)
        (Rl.flow.kernel s x''.time hs x''.point) ∧
      Rl.flow.regularPartHeatKernel x'' y =
        ∫ w, Rl.flow.regularPartHeatKernel ⟨s, w⟩ y ∂(Rl.flow.kernel s x''.time hs x''.point)

variable (E) in
/-- **(F1-0b) A uniform heat kernel bound on the slab limit** (Bamler, *Entropy and heat kernel
bounds on a Ricci flow background*, Theorem 7.1: `K(x;y) ≤ C(Y) (𝔱(x) - 𝔱(y))^{-n/2}` under
`𝒩 ≥ -Y`, passed to the `𝔽`-limit, Bamler II Theorem 9.31 / Theorem 2.5). In the setting of
`WeakBckwdsDevSlabKernelVanishLaterBaseStatement`, for `η > 0` and `a ∈ ℝ` there is `C` with
`K(w; y) ≤ C` whenever `a ≤ 𝔱(y)` and `𝔱(y) + η ≤ 𝔱(w)`.

*Why true.* On the rows the Nash entropy is `≥ -Y` on the window (`LimitRow`), so HK
Theorem 7.1 bounds the row kernels by `C(Y) η^{-n/2}`. On `ℛ` the kernel `K(w; ·)` is the
locally smooth limit of the row kernels (`limitRowSmoothConvergenceAlong'`), at every base `w`
(regular or not: `ν_{w;s}` is the limit of `ν_{w_i;s}` and a density bound passes to weak
limits). The bound does not depend on `a`; it is kept as a parameter only to allow a proof on
finite windows. Size: 150–250. -/
def WeakBckwdsDevSlabKernelUniformBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ η a : ℝ, 0 < η → ∃ C : ℝ, ∀ w y : Rl.flow.SpaceTime, a ≤ (y.time : ℝ) →
    (y.time : ℝ) + η ≤ w.time → Rl.flow.regularPartHeatKernel w y ≤ C

/-- **(F1-0) over (F1-0a) and (F1-0b)**: reproduction at `s = T/2` and dominated convergence. -/
theorem weakBckwdsDevSlabKernelVanishLaterBase_of_children
    (hrep : WeakBckwdsDevSlabKernelReproductionStatement.{u} E)
    (hub : WeakBckwdsDevSlabKernelUniformBoundStatement.{u} E) :
    WeakBckwdsDevSlabKernelVanishLaterBaseStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x T hT0 hvan
    x'' hx''
  by_cases hneg : (x''.time : ℝ) < 0
  · exact hvan x'' hx'' hneg
  have hx0 : (x''.time : ℝ) = 0 := by
    have := Rl.subset x''.time.2
    exact le_antisymm (mem_Iic.1 this) (not_lt.1 hneg)
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ Rl.times := fun s hs => by rw [hlim.2.1]; exact hs
  have hIl : ∀ s ∈ Rl.times, ∃ r ∈ Rl.times, r < s := fun s hs => by
    rw [hlim.2.1] at hs
    exact ⟨s - 1, hmem _ (by linarith [mem_Iic.1 hs]), by linarith⟩
  set sI : Rl.times := ⟨T / 2, hmem _ (by linarith)⟩ with hsI
  have hsx : sI ≤ x''.time := Subtype.coe_le_coe.1 (by rw [hx0]; change T / 2 ≤ 0; linarith)
  obtain ⟨C, hC⟩ := hub n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim (-(T / 2))
    (T - 1) (by linarith)
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  set ν := Rl.flow.kernel sI x''.time hsx x''.point with hν
  intro e he
  by_contra hcon
  have hseq : ∀ k : ℕ, ∃ τ : ℝ, τ ∈ Ioo (T - 1 / ((k : ℝ) + 1)) T ∧
      ∃ z, 𝓢.SurvivesTo x τ z ∧ e ≤ Rl.flow.regularPartHeatKernel x'' z := by
    intro k
    by_contra hk
    push Not at hk
    exact hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun τ hτ x' hx' z hz => by
      rw [mem_singleton_iff] at hx'
      subst hx'
      exact hk τ hτ z hz⟩
  choose τ hτ z hz using hseq
  have hzt : ∀ k, ((z k : Rl.flow.SpaceTime).time : ℝ) = τ k := fun k => (hz k).1.time_eq
  have hτT : ∀ k, τ k < T := fun k => (hτ k).2
  have hτa : ∀ k, T - 1 ≤ τ k := fun k => by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith [(hτ k).1]
  have hzs : ∀ k, ((z k : Rl.flow.SpaceTime).time : ℝ) < sI := fun k => by
    rw [hzt k]
    change τ k < T / 2
    linarith [hτT k]
  have hrepk := fun k => hrep n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim x'' sI hsx
    (z k : Rl.flow.SpaceTime) (z k).2 (hzs k)
  set F : ℕ → Rl.flow.Slice sI → ℝ :=
    fun k w => Rl.flow.regularPartHeatKernel ⟨sI, w⟩ (z k : Rl.flow.SpaceTime) with hF
  have hFnn : ∀ k w, 0 ≤ F k w := fun k w =>
    MetricFlow.regularPartHeatKernel_nonneg (F := Rl.flow) hI hIl (z k).2 (hzs k)
  have hFC : ∀ k w, F k w ≤ C := fun k w =>
    hC ⟨sI, w⟩ (z k : Rl.flow.SpaceTime) (by rw [hzt k]; exact hτa k)
      (by rw [hzt k]; change τ k + -(T / 2) ≤ T / 2; linarith [hτT k])
  have hlimF : ∀ w, Tendsto (fun k => F k w) atTop (𝓝 0) := by
    intro w
    rw [Metric.tendsto_atTop]
    intro e' he'
    obtain ⟨δ', hδ', hh⟩ := hvan ⟨sI, w⟩ (by change T < T / 2; linarith)
      (by change T / 2 < 0; linarith) e' he'
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ')
    refine ⟨N, fun k hk => ?_⟩
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hlt : 1 / ((k : ℝ) + 1) < δ' := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ'] at hN
      nlinarith
    have hFk := hh (τ k) ⟨by linarith [(hτ k).1], hτT k⟩ x (mem_singleton x) (z k) (hz k).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hFnn k w)]
    exact hFk
  have hdom := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => C)
    (fun k => (hrepk k).1.aestronglyMeasurable) (integrable_const C)
    (fun k => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFnn k w)]
      exact hFC k w)
    (Eventually.of_forall hlimF)
  simp only [integral_zero] at hdom
  have hK : Tendsto (fun k => Rl.flow.regularPartHeatKernel x'' (z k)) atTop (𝓝 0) := by
    refine hdom.congr fun k => ?_
    exact ((hrepk k).2).symm
  obtain ⟨k, hk⟩ := (hK.eventually (gt_mem_nhds he)).exists
  exact absurd (hz k).2 (not_le.2 hk)

/-- **(F1-0), proved over (F1-0a) and (F1-0b)**; (F-1) over (F1-R), (F1-0a), (F1-0b) with
(F1-D) discharged. -/
theorem weakBckwdsDevSlabWorldlineDeathKernel_of_forwardReach
    (hR : WeakBckwdsDevSlabWorldlineForwardReachStatement.{u} E)
    (hrep : WeakBckwdsDevSlabKernelReproductionStatement.{u} E)
    (hub : WeakBckwdsDevSlabKernelUniformBoundStatement.{u} E) :
    WeakBckwdsDevSlabWorldlineDeathKernelStatement.{u} E :=
  weakBckwdsDevSlabWorldlineDeathKernel_of_children hR weakBckwdsDevSlabRadiusDeath
    (weakBckwdsDevSlabKernelVanishLaterBase_of_children hrep hub)

/-! ## Assembly -/

/-- **hDevWA over its regular leaves.** J598's `weakBckwdsFlatDevelopmentWA_of_coordBound` with
hFCQ (J558 `weakBckwdsDevStaticConeFarPoleSecondMoment`) and hCy (J592
`weakBckwdsDevFarCentreCoordBound`) discharged. Six open binders: hB2, hsv, hFS, hB3c, hKPlo′,
hKPup. -/
theorem weakBckwdsFlatDevelopmentWA_of_regularLeaves
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_coordBound hB2 hsv hFS hB3c hKPlo' hKPup
    weakBckwdsDevStaticConeFarPoleSecondMoment weakBckwdsDevFarCentreCoordBound

end RicciFlow.Bamler.Structure
