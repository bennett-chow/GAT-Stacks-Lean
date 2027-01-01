/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCoordMomentProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarCoordSecondMomentSplit
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientEnergy

/-! # (FC-M-Q) over one gradient-energy child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7262–7277; `Prop_inheriting_bounds` (l.2586), `Prop_properties_splitting_map` (l.3824);
Bamler I (arXiv:2006.16227) §11 (Poincaré inequality for `ν`).

The frozen target is J231's (FC-M-Q) `WeakBckwdsDevStaticConeFarPoleSecondMomentStatement`
(`WeakBckwdsDevFarCoordMomentProof.lean`). Its conclusion is row-level: the cone limit `L`,
the slices `t`, the far hypothesis and `A` only enter through "eventually along `L`". The
constant is `Cm = 4 max D₀ 1`, independent of `R`.

**Route.** Put `τ₀ = max D₀ 1` and `s ∈ [T - D₀, T]`.
* `s = T`: `ν_{x', T; T} = δ_{x'}` and `yⱼ(T, x') = 0`.
* `s < T`: the proved pole Poincaré bound (SM-1, `weakBckwdsDevFarCoordPolePoincare`) gives
  `∫ yⱼ(s)² dν' ≤ 2 (T - s) ∫ |∇yⱼ(s)|² dν' + yⱼ(T, x')²`; the proved monotonicity of the
  conjugate-kernel gradient energy (`conjugate_heat_gradient_energy_antitoneOn`, Bochner on
  the actual Ricci flow) moves the energy back to the slice `T - τ₀`; there the child
  (Q-E) bounds it by `2`. So `∫ yⱼ(s)² dν' ≤ 2 τ₀ · 2`.

**Child (open).** (Q-E) `WeakBckwdsDevFarPoleGradEnergyAgeStatement`: the general-age form of
(SM-2) `WeakBckwdsDevFarCoordPoleGradEnergyStatement` (ages in `[1, τ₀]` instead of `[1, 2]`).
(SM-2) follows from it (`weakBckwdsDevFarCoordPoleGradEnergy_of_age`), so one proof of (Q-E)
also closes `WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (WC1), (WC2), (PW-*), (K′), (D), (D-K),
(K1)/(K1-a), (SC), (FX), hstar or any spine box.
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

/-! ## The child -/

variable (E) in
/-- **Child (Q-E): gradient energy of the splitting coordinates at a far pole, any bounded
age** (Bamler III, lines 7262–7276, with `Prop_inheriting_bounds` l.2586 and
`Prop_properties_splitting_map` l.3824). For rows with (i)–(v), every `τ₀ ≥ 1`, slices `tᵢ`
of age `Tᵢ - tᵢ ∈ [1, τ₀]` and poles `x'ᵢ` with `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` eventually, for every
`η > 0`, eventually `∫ |∇yᵢₐ|²(·, tᵢ) dν_{x'ᵢ,Tᵢ; tᵢ} ≤ 1 + η` for every `a`.

*Why true.* As for (SM-2) (`WeakBckwdsDevFarCoordPoleGradEnergyStatement`), with `2` replaced
by `τ₀`: eventually `εᵢ τ₀ < 1` and `Dᵢ ≥ τ₀`, so `tᵢ` lies in the splitting band
`[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`; the strong splitting bounds make the `L²(ν_{xᵢ; tᵢ})` Gram error
`||∇yₐ|² - 1|` tend to `0`; scalar curvature `≥ -εᵢ` and Nash entropy `≥ -Y - C(n) log τ₀`
at `(xᵢ, Tᵢ)` (almost selfsimilarity); the weighted kernel comparison of `ν_{x'ᵢ; tᵢ}` with
`ν_{xᵢ; tᵢ}` (`W₁ ≤ R ≤ R √(Tᵢ - tᵢ)`) with the exponential moment and Cauchy–Schwarz give
`∫ ||∇yₐ|² - 1| dν' ≤ C(n, Y, R, τ₀) · o(1)` (the age-`[1, τ₀]` port of
`integral_abs_le_pole_l2_gen`).

*Refute note.* Static flat `ℝⁿ`, `yₐ = xₐ`: the energy is `1` at every pole and age. No `A`,
no far hypothesis and no `yᵢ(x'ᵢ, Tᵢ) = 0` enter. *Size.* 150–250 lines (the `[1, 2]` pole
transfer generalised to `[1, τ₀]`, then (SM-2)'s row bookkeeping). -/
def WeakBckwdsDevFarPoleGradEnergyAgeStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ τ₀ : ℝ, 1 ≤ τ₀ → ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) τ₀) →
  ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ a : Fin (n - 2),
      ∫ z, ((X i).data.S.base.metric (t i)).inner z
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z)
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z)
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)) ≤
        1 + η

/-- **(SM-2) is the case `τ₀ = 2` of (Q-E).** -/
theorem weakBckwdsDevFarCoordPoleGradEnergy_of_age
    (hQE : WeakBckwdsDevFarPoleGradEnergyAgeStatement.{u} E) :
    WeakBckwdsDevFarCoordPoleGradEnergyStatement.{u} E :=
  fun n hdim h2n Y X D ε y U ψ hrows t ht =>
    hQE n hdim h2n Y X D ε y U ψ hrows 2 one_le_two t ht

/-! ## The row-level second moment -/

/-- **Row-level (FC-M-Q) over (Q-E).** For every `D₀`, rows with (i)–(v) and poles `x'ᵢ` with
`d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` and `yᵢ(Tᵢ, x'ᵢ) = 0` eventually have
`∫ yᵢⱼ(s)² dν_{x'ᵢ,Tᵢ; s} ≤ 4 max D₀ 1` for all `j` and `s ∈ [Tᵢ - D₀, Tᵢ]`. -/
theorem weakBckwdsDevFarPoleSecondMomentRow_of_age
    (hQE : WeakBckwdsDevFarPoleGradEnergyAgeStatement.{u} E)
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (h2n : 2 ≤ n) {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (hrows : WeakBckwdsRowHyps n Y X D ε y U ψ) (D₀ R : ℝ) (x' : ∀ i, (X i).data.M)
    (hx' : ∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      ∀ j, y i j (X i).time (x' i) = 0) :
    ∀ᶠ i in atTop, ∀ j, ∀ s ∈ Icc ((X i).time - D₀) (X i).time,
      (∫ w, y i j s w ^ 2 ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (X i).time (x' i) s)) ≤ 4 * max D₀ 1 := by
  set τ₀ : ℝ := max D₀ 1 with hτ₀
  have hτ1 : 1 ≤ τ₀ := le_max_right _ _
  have hDτ : D₀ ≤ τ₀ := le_max_left _ _
  have hG := hQE n hdim h2n Y X D ε y U ψ hrows τ₀ hτ1 (fun i => (X i).time - τ₀)
    (fun i => by simp only [sub_sub_cancel]; exact ⟨hτ1, le_rfl⟩) R x'
    (hx'.mono fun _ h => h.1) 1 one_pos
  filter_upwards [hG, hx', hrows.window_tendsto.eventually_ge_atTop τ₀] with i hGi hxi hDi
  intro j s hs
  have hreg := hrows.regular i
  have hks := hrows.kernel_start i
  rcases hs.2.eq_or_lt with hsT | hsT
  · rw [hsT, conjugateKernelMeasure_self, integral_dirac, hxi.2 j]
    linarith
  · have hsl : (X i).time - τ₀ ≤ s := by linarith [hs.1]
    have hks' : (X i).kernelStart ≤ (X i).time - τ₀ := by linarith
    have hsubD : Icc s (X i).time ⊆ Icc ((X i).time - D i) (X i).time :=
      Icc_subset_Icc (by linarith) le_rfl
    have hP := weakBckwdsDevFarCoordPolePoincare (X i) (y i j) s (hks'.trans hsl) hsT hreg
      ((hrows.smooth i j).mono (prod_mono hsubD Subset.rfl))
      (fun r hr x => (hrows.heat i j r (hsubD hr) x).mono hsubD) (x' i)
    rw [hxi.2 j] at hP
    have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart
        (X i).time := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
    have hsub2 : Icc ((X i).time - τ₀) s ⊆ Icc ((X i).time - D i) (X i).time :=
      Icc_subset_Icc (by linarith) hsT.le
    have hanti := conjugate_heat_gradient_energy_antitoneOn (X i).data.S (X i).data.isSolution
      (X i).isKernel hg hks' hsT le_rfl
      (fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (fun r hr => (X i).domain.regular_subset (hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩))
      (x' i) (y i j) ((hrows.smooth i j).mono (prod_mono hsub2 Subset.rfl))
      (fun r hr x => (hrows.heat i j r ⟨by linarith [hr.1], by linarith [hr.2]⟩ x).hasDerivAt
        (Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])))
    have hE : (∫ z, ((X i).data.S.base.metric s).inner z
          (gradientFun ((X i).data.S.base.metric s) (y i j s) z)
          (gradientFun ((X i).data.S.base.metric s) (y i j s) z)
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i) s)) ≤
        1 + 1 :=
      (hanti ⟨le_rfl, hsl⟩ ⟨hsl, le_rfl⟩ hsl).trans (hGi j)
    have hτs : 0 ≤ 2 * ((X i).time - s) := by linarith
    have hm := mul_le_mul_of_nonneg_left hE hτs
    nlinarith [hs.1]

/-! ## (FC-M-Q) -/

/-- **(FC-M-Q) over (Q-E).** `Cm = 4 max D₀ 1`, `A₁ = 0`: the row-level bound holds
eventually on all rows, hence eventually along `L` (`L.subsequence` is strictly monotone).
The cone limit, the slices `t`, `A` and the far hypothesis are not used. -/
theorem weakBckwdsDevStaticConeFarPoleSecondMoment_of_age
    (hQE : WeakBckwdsDevFarPoleGradEnergyAgeStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t _ L _ D₀
  refine ⟨4 * max D₀ 1, 0, fun A _ R x' hx' => ?_⟩
  exact L.strictMono.tendsto_atTop.eventually
    (weakBckwdsDevFarPoleSecondMomentRow_of_age hQE hdim h2n hrows D₀ R x'
      (hx'.mono fun _ h => ⟨h.1, h.2.2⟩))

end RicciFlow.Bamler.Structure
