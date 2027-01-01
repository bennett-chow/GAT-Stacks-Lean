/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarPotentialLowerProof

/-! # The far coordinate bound over concentration, second moment and a local Lipschitz bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7262–7276. The frozen target is `WeakBckwdsDevNoExpansionFarCoordBoundStatement`
(`WeakBckwdsDevNoExpansionFarRowProof.lean`): there are `A₀, C₃`, independent of `A` and `R`,
with `Σₐ yᵢₐ(x'ᵢ, tᵢ)² ≤ C₃` eventually along `L`'s indices.

**Paper check.** True as stated (route (i)–(iv) of the target's docstring). Static flat rows:
`yₐ(x'ᵢ, tᵢ) = 0`. With `ν' = ν_{x'ᵢ,Tᵢ; tᵢ}`, the three inputs are:

* `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement` (an existing child of the far
  potential node, `WeakBckwdsDevNoExpansionFarPotentialLowerProof.lean`), used at
  `h = d_{tᵢ}(x'ᵢ, ·)`: `∫ d_{tᵢ}(x'ᵢ, ·) dν' ≤ C₁`, `C₁` before `A`.
* `WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement` (new, row level, no `A`, no `L`):
  `∫ yₐ(·, tᵢ)² dν' ≤ 5` eventually (steps (i)–(ii) of the docstring route).
* `WeakBckwdsDevNoExpansionFarCoordLocalLipStatement` (new): for every `ρ`, eventually along
  `L`, `|yₐ(w, tᵢ) - yₐ(x'ᵢ, tᵢ)| ≤ 2 d_{tᵢ}(x'ᵢ, w)` when `d_{tᵢ}(x'ᵢ, w) ≤ ρ` (step (iii)).

**Proved here (step (iv)).** `sq_le_of_concentration_of_secondMoment`: Chebyshev with
`ρ = 2C₁ + 1` gives `ν'{d ≥ ρ} < 1/2` and `ν'{yₐ² ≥ 20} ≤ 1/4`, so some `w` has `d(x'ᵢ, w) < ρ`
and `yₐ(w)² < 20`; then `yₐ(x'ᵢ)² ≤ 2 yₐ(w)² + 2 (2ρ)² ≤ 40 + 8ρ²`.
`weakBckwdsDevNoExpansionFarCoordBound_of_children` takes `A₀ = max A₀(conc) A₀(lip)` and
`C₃ = (n - 2)(40 + 8 (2C₁ + 1)²)`.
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

/-! ## The new children -/

/-- **Second moment of the splitting coordinates under the far kernels** (Bamler III,
lines 7262–7276, the bound `∫ y² dν_{x'ᵢ} ≤ 4`). For rows with (i)–(v), slices of age
`τᵢ = Tᵢ - tᵢ ∈ [1, 2]`, `R` and points `x'ᵢ` with `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` and
`yᵢ(x'ᵢ, Tᵢ) = 0` eventually, eventually `∫ yᵢₐ(·, tᵢ)² dν_{x'ᵢ,Tᵢ; tᵢ} ≤ 5` for every `a`.

*Why true (route, row level, `ν' = ν_{x'ᵢ,Tᵢ}`).* `□ yₐ² = -2|∇yₐ|²`, so
`∫ yₐ(·, tᵢ)² dν'_{tᵢ} = yₐ(x'ᵢ, Tᵢ)² + 2 ∫_{tᵢ}^{Tᵢ} ∫ |∇yₐ|² dν'_s ds` and the first term is `0`.
`□|∇yₐ|² = -2|∇²yₐ|² ≤ 0`, so `s ↦ ∫ |∇yₐ|² dν'_s` is nonincreasing and the integral is
`≤ 2τᵢ ⨍_{[Tᵢ-4, Tᵢ-3]} ∫ |∇yₐ|² dν'`. By `W₁` monotonicity
(`weakBckwdsDevDist_integral_le_add_dist`), `d_{W₁}^{g_s}(ν_{xᵢ,Tᵢ; s}, ν'_s) ≤ R`, and
`Prop_inheriting_bounds` with `Prop_properties_splitting_map` turns the `εᵢ`-strong splitting at
`(xᵢ, Tᵢ)` into a weighted Gram error `≤ C(R, Y) εᵢ → 0` at `(x'ᵢ, Tᵢ)` on `[Tᵢ - 4, Tᵢ - 3]`.
So the bound is `≤ 2τᵢ (1 + o(1)) ≤ 4 + o(1) ≤ 5` eventually.

*Refute notes.* Static flat `ℝⁿ`, `yₐ = xₐ - x'ₐ`: `∫ yₐ² dν' = 2τᵢ ≤ 4`. Without
`yᵢ(x'ᵢ, Tᵢ) = 0` it fails (shift `x'ᵢ` along `ℝ^{n-2}`). No far hypothesis and no `A` enter.
*Estimate.* 250–300 lines; split the energy identity with monotonicity (heat equation and
Bochner) from the inheritance of the Gram bound. -/
def WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ a : Fin (n - 2),
      ∫ z, y i a (t i) z ^ 2 ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (X i).time (x' i) (t i)) ≤ 5

/-- **The splitting coordinates are `2`-Lipschitz near the far points at the slice** (Bamler
III, lines 7262–7276, step (iii) of the coordinate bound). For a row-maximal cone limit `L`
there is `A₀` such that for `A ≥ A₀`, `R`, far points `x'ᵢ` as in child (1) of the development
and every `ρ`, eventually along `L`'s indices, `|yₐ(w, tᵢ) - yₐ(x'ᵢ, tᵢ)| ≤ 2 d_{tᵢ}(x'ᵢ, w)`
for every `a` and every `w` with `d_{tᵢ}(x'ᵢ, w) ≤ ρ`.

*Why true (route).* For `A ≥ A₀` the concentration child
(`WeakBckwdsDevNoExpansionFarKernelConcentrationStatement`) gives
`∫ d_{tᵢ}(x'ᵢ, ·) dν_{x'ᵢ,Tᵢ; tᵢ} ≤ C₁`; with `W₁` monotonicity, every `w` with
`d_{tᵢ}(x'ᵢ, w) ≤ ρ + 1` has `d_{W₁}^{g_s}(ν_{xᵢ,Tᵢ; s}, ν_{w,tᵢ; s}) ≤ R + C₁ + ρ + 1` for
`s ≤ tᵢ`. `Prop_inheriting_bounds` gives a weighted Gram error `≤ C(R, ρ, Y) εᵢ → 0` at
`(w, tᵢ)`, and `□|∇yₐ|² ≤ 0` gives `|∇yₐ|²(w, tᵢ) ≤ ∫ |∇yₐ|² dν_{w,tᵢ; s} ≤ 1 + o(1)`, uniformly
on `B(x'ᵢ, tᵢ, ρ + 1)`. Integrating along a curve from `x'ᵢ` of length `< d + δ`, inside that
ball, gives the Lipschitz bound with constant `2` eventually.

*Refute notes.* Static flat rows: `yₐ` affine with `|∇yₐ| = 1`. `ρ` comes after `A` and `R`, so
no uniformity in `ρ` is claimed. The far hypotheses enter only through the concentration
(`C₁` fixed before `A`). *Estimate.* About 250 lines (inheritance at nearby poles, the
subsolution bound, and the curve integration). -/
def WeakBckwdsDevNoExpansionFarCoordLocalLipStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ (a : Fin (n - 2)) (w : (X (L.subsequence i)).data.M),
      weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) (x' (L.subsequence i)) w ≤
          ρ →
        |y (L.subsequence i) a (t (L.subsequence i)) w -
            y (L.subsequence i) a (t (L.subsequence i)) (x' (L.subsequence i))| ≤
          2 * weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i))
            (x' (L.subsequence i)) w

/-! ## Step (iv): Chebyshev -/

/-- **Chebyshev step (iv).** On a probability space, if `d ≥ 0` has mean `≤ C₁`, `f²` has
mean `≤ 5`, `2C₁ < ρ` and `|f(w) - v| ≤ 2 d(w)` whenever `d(w) ≤ ρ`, then `v² ≤ 40 + 8ρ²`. -/
theorem sq_le_of_concentration_of_secondMoment {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (d f : α → ℝ) {v C₁ ρ : ℝ}
    (hd0 : ∀ w, 0 ≤ d w) (hdi : Integrable d ν) (hdC : ∫ w, d w ∂ν ≤ C₁) (hρ : 2 * C₁ < ρ)
    (hfi : Integrable (fun w => f w ^ 2) ν) (hf5 : ∫ w, f w ^ 2 ∂ν ≤ 5)
    (hlip : ∀ w, d w ≤ ρ → |f w - v| ≤ 2 * d w) :
    v ^ 2 ≤ 40 + 8 * ρ ^ 2 := by
  have hC₁ : 0 ≤ C₁ := (integral_nonneg hd0).trans hdC
  have hρ0 : 0 < ρ := by linarith
  have h1 : ρ * ν.real {w | ρ ≤ d w} ≤ C₁ :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hd0) hdi ρ).trans hdC
  have h2 : 20 * ν.real {w | 20 ≤ f w ^ 2} ≤ 5 :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun w => sq_nonneg (f w))
      hfi 20).trans hf5
  have hA : ν.real {w | ρ ≤ d w} < 1 / 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hρ0.le]
  obtain ⟨w, hw⟩ : ∃ w, w ∉ {w | ρ ≤ d w} ∪ {w | 20 ≤ f w ^ 2} := by
    by_contra hc
    push Not at hc
    have hU := measureReal_union_le (μ := ν) {w | ρ ≤ d w} {w | 20 ≤ f w ^ 2}
    rw [eq_univ_of_forall hc, probReal_univ] at hU
    linarith
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hw
  have hl : |f w - v| ≤ 2 * ρ := (hlip w hw.1.le).trans (by linarith [hw.1])
  have hsq : (f w - v) ^ 2 ≤ (2 * ρ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  nlinarith [sq_nonneg (f w + (f w - v))]

/-- **The row form of step (iv).** At a row slice inside the kernel window and the smooth
window of `y`, the concentration, the second moment and the local Lipschitz bound give
`Σₐ yₐ(p, s)² ≤ (n - 2)(40 + 8 (2C₁ + 1)²)`. -/
theorem weakBckwdsDevFarCoord_sum_sq_le {n : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin (n - 2) → ℝ → X.data.M → ℝ) {s C₁ : ℝ} {p : X.data.M}
    (has : X.kernelStart ≤ s) (hsT : s ≤ X.time) (hy : ∀ a, Continuous (y a s))
    (hconc : ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) →
      ∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s) ≤ h p + C₁)
    (hmom : ∀ a, ∫ z, y a s z ^ 2
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s) ≤ 5)
    (hlip : ∀ a w, weakBckwdsDevDist X s p w ≤ 2 * C₁ + 1 →
      |y a s w - y a s p| ≤ 2 * weakBckwdsDevDist X s p w) :
    ∑ a, y a s p ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * (40 + 8 * (2 * C₁ + 1) ^ 2) := by
  let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
  have := X.isKernel.isProbabilityMeasure_conjugate has hsT le_rfl p
  set ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s
  have hdc : Continuous (fun w => dist p w) := continuous_const.dist continuous_id
  have hdi : Integrable (fun w => dist p w) ν :=
    hdc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdC : ∫ w, dist p w ∂ν ≤ C₁ := by
    have h := hconc (fun w => dist p w) fun a b => by
      change |dist p a - dist p b| ≤ dist a b
      rw [dist_comm p a, dist_comm p b]
      exact abs_dist_sub_le a b p
    simpa only [dist_self, zero_add] using h
  have hrow : ∀ a, y a s p ^ 2 ≤ 40 + 8 * (2 * C₁ + 1) ^ 2 := by
    intro a
    have hfi : Integrable (fun w => y a s w ^ 2) ν :=
      ((hy a).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact sq_le_of_concentration_of_secondMoment ν (fun w => dist p w) (y a s)
      (fun w => dist_nonneg) hdi hdC (by linarith) hfi (hmom a) (hlip a)
  calc ∑ a, y a s p ^ 2 ≤ ∑ _a : Fin (n - 2), (40 + 8 * (2 * C₁ + 1) ^ 2) :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = ((n - 2 : ℕ) : ℝ) * (40 + 8 * (2 * C₁ + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionFarCoordBoundStatement` over the concentration, second-moment
and local Lipschitz children.** With `A₁, C₁` from the concentration child and `A₂` from the
Lipschitz child (at `ρ = 2C₁ + 1`), `A₀ = max A₁ A₂` and
`C₃ = (n - 2)(40 + 8 (2C₁ + 1)²)`; the bound is `weakBckwdsDevFarCoord_sum_sq_le` at
`k = L.subsequence i`. -/
theorem weakBckwdsDevNoExpansionFarCoordBound_of_children
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E)
    (hmom : WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement.{u} E)
    (hlip : WeakBckwdsDevNoExpansionFarCoordLocalLipStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, C₁, hC⟩ := hconc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, hLip⟩ := hlip n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ A₂, ((n - 2 : ℕ) : ℝ) * (40 + 8 * (2 * C₁ + 1) ^ 2),
    fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hM := hmom n hdim h2n Y X D ε y U ψ hrows t ht R x'
    (hx'.mono fun i hi => ⟨hi.1, hi.2.2⟩)
  have hwin : ∀ᶠ i in atTop, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time ∧
      ∀ a, Continuous (y i a (t i)) := by
    filter_upwards [hrows.window_tendsto.eventually_ge_atTop 2] with i hi
    have h1 := (ht i).1
    have h2 := (ht i).2
    have h3 := hrows.kernel_start i
    refine ⟨by linarith, by linarith, fun a => ?_⟩
    have hc := (hrows.smooth i a).continuousOn
    have hf : Continuous (fun z : (X i).data.M => ((t i, z) : ℝ × (X i).data.M)) := by
      fun_prop
    exact continuousOn_univ.mp
      (hc.comp hf.continuousOn fun z _ => ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)
  filter_upwards [hC A ((le_max_left _ _).trans hA) R x' hx',
    hLip A ((le_max_right _ _).trans hA) R x' hx' (2 * C₁ + 1),
    hσ.eventually hM, hσ.eventually hwin] with i hci hli hmi hwi
  exact weakBckwdsDevFarCoord_sum_sq_le (X (L.subsequence i)) (y (L.subsequence i))
    hwi.1 hwi.2.1 hwi.2.2 hci hmi (hli · ·)

end RicciFlow.Bamler.Structure
