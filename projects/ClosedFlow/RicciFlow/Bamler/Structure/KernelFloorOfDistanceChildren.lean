/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorChildren

/-! # The kernel floor at bounded distance, split by Chapman–Kolmogorov

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131 (`SYNChangeBaseConv`); Bamler II (arXiv:2008.09298v2) Theorem 9.31 and the full
support of `𝔽`-limits; Perelman's differential Harnack inequality for the local floor.

The frozen `KernelFloorOfDistanceStatement` (`CentredBaseKernelFloorChildren.lean`) is closed
here by `kernelFloorOfDistance_of_children` over two generic children about one `LimitRow`:

* `KernelFloorOfDistanceLocalStatement` (**short-gap local floor**): at a point `(x, t)` of
  curvature radius `≥ r`, the kernel based at any `(y, t + 2η)` with `d_{t+2η}(x, y) < ρ` is at
  least `c` at `(x, t + σ)`, `|σ| ≤ η`. Positivity: Perelman's Harnack inequality along a short
  chart curve, as in Lane C's `kernel_chart_lower_of_rowGen` (constant
  `kernelHarnackRowConstantGen_pos`), after parabolic rescaling;
* `KernelFloorOfDistanceMassStatement` (**ball mass**): with the hypotheses of the parent,
  `ν_{x₀, t₀; t + ε}(B_{t+ε}(x, ρ)) ≥ m > 0` for `0 < ε ≤ min(τ₁/2, r²/4)`. Positivity: the
  full support of `𝔽`-limits and the strong maximum principle (compactness); it keeps the whole
  full-support content of the parent.

The glue `ofReal_mul_measure_le_kernel` (proved here from the reproduction formula
`IsEvolvingHeatKernel.composition`) gives
`K(x₀, t₀; x, s) ≥ ∫_B K(x₀, t₀; y, t') K(y, t'; x, s) dV_{t'}(y) ≥ c · ν_{x₀, t₀; t'}(B)`.
The resulting floor is `κ = c · m`, positive as a product of the two children's constants.

## Refute verdict for the parent (adversarial)

True as stated. A `LimitRow` is closed but need not be connected; the extended distance in a
lower integral against the probability `ν_{x₀, t₀; t}` is `⊤` unless `x` lies in the component
carrying the mass (that of `x₀`), so disconnected rows do not escape. `K` is pinned by
`IsEvolvingHeatKernelOn` on the carrier, and every time read (`t + σ`, `t + 2η`, `t₀`) lies in
`[t₀ - 2τ₂, t₀]` with `t + σ < t + 2η < t₀` once `η ≤ τ₁/4`, so no junk value is read. The
curvature radius is two-sided (`IsParabolicBoundRadius`), so the later times `t + σ`, `σ > 0`,
stay in the controlled window once `η ≤ r²/8`. Static flat `T⁴`: the kernel dominates the
Euclidean Gaussian, `d(x, x₀) ≤ D + C√τ₂`, and all three statements hold explicitly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : MeasurableSpace Z.M := borel _
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : BorelSpace Z.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child A: the short-gap local kernel floor at curvature radius `≥ r`** (Perelman's
differential Harnack inequality along a short curve; Bamler III, proof of `Lem_improve_rrm_10`).

For `r > 0` there is `η₀ > 0` such that for every `η ∈ (0, η₀]` there are `ρ, c > 0` with: for
every limit row `Z`, point `(x, t)` with `[t - η, t + 2η]` in the domain and `r_Rm(x, t) ≥ r`,
every `y` with `d_{t+2η}(x, y) < ρ` and every `σ ∈ [-η, η]`, `K(y, t + 2η; x, t + σ) ≥ c`.

*Positivity source and discharge.* Lane C's `kernel_chart_lower_of_rowGen`
(`HLimGenKernelHarnack.lean`), constant `kernelHarnackRowConstantGen n Λ η' ρ'` (positive by
`kernelHarnackRowConstantGen_pos`). After parabolic rescaling by `λ⁻² = 8 · 3η` about the pole
time `T = t + 2η`, the gap `t + 2η - (t + σ) ∈ [η, 3η]` becomes `-σ' ∈ [1/24, 1/8]`; a chart
`χ` centred at `y` (for instance `exp_y` at time `T`) with `x ∈ χ(B̄(0, ρ'))` satisfies
`χ^* g_s ≤ 2 δ` and `R ≤ Λ` (rescaled `R ≤ 4 r⁻²`) on `[T - 1/8, T]`, from
`|Rm| ≤ r⁻²` on `B_t(x, r) × [t - r², t + r²]` (two-sided), once `η₀` is small against `r²`
and `ρ` small against `r`. A row-level (rather than `ClosedUnitRicciSource`) port of C's
lemma and that chart are the remaining inputs.

*Refute notes.* Only the regular part of the flow near `x` and the kernel on
`[t - η, t + 2η] ⊆` carrier are read; non-collapsing is not needed (Harnack uses only `R ≤ Λ`
and the chart's metric upper bound). Static flat `ℝ⁴`/`T⁴`: `K ≥ (12πη)^{-2} e^{-ρ²/(4η)}`. -/
def KernelFloorOfDistanceLocalStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ r : ℝ, 0 < r → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (x : Z.M) (t : ℝ),
        Icc (t - η) (t + 2 * η) ⊆ Z.D.carrier →
        ENNReal.ofReal r ≤ curvatureRadius Z.S x t →
        ∀ y : Z.M, riemannianEDistOf (Z.S.base.metric (t + 2 * η)) x y < ENNReal.ofReal ρ →
        ∀ σ ∈ Icc (-η) η, c ≤ Z.K y (t + 2 * η) x (t + σ)

variable (E) in
/-- **Child B: the conjugate measure gives a ball around a regular point at bounded distance a
uniform positive mass** (Bamler II Theorem 9.31 and full support of `𝔽`-limits; Bamler III,
paper line 7131).

For every `Y, A, D`, `r > 0`, gap range `0 < τ₁ ≤ τ₂`, shift `0 < ε` with `2ε ≤ τ₁` and
`4ε ≤ r²`, and radius `ρ > 0`, there is `m > 0` such that, with the hypotheses of the parent,
`ν_{x₀, t₀; t + ε}({y : d_{t+ε}(x, y) < ρ}) ≥ m`.

*Positivity source.* This frozen child; its proof is the contradiction-and-compactness argument
of the parent's docstring: along counterexamples pass to an `𝔽`-limit (entropy bound); the
`W₁` bound puts `xᵢ` within the correspondence at time `tᵢ`, `r_Rm ≥ r` (two-sided) makes the
limit point regular with a parabolic neighbourhood of size `~ r` containing the time
`t∞ + ε` (`ε ≤ r²/4`) and the balls; smooth convergence of the densities there and the full
support of `ν∞_{t∞ + ε}` (strong maximum principle) give a positive limit mass.

*Refute notes.* `t + ε ≤ t₀ - τ₁/2 < t₀`, so the measure is the kernel density, not Dirac.
Without `4ε ≤ r²` it would fail: a neck at `x` pinching between `t` and `t + ε` gives the
ball a vanishing mass. Static flat: an explicit Gaussian lower bound. -/
def KernelFloorOfDistanceMassStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (Y A D r τ₁ τ₂ ε ρ : ℝ), 0 < r → 0 < τ₁ → τ₁ ≤ τ₂ → 0 < ε → 2 * ε ≤ τ₁ →
    4 * ε ≤ r ^ 2 → 0 < ρ → ∃ m : ℝ, 0 < m ∧
    ∀ (Z : LimitRow.{u} E Y) (x₀ : Z.M) (t₀ : ℝ) (x : Z.M) (t : ℝ),
      Icc (t₀ - 2 * τ₂) t₀ ⊆ Z.D.carrier →
      t₀ - t ∈ Icc τ₁ τ₂ →
      -A ≤ pointedNashEntropy Z.S.base.metric Z.K (t₀ - 2 * τ₂) t₀ x₀ →
      ENNReal.ofReal r ≤ curvatureRadius Z.S x t →
      ∫⁻ y, riemannianEDistOf (Z.S.base.metric t) x y
          ∂conjugateKernelMeasure Z.S.base.metric Z.K t₀ x₀ t ≤ ENNReal.ofReal D →
      ENNReal.ofReal m ≤ conjugateKernelMeasure Z.S.base.metric Z.K t₀ x₀ (t + ε)
        {y | riemannianEDistOf (Z.S.base.metric (t + ε)) x y < ENNReal.ofReal ρ}

/-! ## The Chapman–Kolmogorov glue -/

/-- **Chapman–Kolmogorov lower bound.** For `s < t' < t₀` in the domain, a measurable set `B`
on which `K(·, t'; x, s) ≥ c` satisfies `c · ν_{x₀, t₀; t'}(B) ≤ K(x₀, t₀; x, s)`. -/
theorem ofReal_mul_measure_le_kernel [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (x₀ x : Z.M) {t₀ t' s c : ℝ} (hst : s < t') (ht : t' < t₀)
    (hcar : Icc s t₀ ⊆ Z.D.carrier) {B : Set Z.M} (hB : MeasurableSet B) (hc : 0 ≤ c)
    (hfl : ∀ y ∈ B, c ≤ Z.K y t' x s) :
    ENNReal.ofReal c * conjugateKernelMeasure Z.S.base.metric Z.K t₀ x₀ t' B ≤
      ENNReal.ofReal (Z.K x₀ t₀ x s) := by
  have hK : IsEvolvingHeatKernel Z.S.base.metric s t₀ Z.K :=
    Z.kernel s t₀ (hst.trans ht) hcar
  have hrep := hK.composition s t' t₀ le_rfl hst ht le_rfl x₀ x
  have hp1 : ∀ z, 0 < Z.K x₀ t₀ z t' := fun z =>
    hK.positive t' t₀ hst.le ht le_rfl x₀ z
  have hp2 : ∀ z, 0 < Z.K z t' x s := fun z =>
    hK.positive s t' le_rfl hst ht.le z x
  have hint : Integrable (fun z => Z.K x₀ t₀ z t' * Z.K z t' x s)
      (sliceVolume Z.S.base.metric t') :=
    Integrable.of_integral_ne_zero
      (by rw [← hrep]; exact (hK.positive s t₀ le_rfl (hst.trans ht) le_rfl x₀ x).ne')
  rw [conjugateKernelMeasure_of_lt _ _ ht, withDensity_apply _ hB, hrep,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z => (mul_pos (hp1 z) (hp2 z)).le),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ z in B, ENNReal.ofReal c * ENNReal.ofReal (Z.K x₀ t₀ z t')
        ∂sliceVolume Z.S.base.metric t'
      ≤ ∫⁻ z in B, ENNReal.ofReal (Z.K x₀ t₀ z t' * Z.K z t' x s)
        ∂sliceVolume Z.S.base.metric t' := by
        refine setLIntegral_mono' hB fun z hz => ?_
        rw [← ENNReal.ofReal_mul hc, mul_comm c]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hfl z hz) (hp1 z).le)
    _ ≤ _ := setLIntegral_le_lintegral B _

/-! ## The closure -/

/-- **`KernelFloorOfDistanceStatement` over the local floor and the ball mass.** -/
theorem kernelFloorOfDistance_of_children
    (hA : KernelFloorOfDistanceLocalStatement.{u} E)
    (hB : KernelFloorOfDistanceMassStatement.{u} E) :
    KernelFloorOfDistanceStatement.{u} E := by
  intro hdim Y A D r τ₁ τ₂ hr hτ₁ hτ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η₀, hη₀, hloc⟩ := hA hdim r hr
  set η : ℝ := min η₀ (min (τ₁ / 4) (r ^ 2 / 8)) with hηdef
  have hr2 : 0 < r ^ 2 := by positivity
  have hη : 0 < η := lt_min hη₀ (lt_min (by linarith) (by linarith))
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  have hητ : η ≤ τ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ r ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ, c, hc, hfl⟩ := hloc η hη hηη₀
  obtain ⟨m, hm, hmass⟩ := hB hdim Y A D r τ₁ τ₂ (2 * η) ρ hr hτ₁ hτ (by linarith)
    (by linarith) (by linarith) hρ
  refine ⟨η, hη, c * m, mul_pos hc hm, ?_⟩
  intro Z x₀ t₀ x t hcar hgap hent hrad hdist σ hσ
  have hcarL : Icc (t - η) (t + 2 * η) ⊆ Z.D.carrier :=
    (Icc_subset_Icc (by linarith [hgap.2]) (by linarith [hgap.1])).trans hcar
  have hcarG : Icc (t + σ) t₀ ⊆ Z.D.carrier :=
    (Icc_subset_Icc (by linarith [hgap.2, hσ.1]) le_rfl).trans hcar
  have hBm : MeasurableSet
      {y | riemannianEDistOf (Z.S.base.metric (t + 2 * η)) x y < ENNReal.ofReal ρ} :=
    (isOpen_lt (continuous_riemannianEDistOf _ x) continuous_const).measurableSet
  have hglue := ofReal_mul_measure_le_kernel Z x₀ x (t₀ := t₀) (t' := t + 2 * η)
    (s := t + σ) (by linarith [hσ.2]) (by linarith [hgap.1]) hcarG hBm hc.le
    (fun y hy => hfl Y Z x t hcarL hrad y hy σ hσ)
  have hmz := hmass Z x₀ t₀ x t hcar hgap hent hrad hdist
  have hle : ENNReal.ofReal (c * m) ≤ ENNReal.ofReal (Z.K x₀ t₀ x (t + σ)) := by
    rw [ENNReal.ofReal_mul hc.le]
    exact le_trans (by gcongr) hglue
  rcases ENNReal.ofReal_le_ofReal_iff'.mp hle with h | h
  · exact h
  · exact absurd h (not_le.mpr (mul_pos hc hm))

end RicciFlow.Bamler.Structure
