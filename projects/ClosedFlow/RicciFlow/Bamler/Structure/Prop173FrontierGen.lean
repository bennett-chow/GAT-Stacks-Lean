/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173StatementGen
import RicciFlow.Bamler.Structure.ConeLimitEngineConePrime
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Proposition 17.3 in dimension `n`: the first layer of the reduction

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_eps_reg_codim_4_weaker`
(statement lines 6003–6009), "Proof of the main proposition" (lines 7299–7346), with
`Lem_curv_bound_slice` (line 6981), `Lem_improve_rrm_10` (lines 7078–7150) and
`Prop_eps_reg_codim_2` (line 5862).

This file reduces the frozen `Prop173StatementGen E n` to named general-`n` children. It
mirrors the four-dimensional reduction (`prop173_of_children`, `selectedFiberConeLink_of_children`,
`prop173_frontier_codimTwoGen_chart_staged`). The `ℝ²` split factor becomes `ℝ^{n-2}`
(`Fin (n - 2)` coordinates, cone model `ℝ × ℝ × ℝ^{n-2}` in polar coordinates
`(θ, r, u)`, Gaussian factor `(4πτ)^{-n/2}`). The link length argument
`2π ≤ ℓ ≤ 2π e^{W∞}` does not depend on the dimension.

Proved here:

* `exists_splitStaticSelfsimilar_counterexample_sequenceGen`: failure gives counterexample
  rows with tolerances tending to zero;
* `nSplitConeMeasure_univ`: the Gaussian mass of one cone sector is `ℓ e^{-W} / (2π)` in every
  dimension;
* `NSplitConeLinkCharts.length_le`, `NormalizedSplitRowsGen.exists_entropy_gap`;
* `selectedFiberConeLinkGen_of_children` (the cone-link contradiction);
* `prop173StatementGen_of_children` (the top layer);
* `epsRegCodimTwoDomain_frontierGenN` (`Prop_eps_reg_codim_2` from the three generic §16
  children in every dimension `n ≥ 1`);
* `prop173StatementGen_frontier` (the frontier composition);
* compatibility at `n = 4` for the normalized rows, the normalization child (proved at
  `n = 4`) and the entropy gap child (proved at `n = 4`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Counterexample rows with `k` strong coordinates -/

/-- One genuine bad row for Proposition 17.3 at unit scale with `k` strong coordinates
(Bamler III, `RF-30-arxiv-2.tex`, line 7303, with `k = n - 2`). -/
structure UnitSplitStaticSelfsimilarCounterexampleGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (A : ℝ) where
  /-- The actual positive tolerance. -/
  tolerance : ℝ
  /-- Tolerance is positive. -/
  positive : 0 < tolerance
  /-- The time windows are physical. -/
  small : tolerance < 1
  /-- The actual closed source. -/
  source : ClosedUnitRicciSource.{u} E
  /-- The supplied kernel slab includes the splitting window. -/
  kernel_start_before : source.kernelStart ≤ splittingStart source.time tolerance 1
  /-- The entropy budget. -/
  entropy_lower : -A ≤ source.entropy
  /-- `k` strong coordinates. -/
  split : source.kSplit k tolerance
  /-- Staticity on the same row. -/
  static : source.almostStatic tolerance
  /-- Selfsimilarity on the same row. -/
  selfsimilar : source.almostSelfsimilar tolerance
  /-- Failure of the radius lower bound. -/
  bad_radius : source.radius < ENNReal.ofReal tolerance

/-- Failure of the unit statement with `k` coordinates produces counterexamples at strictly
decreasing tolerances tending to zero. -/
theorem exists_splitStaticSelfsimilar_counterexample_sequenceGen {k : ℕ} {A : ℝ}
    (hfail : ¬ UnitSplitStaticSelfsimilarRadiusBoundGen.{u} E k A) :
    ∃ X : ℕ → UnitSplitStaticSelfsimilarCounterexampleGen.{u} E k A,
      StrictAnti (fun i => (X i).tolerance) ∧
      Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) := by
  classical
  have hpick (b : ℝ) (hb : 0 < b) :
      ∃ X : UnitSplitStaticSelfsimilarCounterexampleGen.{u} E k A, X.tolerance ≤ b := by
    by_contra hnone
    apply hfail
    refine ⟨min b (1 / 2), lt_min hb (by norm_num), ?_⟩
    intro η hη X ha hN hs ht hss
    by_contra hr
    apply hnone
    refine ⟨⟨η, hη.1, (hη.2.trans (min_le_right _ _)).trans_lt (by norm_num),
      X, ha, hN, hs, ht, hss, lt_of_not_ge hr⟩, ?_⟩
    exact hη.2.trans (min_le_left _ _)
  let pick (b : ℝ) (hb : 0 < b) := (hpick b hb).choose
  have hpick_le (b : ℝ) (hb : 0 < b) : (pick b hb).tolerance ≤ b :=
    (hpick b hb).choose_spec
  let X : ℕ → UnitSplitStaticSelfsimilarCounterexampleGen.{u} E k A :=
    Nat.rec (pick (1 / 2) (by norm_num)) (fun i prev =>
      pick (min (prev.tolerance / 2) (1 / ((i : ℝ) + 3)))
        (lt_min (by linarith only [prev.positive]) (by positivity)))
  have hstep (i : ℕ) : (X (i + 1)).tolerance ≤
      min ((X i).tolerance / 2) (1 / ((i : ℝ) + 3)) := by
    exact hpick_le _ (lt_min (by linarith only [(X i).positive]) (by positivity))
  have hanti : StrictAnti (fun i => (X i).tolerance) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have hle := (hstep i).trans (min_le_left _ _)
    linarith only [hle, (X i).positive]
  have hbound (i : ℕ) : (X i).tolerance ≤ 1 / ((i : ℝ) + 2) := by
    cases i with
    | zero =>
      simpa only [X, Nat.rec_zero, Nat.cast_zero, zero_add] using
        hpick_le (1 / 2) (by norm_num)
    | succ i =>
      convert (hstep i).trans (min_le_right _ _) using 1
      norm_num [Nat.cast_add]
      ring
  have hlimit : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (X i).positive.le) hbound
  exact ⟨X, hanti, hlimit⟩

/-! ## Normalized rows with `k` coordinates -/

/-- Normalized rows with `k` strong coordinates: pole time `0`, regular kernel slab, one
entropy budget, `k` strong coordinates, staticity and selfsimilarity at tolerances tending
to zero. At `k = 2` this is `NormalizedTwoSplitRows` (`normalizedSplitRowsGen_two_iff`). -/
structure NormalizedSplitRowsGen (k : ℕ) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) : Prop where
  time_eq : ∀ i, (X i).time = 0
  tolerance_pos : ∀ i, 0 < δ i
  tolerance_tendsto : Tendsto δ atTop (𝓝 0)
  tolerance_le : ∀ i, δ i ≤ 1 / 4
  kernel_start : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1
  regular : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular
  entropy : ∀ i, -A ≤ (X i).entropy
  split : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
    0 (δ i) 1 (X i).data.basepoint (y i)
  selfsimilar : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
    0 (δ i) 1 (X i).data.basepoint
  static : ∀ i, (X i).almostStatic (δ i)

/-- **Compatibility at `k = 2`.** -/
theorem normalizedSplitRowsGen_two_iff {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} :
    NormalizedSplitRowsGen 2 A X δ y ↔ NormalizedTwoSplitRows A X δ y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩⟩

/-- The fiber `{x | y(t, x) = a}` of the coordinates at time `t`. -/
def splitFiber {M : Type*} {k : ℕ} (y : Fin k → ℝ → M → ℝ) (t : ℝ) (a : Fin k → ℝ) :
    Set M :=
  {x | ∀ j, y j t x = a j}

/-! ## Children of the top layer -/

/-- **Child (normalization), dimension `n`.** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker`, line 7302 ("without loss of generality `r = 1` and
`t_0 = 0`"). As `TwoSplitInteriorPoleNormalizationStatement` with `n - 2` coordinates: a
sequence of counterexamples with tolerances tending to zero is replaced by normalized rows on
the same original solutions (budget `A + 1`) with radius below the new tolerance.

Why true: the four-dimensional statement is proved (`twoSplitInteriorPoleNormalization`) by
moving to earlier regular poles and regaining selfsimilarity by the uniform selfsimilar-scale
count; no step uses the number of coordinates or the dimension beyond `finrank ≠ 0`.
At `n = 4` it is proved below (`splitInteriorPoleNormalizationGen_four`). -/
def SplitInteriorPoleNormalizationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (Z : ℕ → UnitSplitStaticSelfsimilarCounterexampleGen.{u} E (n - 2) A),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∃ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
      (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
      NormalizedSplitRowsGen (n - 2) (A + 1) X δ y ∧ ∀ i, (X i).radius < ENNReal.ofReal (δ i)

/-- **Child (curvature floor on selected slices), dimension `n`.** Bamler III,
`Lem_curv_bound_slice` (line 6981) as used in the proof of `Prop_eps_reg_codim_4_weaker`
(lines 7333–7336): there are vectors `a_i ∈ [-1, 1]^{n-2}` and times `t'_i ∈ [-2, -1]` such
that for every `F` and late `i`, every point of `y_i(·, t'_i)⁻¹(a_i)` with `f_i ≤ F` has
`r_Rm ≥ σ(Y, F)`.

Why true: this is the sequential form of `Lem_curv_bound_slice`, whose proof (Slicing Theorem,
point picking, `Lem_improve_rrm_10`) works with `n - 2` coordinates and two-dimensional
fibers in every dimension. In dimension four it is the composite of steps 3–6 of
`prop173_of_children` (transverse disks, the fiber selector with stopping parameters below a
ceiling, the slice charts and `SelectedFiberFactorTenStatement`). The conclusion is
non-vacuous on flat rows (there `r_Rm = ∞`). -/
def SelectedFiberFloorStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∃ (t : ℕ → ℝ) (a : ℕ → Fin (n - 2) → ℝ),
    (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) ∧ (∀ i j, a i j ∈ Icc (-1 : ℝ) 1) ∧
    ∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ F →
      ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (t i)

/-- **Child (low dimensions).** In dimension at most one the Riemann tensor vanishes
identically (it is antisymmetric in its first two slots), so every parabolic radius is
admissible and the curvature radius at the pole is `⊤`. This disposes of `n ≤ 1`, where
`n - 2 = 0` in `ℕ` and the cone model below does not apply. -/
def LowDimensionRadiusTopStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E ≤ 1 → ∀ X : ClosedUnitRicciSource.{u} E, X.radius = ⊤

/-! ## The cone model `C(S¹_ℓ) × ℝ^k` in polar coordinates -/

/-- Polar coordinates `(θ, r, u)` on the cone product `C(S¹_ℓ) × ℝ^k`. -/
abbrev NSplitConeModel (k : ℕ) : Type := ℝ × ℝ × EuclideanSpace ℝ (Fin k)

/-- The flat cone metric `dr² + r² dθ² + |du|²` as a quadratic form at `p`. -/
def nSplitConeQuadratic {k : ℕ} (p v : NSplitConeModel k) : ℝ :=
  v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2

/-- The limit potential `W + (r² + |u|²) / (4τ)` (`eq_q_i_f_i_y_i_j_codim_3`). -/
def nSplitConePotential {k : ℕ} (W τ : ℝ) (p : NSplitConeModel k) : ℝ :=
  W + (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * τ)

/-- The Gaussian macro density `(4πτ)^{-(k+2)/2} e^{-f∞} r` on the fundamental sector
`θ ∈ [0, ℓ)`, `r > 0`. -/
def nSplitConeDensity (k : ℕ) (ℓ W τ : ℝ) (p : NSplitConeModel k) : ℝ :=
  (Ico 0 ℓ).indicator 1 p.1 *
    ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-nSplitConePotential W τ p) *
      max p.2.1 0)

/-- The Gaussian macro measure of one link circle's cone sector. -/
def nSplitConeMeasure (k : ℕ) (ℓ W τ : ℝ) : Measure (NSplitConeModel k) :=
  volume.withDensity fun p => ENNReal.ofReal (nSplitConeDensity k ℓ W τ p)

/-- The Gaussian integral `∫_{ℝ^k} e^{-|u|²/(4τ)} du = (4πτ)^{k/2}`. -/
theorem lintegral_exp_neg_div_sq_norm_euclidean (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ u : EuclideanSpace ℝ (Fin k), ENNReal.ofReal (Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2)) =
      ENNReal.ofReal ((4 * Real.pi * τ) ^ ((k : ℝ) / 2)) := by
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin k)) hb
  rw [finrank_euclideanSpace_fin] at hI
  have hbase : Real.pi / (4 * τ)⁻¹ = 4 * Real.pi * τ := by
    rw [div_inv_eq_mul]
    ring
  rw [hbase] at hI
  have hpos : 0 < (4 * Real.pi * τ) ^ ((k : ℝ) / 2) := by positivity
  have hint : Integrable fun u : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at hI
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), hI]

/-- **The Gaussian macro mass of one cone sector is `ℓ e^{-W} / (2π)`**, in every dimension
(`eq_volN_codim_4`). -/
theorem nSplitConeMeasure_univ (k : ℕ) {ℓ W τ : ℝ} (hℓ : 0 ≤ ℓ) (hτ : 0 < τ) :
    nSplitConeMeasure k ℓ W τ univ =
      ENNReal.ofReal (ℓ * Real.exp (-W) / (2 * Real.pi)) := by
  have hx : 0 < 4 * Real.pi * τ := by positivity
  have hc : 0 ≤ (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W) := by positivity
  let F1 : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal ((Ico 0 ℓ).indicator 1 θ *
    ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W)))
  let F2 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (max r 0 * Real.exp (-(4 * τ)⁻¹ * r ^ 2))
  let G : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun u => ENNReal.ofReal (Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2))
  have hF1 : Measurable F1 :=
    ((measurable_one.indicator measurableSet_Ico).mul measurable_const).ennreal_ofReal
  have hF2 : Measurable F2 :=
    (by fun_prop : Continuous fun r : ℝ => max r 0 * Real.exp (-(4 * τ)⁻¹ * r ^ 2)).measurable
      |>.ennreal_ofReal
  have hG : Measurable G :=
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2)).measurable.ennreal_ofReal
  have hpt : ∀ p : NSplitConeModel k, ENNReal.ofReal (nSplitConeDensity k ℓ W τ p) =
      F1 p.1 * (F2 p.2.1 * G p.2.2) := by
    intro p
    have hind : 0 ≤ (Ico 0 ℓ).indicator (1 : ℝ → ℝ) p.1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hmax : 0 ≤ max p.2.1 0 := le_max_right _ _
    simp only [F1, F2, G]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [nSplitConeDensity, nSplitConePotential]
    have hexp : Real.exp (-(W + (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * τ))) =
        Real.exp (-W) * Real.exp (-(4 * τ)⁻¹ * p.2.1 ^ 2) *
          Real.exp (-(4 * τ)⁻¹ * ‖p.2.2‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hexp]
    ring
  rw [nSplitConeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hpt]
  have e1 := lintegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin k)))) hF1.aemeasurable
    (g := fun q : ℝ × EuclideanSpace ℝ (Fin k) => F2 q.1 * G q.2)
    ((hF2.comp measurable_fst).mul (hG.comp measurable_snd)).aemeasurable
  have e2 := lintegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin k)))) hF2.aemeasurable hG.aemeasurable
  beta_reduce at e1 e2
  rw [Measure.volume_eq_prod, e1, Measure.volume_eq_prod, e2]
  have h1 : ∫⁻ θ, F1 θ = ENNReal.ofReal ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) *
      Real.exp (-W)) * ENNReal.ofReal ℓ := by
    have : F1 = (Ico 0 ℓ).indicator (fun _ => ENNReal.ofReal
        ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W))) := by
      funext θ
      by_cases hθ : θ ∈ Ico 0 ℓ <;> simp [F1, hθ]
    rw [this, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_zero]
  have h2 : ∫⁻ r, F2 r = ENNReal.ofReal (2 * τ) := lintegral_max_mul_exp_neg_div hτ
  have h3 : ∫⁻ u, G u = ENNReal.ofReal ((4 * Real.pi * τ) ^ ((k : ℝ) / 2)) :=
    lintegral_exp_neg_div_sq_norm_euclidean k hτ
  rw [h1, h2, h3, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow : (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * (4 * Real.pi * τ) ^ ((k : ℝ) / 2) =
      (4 * Real.pi * τ)⁻¹ := by
    rw [← Real.rpow_add hx, show -((k : ℝ) + 2) / 2 + (k : ℝ) / 2 = -1 by ring,
      Real.rpow_neg_one]
  calc (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W) * ℓ *
        (2 * τ * (4 * Real.pi * τ) ^ ((k : ℝ) / 2))
      = ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * (4 * Real.pi * τ) ^ ((k : ℝ) / 2)) *
          Real.exp (-W) * ℓ * (2 * τ) := by ring
    _ = ℓ * Real.exp (-W) / (2 * Real.pi) := by
      rw [hpow]
      field_simp
      ring

/-! ## Cone-link charts with `k` split coordinates -/

/-- Row charts of the cone sector over one link circle of the limit cone `C(N) × ℝ^k`, at
the row times `t i`. Bamler III, `eq_RR_RRp_R_n_2` (line 7316) and
`Thm_limit_from_almost_cone`. As `TwoSplitConeLinkCharts` with the `ℝ²` factor replaced by
`ℝ^k`: the pulled back metrics, coordinates and potentials converge on compact subsets of
`{r > 0}`, and the actual row conjugate measures converge on the fundamental sector against
compactly supported tests. -/
structure NSplitConeLinkCharts {k : ℕ} (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit `W∞` of the row entropies. -/
  entropy : ℝ
  /-- The limit is tied to the given rows. -/
  entropy_converges : Tendsto (fun i => (X (subsequence i)).entropy) atTop (𝓝 entropy)
  /-- The length of the link circle. -/
  length : ℝ
  /-- The link circle has positive length. -/
  length_pos : 0 < length
  /-- The limit age `τ∞ = -t∞`. -/
  age : ℝ
  /-- The limit age is positive. -/
  age_pos : 0 < age
  /-- The row times converge to `-τ∞`. -/
  time_converges : Tendsto (fun i => t (subsequence i)) atTop (𝓝 (-age))
  /-- The charts into the actual row manifolds. -/
  chart : ∀ i, NSplitConeModel k → (X (subsequence i)).data.M
  /-- The charts are periodic in the angle. -/
  periodic : ∀ i (p : NSplitConeModel k), chart i (p.1 + length, p.2) = chart i p
  /-- The open chart domains. -/
  openDomain : ℕ → Set (NSplitConeModel k)
  /-- The chart domains are open. -/
  openDomain_open : ∀ i, IsOpen (openDomain i)
  /-- The chart domains avoid the vertex. -/
  openDomain_subset : ∀ i, openDomain i ⊆ {p | 0 < p.2.1}
  /-- The chart domains exhaust the cone product without its vertex. -/
  exhausts : ∀ K : Set (NSplitConeModel k), IsCompact K → K ⊆ {p | 0 < p.2.1} →
    ∀ᶠ i in atTop, K ⊆ openDomain i
  /-- The charts are smooth on their domains. -/
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) ∞ (chart i) (openDomain i)
  /-- The pulled back row metrics at the row times converge to the flat cone metric. -/
  metric_converges : ∀ K : Set (NSplitConeModel k), IsCompact K → K ⊆ {p | 0 < p.2.1} →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ K, ∀ v : NSplitConeModel k,
      |((X (subsequence i)).data.S.base.metric (t (subsequence i))).inner (chart i p)
          (mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) (chart i) p v)
          (mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) (chart i) p v) -
        nSplitConeQuadratic p v| ≤ ε * ‖v‖ ^ 2
  /-- The splitting coordinates converge to the `ℝ^k` coordinates. -/
  coordinate_converges : ∀ K : Set (NSplitConeModel k), IsCompact K →
    K ⊆ {p | 0 < p.2.1} → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ K, ∀ j : Fin k,
      |y (subsequence i) j (t (subsequence i)) (chart i p) - p.2.2 j| ≤ ε
  /-- The potentials converge to `W∞ + (r² + |u|²) / (4τ∞)`. -/
  potential_converges : ∀ K : Set (NSplitConeModel k), IsCompact K →
    K ⊆ {p | 0 < p.2.1} → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ K,
      |kernelPotential (X (subsequence i)).data.S.base.metric (X (subsequence i)).kernel
          (t (subsequence i)) 0 (X (subsequence i)).data.basepoint (chart i p) -
        nSplitConePotential entropy age p| ≤ ε
  /-- The measurable chart domains in the fundamental sector. -/
  domain : ℕ → Set (NSplitConeModel k)
  /-- They lie in the open chart domains and in the fundamental sector. -/
  domain_subset : ∀ i, domain i ⊆ openDomain i ∩ {p | p.1 ∈ Ico 0 length}
  /-- On the sector each chart is a measurable embedding. -/
  chart_embedding : ∀ i, MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Compact-test convergence of the actual row conjugate measures at the row times. -/
  tests : ∀ h : CompactlySupportedContinuousMap (NSplitConeModel k) ℝ, 0 ≤ h →
    (∀ p, h p ≤ 1) → Tendsto (fun i => ∫ p, h p ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel 0 (X (subsequence i)).data.basepoint
          (t (subsequence i))).comap ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ p, h p ∂nSplitConeMeasure k length entropy age))

/-- **Child (cone-link charts), dimension `n`.** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker` (lines 7303–7316): `𝔽`-convergence of the normalized rows,
`Thm_SS_dimension_bound_limit`, and `Thm_limit_from_almost_cone` with `k = n - 2`, so that
`ℛ ≅ (M'∞ × ℝ^{n-2}) × ℝ₋` with `M'∞` a cone over a compact one-dimensional link `N`. Any
component of `N` is a circle; the charts of its cone sector at the row times are
`NSplitConeLinkCharts`.

Why true: the cited theorems hold in every dimension, and nothing in the cone form depends on
`n` beyond the factor `ℝ^{n-2}`. Non-vacuous on flat rows: flat `ℝⁿ = C(S¹_{2π}) × ℝ^{n-2}`
gives charts with `ℓ = 2π`. Requires `2 ≤ n` (for `n ≤ 1` the model has the wrong dimension). -/
def NSplitConeLinkChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
    Nonempty (NSplitConeLinkCharts X y t)

/-- **Child (level-staged cone-link charts, diagonal form), dimension `n`.** As
`TwoSplitConeLinkChartsStagedStatement'` (`ConeLimitEngineConePrime.lean`): for the level `Δ`
served by the cone-link step, the working assumption and Theorems 15.28(b, a.e.), 15.50
(`k = n - 2`), 15.60 (A), 15.69 and 15.80 (`k = n - 2`, `m = 1`, on the diagonal
`k + Δ = n` only), each at the single level `Δ - 1` in dimension `n`, give
`NSplitConeLinkChartsStatementGen E n`. The use site is `Δ = 3`, so every premise is at
level `2`.

Why true: this is how the source proves the cone form (line 7312 uses Theorem 15.80 with
`k = n - 2 = n - Δ` at `Δ = 2`); in dimension four the corresponding staged statement is
proved over its own children (`twoSplitConeLinkChartsStaged_three'`). -/
def NSplitConeLinkChartsStagedStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n Δ : ℕ) : Prop :=
  WorkingAssumptionStatement.{u} E (Δ - 1) →
  CanonicalSplittingRegularity.{u} n (Δ - 1) →
  Thm1528NullSliceAEStatement.{u} E n (Δ - 1) →
  Thm1550Statement.{u} E n (Δ - 1) (n - 2) →
  Thm1560StaticStatement.{u} E n (Δ - 1) →
  Thm1569Statement.{u} E n (Δ - 1) →
  SplitConeLimitStatementGen'.{u} E n (n - 2) 1 (Δ - 1) →
  NSplitConeLinkChartsStatementGen.{u} E n

/-- **Child (completeness of the limit fibers), dimension `n`.** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker` (lines 7336–7345): points of the selected fibers approach every
point of `Σ∞` (implicit function theorem); the curvature floor on their potential sublevels
makes `Σ∞ ∩ {f∞ ≤ F}` complete, so each link circle has circumference `2π`. Recorded as
`2π ≤ ℓ` for any cone charts at the fiber times.

Why true: the argument takes place in the two-dimensional factor `M'∞` and is independent of
`n`; in dimension four the corresponding statement is proved
(`twoSplitConeLinkCompleteness_of_children` over the proved fiber points and floor chords).
Non-vacuous on flat rows: there `ℓ = 2π`. -/
def NSplitConeLinkCompletenessStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : NSplitConeLinkCharts X y t,
  ∀ a : ℕ → Fin (n - 2) → ℝ, (∀ i j, a i j ∈ Icc (-1 : ℝ) 1) →
  (∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ F →
      ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (t i)) →
  2 * Real.pi ≤ C.length

/-- **Child (entropy gap), dimension `n`.** Bamler I, `HKThmEpsRegularity`, as used at line
7305: a small pole radius forces the entropy below a fixed negative number. Exactly the
conclusion of `exists_negative_entropy_gap_of_actual_almostStatic_bad_radius`, with
`finrank = 4` replaced by `finrank = n ≥ 1`.

Why true: the four-dimensional proof uses the dimension only to supply
`NeZero (finrank ℝ E)` to `exists_entropy_regularity_scale`. At `n = 4` it is proved below
(`negativeEntropyGapGen_four`). -/
def NegativeEntropyGapStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 1 ≤ n →
  ∃ ε η₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧
    ∀ X : ClosedUnitRicciSource.{u} E, ∀ η ∈ Ioo 0 η₀,
      X.kernelStart ≤ X.time - 1 → X.almostStatic η →
      X.radius < ENNReal.ofReal η → X.entropy < -ε

/-! ## The cone-link layer -/

/-- **Entropy gap along normalized rows** with vanishing pole radii. -/
theorem NormalizedSplitRowsGen.exists_entropy_gap {n k : ℕ}
    (hGap : NegativeEntropyGapStatementGen.{u} E n) (hdim : Module.finrank ℝ E = n)
    (hn : 1 ≤ n) {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (h : NormalizedSplitRowsGen k A X δ y)
    (hrad : Tendsto (fun i => (X i).radius) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, (X i).entropy < -ε := by
  obtain ⟨ε, η₀, hε, hη₀, hgap⟩ := hGap hdim hn
  set η : ℝ := min (η₀ / 2) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηη₀ : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ε, hε, ?_⟩
  have h1 := h.tolerance_tendsto.eventually (gt_mem_nhds hη)
  have h2 := hrad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  filter_upwards [h1, h2] with i hδi hri
  have hstart : (X i).kernelStart ≤ (X i).time - 1 := by
    have hk := h.kernel_start i
    have hδ := h.tolerance_le i
    have hpos := h.tolerance_pos i
    have hinv : 4 ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      linarith
    rw [h.time_eq i]
    simp only [splittingStart, one_pow, mul_one] at hk
    linarith
  exact hgap (X i) η ⟨hη, hηη₀⟩ hstart
    (IsAlmostStatic.mono (h.static i) hδi.le hη1) hri

/-- **Link length upper bound** (one-sided `eq_volN_codim_4`), in every dimension. -/
theorem NSplitConeLinkCharts.length_le {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (hrows : NormalizedSplitRowsGen k A X δ y) {t : ℕ → ℝ}
    (ht : ∀ i, t i ∈ Icc (-2 : ℝ) (-1)) (C : NSplitConeLinkCharts X y t) :
    C.length ≤ 2 * Real.pi * Real.exp C.entropy := by
  have hτ := C.age_pos
  have hmass := nSplitConeMeasure_univ k (W := C.entropy) C.length_pos.le hτ
  have : IsFiniteMeasure (nSplitConeMeasure k C.length C.entropy C.age) :=
    ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hle : nSplitConeMeasure k C.length C.entropy C.age univ ≤ 1 := by
    refine measure_univ_le_of_tendsto_compact_tests _ _ 1 (fun i => ?_) C.tests
    set j := C.subsequence i
    have hδ := hrows.tolerance_le j
    have hpos := hrows.tolerance_pos j
    have hinv : 4 ≤ (δ j)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      linarith
    have hk := hrows.kernel_start j
    simp only [splittingStart, one_pow, mul_one] at hk
    have hP := (X j).isKernel.isProbabilityMeasure_conjugate (s := t j) (t := 0)
      (by linarith [(ht j).1]) (by linarith [(ht j).2]) (by rw [hrows.time_eq j])
      (X j).data.basepoint
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      (C.chart_embedding i).comap_apply]
    exact prob_le_one
  rw [hmass, ENNReal.ofReal_le_one, div_le_one (by positivity)] at hle
  calc C.length = C.length * Real.exp (-C.entropy) * Real.exp C.entropy := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 2 * Real.pi * Real.exp C.entropy :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **The cone-link contradiction in dimension `n`** (Bamler III, lines 7305–7346, as a
statement): along normalized rows with vanishing pole radii, no choice of times and values
in `[-2, -1] × [-1, 1]^{n-2}` carries a positive curvature floor on every potential sublevel
of the fibers. Proved below (`selectedFiberConeLinkGen_of_children`). -/
def SelectedFiberConeLinkStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  Tendsto (fun i => (X i).radius) atTop (𝓝 0) →
  ∀ (t : ℕ → ℝ) (a : ℕ → Fin (n - 2) → ℝ),
    (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) → (∀ i j, a i j ∈ Icc (-1 : ℝ) 1) →
  (∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ F →
      ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (t i)) →
  False

/-- **The cone-link contradiction over its three children** (charts, completeness, entropy
gap): `2π ≤ ℓ ≤ 2π e^{W∞}` and `W∞ < 0`. -/
theorem selectedFiberConeLinkGen_of_children {n : ℕ}
    (hCharts : NSplitConeLinkChartsStatementGen.{u} E n)
    (hComplete : NSplitConeLinkCompletenessStatementGen.{u} E n)
    (hGap : NegativeEntropyGapStatementGen.{u} E n) :
    SelectedFiberConeLinkStatementGen.{u} E n := by
  intro hdim hn A X δ y hrows hrad t a ht ha hfloor
  obtain ⟨C⟩ := hCharts hdim hn A X δ y hrows t ht
  have hlow := hComplete hdim hn A X δ y hrows t ht C a ha hfloor
  have hup := C.length_le hrows ht
  obtain ⟨ε, hε, hgap⟩ := hrows.exists_entropy_gap hGap hdim (by omega) hrad
  have hW : C.entropy ≤ -ε := le_of_tendsto C.entropy_converges
    ((C.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  have hexp : Real.exp C.entropy < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

/-! ## The top layer -/

/-- **Proposition 17.3 in dimension `n` over its children** (Bamler III, lines 7302–7346):
counterexample rows, normalization, the curvature floor on selected slices
(`Lem_curv_bound_slice`) and the cone-link contradiction. Dimensions `n ≤ 1` are disposed of
by `LowDimensionRadiusTopStatement`. -/
theorem prop173StatementGen_of_children {n : ℕ}
    (hLow : LowDimensionRadiusTopStatement.{u} E)
    (hNorm : SplitInteriorPoleNormalizationStatementGen.{u} E n)
    (hFloor : SelectedFiberFloorStatementGen.{u} E n)
    (hCone : SelectedFiberConeLinkStatementGen.{u} E n) :
    Prop173StatementGen.{u} E n := by
  intro hdim A
  by_cases hn : 2 ≤ n
  · by_contra hfail
    obtain ⟨Z, -, hZlim⟩ := exists_splitStaticSelfsimilar_counterexample_sequenceGen hfail
    obtain ⟨X, δ, y, hrows, hbad⟩ := hNorm hdim hn A Z hZlim
    have hrad : Tendsto (fun i => (X i).radius) atTop (𝓝 0) := by
      have hupper : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrows.tolerance_tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ => bot_le) (fun i => (hbad i).le)
    obtain ⟨t, a, ht, ha, hfl⟩ := hFloor hdim hn (A + 1) X δ y hrows
    exact hCone hdim hn (A + 1) X δ y hrows hrad t a ht ha hfl
  · refine ⟨1, one_pos, fun η _ X _ _ _ _ _ => ?_⟩
    rw [hLow (by omega) X]
    exact le_top

/-- **Proposition 17.3 in dimension `n` over the cone-link children.** -/
theorem prop173StatementGen_of_coneChildren {n : ℕ}
    (hLow : LowDimensionRadiusTopStatement.{u} E)
    (hNorm : SplitInteriorPoleNormalizationStatementGen.{u} E n)
    (hFloor : SelectedFiberFloorStatementGen.{u} E n)
    (hCharts : NSplitConeLinkChartsStatementGen.{u} E n)
    (hComplete : NSplitConeLinkCompletenessStatementGen.{u} E n)
    (hGap : NegativeEntropyGapStatementGen.{u} E n) :
    Prop173StatementGen.{u} E n :=
  prop173StatementGen_of_children hLow hNorm hFloor
    (selectedFiberConeLinkGen_of_children hCharts hComplete hGap)

/-! ## Compatibility at `n = 4` -/

/-- **The normalization child is proved at `n = 4`**, from `twoSplitInteriorPoleNormalization`. -/
theorem splitInteriorPoleNormalizationGen_four :
    SplitInteriorPoleNormalizationStatementGen.{u} E 4 := by
  intro _ _ A Z hZ
  obtain ⟨X, δ, y, hrows, hbad⟩ := twoSplitInteriorPoleNormalization (E := E) A
    (fun i => ⟨(Z i).tolerance, (Z i).positive, (Z i).small, (Z i).source,
      (Z i).kernel_start_before, (Z i).entropy_lower, (Z i).split, (Z i).static,
      (Z i).selfsimilar, (Z i).bad_radius⟩) hZ
  exact ⟨X, δ, y, normalizedSplitRowsGen_two_iff.mpr hrows, hbad⟩

/-- **The entropy gap child is proved at `n = 4`.** -/
theorem negativeEntropyGapGen_four : NegativeEntropyGapStatementGen.{u} E 4 :=
  fun hdim _ => exists_negative_entropy_gap_of_actual_almostStatic_bad_radius hdim

/-! ## The centred static limit in dimension `n` -/

/-- Intrinsic (path) extended distance in a subset `S`: the infimum of the `g`-lengths of
`C¹` curves `γ` from `x` to `x'` with `γ([0, 1]) ⊆ S`. On a smooth embedded submanifold this
is the distance of the induced Riemannian metric. -/
def subsetPathEDist {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M)
    (x x' : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) (_ : γ 0 = x) (_ : γ 1 = x')
    (_ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S), riemannianPathELength g γ 0 1

/-- The fiber `y(s, ·)⁻¹(a)` is a regular level: the differential of the coordinates is
onto at each of its points. -/
def RegularSplitFiber {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (s : ℝ) (a : Fin k → ℝ) : Prop :=
  ∀ x ∈ splitFiber y s a,
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) (fun x' j => y j s x') x)

/-- The intrinsic fiber floor of `Lem_improve_rrm_10` at scale one, in dimension `n`: `p`
lies on the fiber `y(s, ·)⁻¹(a)`, and every fiber point at intrinsic fiber distance `< D`
from `p` has `r_Rm ≥ 1/2` at time `s`. The dimension-four form is `IntrinsicFiberFloorAt`. -/
def IntrinsicFiberFloorAtGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (s : ℝ) (a : Fin k → ℝ) (p : X.data.M) (D : ℝ) : Prop :=
  p ∈ splitFiber y s a ∧ ∀ p' ∈ splitFiber y s a,
    subsetPathEDist (X.data.S.base.metric s) (splitFiber y s a) p p' < ENNReal.ofReal D →
    ENNReal.ofReal (1 / 2) ≤ curvatureRadius X.data.S p' s

/-- **E2″ in dimension `n`.** `CentredSplitStaticLimit` with the model `ℝ⁴` replaced by `ℝⁿ`:
the centred static split limit of rows at centres `(p i, s i)`, pointed at the limit of the
centres. -/
structure CentredSplitStaticLimitGen (n k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (p : ∀ i, (X i).data.M) (s : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- (a) The limits of the centred entropies at the scales `Λ²`. -/
  entropyScale : ℝ → ℝ
  /-- (a) Convergence of the centred entropies at every scale `Λ ≥ 1`. -/
  entropy_converges : ∀ Λ : ℝ, 1 ≤ Λ →
    Tendsto (fun i => pointedNashEntropy (X (subsequence i)).data.S.base.metric
      (X (subsequence i)).kernel (s (subsequence i) - Λ ^ 2) (s (subsequence i))
      (p (subsequence i))) atTop (𝓝 (entropyScale Λ))
  /-- The regular part of the limit near the centres. -/
  Limit : Type u
  [topology : TopologicalSpace Limit]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
  [smooth : IsManifold (𝓡 n) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 n) Limit
  /-- The limit splitting coordinates. -/
  coordinate : Fin k → Limit → ℝ
  /-- The limit coordinates are smooth. -/
  coordinate_smooth : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)
  /-- The limit of the centres. -/
  basepoint : Limit
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, Limit → (X (subsequence i)).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- Lifts of the centres. -/
  lift : ℕ → Limit
  /-- The lifts are chart preimages of the centres on late rows. -/
  lift_spec : ∀ᶠ i in atTop, lift i ∈ domain i ∧ chart i (lift i) = p (subsequence i)
  /-- The lifts converge to the basepoint. -/
  lift_tendsto : Tendsto lift atTop (𝓝 basepoint)
  /-- Parabolic smooth convergence around the centre times, uniformly in time. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (s (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the splitting coordinates at the centre times. -/
  coordinate_converges : ∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => y (subsequence i) a (s (subsequence i)) (chart i (c.symm z)))
      (fun z => coordinate a (c.symm z))
  /-- (b) The static limit is Ricci flat. -/
  ricci_flat : ∀ x : Limit, metricRicciAt metric x = 0
  /-- (b) Local isometric splitting off `ℝ^k` along the limit coordinates. -/
  local_split : ∀ x : Limit, ∃ V : Set (EuclideanSpace ℝ (Fin (n - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) → Limit,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (n - k)),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (w, 0)) =
          metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (w, 0)))
  /-- (c) Completeness of the fiber component through the basepoint, for the
  limit distance. -/
  fiber_complete : ∀ x : ℕ → Limit,
    (∀ j, x j ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint) →
    (∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf metric (x i) (x j) < ENNReal.ofReal η) →
    ∃ xlim ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint,
      Tendsto x atTop (𝓝 xlim)
  /-- (c) The curvature floor `r_Rm ≥ 1/2` along the fiber component. -/
  fiber_curvature : ∀ x ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint,
    ∀ z, riemannianEDistOf metric x z < ENNReal.ofReal (1 / 2) →
      Real.sqrt (normSq0S metric z 4 (metricRm04At metric z)) ≤ 4

/-- E2″ in dimension `n` together with the last step of `Lem_improve_rrm_10` (line 7150): the
limit of the centred entropies vanishes at every scale. -/
structure CentredSplitStaticEntropyLimitGen (n k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (p : ∀ i, (X i).data.M) (s : ℕ → ℝ)
    extends CentredSplitStaticLimitGen n k X y p s where
  /-- The limit entropies vanish at every scale `Λ ≥ 1`. -/
  entropy_zero : ∀ Λ : ℝ, 1 ≤ Λ → entropyScale Λ = 0

/-- **Child (centred static entropy limit), dimension `n`.** Bamler III, proof of
`Lem_improve_rrm_10` (lines 7101–7150): rows at `r = 1` that are `(n - 2, δᵢ, 1)`-split by
`B(y - y(p))` and `(δᵢ, 1)`-static at the centre `(pᵢ, sᵢ)`, with `δᵢ → 0`, `r_Rm(pᵢ, sᵢ) ≥ 1`
and the intrinsic floor `r_Rm ≥ 1/2` on the fiber ball of radius `Dᵢ → ∞` around `pᵢ` in the
regular fiber `y(sᵢ, ·)⁻¹(aᵢ)`, have a centred static `(n - 2)`-split limit whose centred
entropies vanish at every scale. As `CentredSplitStaticEntropyLimitStatement`, with the
selected two-scalar fiber replaced by its time, value and regularity, and the fiber metric by
the intrinsic path distance. The working assumption at `Δ = 2` is a premise, as in dimension
four.

Why true: the source argument (static split limit, complete flat two-dimensional fiber, the
flat `ℝⁿ` component by non-collapsing, then the blow-down) uses `n` only through the factor
`ℝ^{n-2}`. Non-vacuous on flat rows: the limit is `ℝⁿ` with entropies `0`. -/
def CentredSplitStaticEntropyLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ)
    (a : ℕ → Fin (n - 2) → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) → (∀ i j, a i j ∈ Ioo (-1 : ℝ) 1) →
  (∀ i, Icc (splittingStart (s i) (δ i) 1) (s i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (s i) (δ i) 1) →
  (∀ i, s i + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (s i) (δ i) 1) (s i + 1) ×ˢ univ)) →
  (∀ i j, ∀ s' ∈ Icc (splittingStart (s i) (δ i) 1) (s i + 1), ∀ x,
    HasDerivWithinAt (fun s' => y i j s' x)
      (sliceLaplacian (X i).data.S.base.metric s' (y i j s') x)
      (Icc (splittingStart (s i) (δ i) 1) (s i + 1)) s') →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (s i) (δ i) 1) (s i) (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (s i)) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (s i) (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (s i) (δ i) 1 (p i)) →
  (∀ i, RegularSplitFiber (X i) (y i) (s i) (a i)) →
  (∀ i, IntrinsicFiberFloorAtGen (X i) (y i) (s i) (a i) (p i) (D i)) →
    Nonempty (CentredSplitStaticEntropyLimitGen n (n - 2) X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)))
      p s)

/-- **Remaining mechanical layer (slicing and factor ten), dimension `n`.** The
dimension-four chain from `Prop_eps_reg_codim_2` and the centred entropy limit to the curvature
floor on selected slices: transverse disks, the regular-fiber selector with stopping
parameters below a ceiling, the slice charts (`Prop_Slicing_c`), point picking, the passing
point, `Lem_improve_rrm_10` at `r = 1` and its rescaling (`prop173_frontier_centred` down to
`prop173_of_children`, steps 3–6), with `n - 2` coordinates and two-dimensional fibers.

Why true: each step of `Lem_curv_bound_slice` and `Lem_improve_rrm_10` is dimension-free once
the fiber is the regular level of `n - 2` scalars. -/
def SelectedFiberFloorReductionStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  EpsRegCodimTwoDomainStatement.{u} E → CentredSplitStaticEntropyLimitStatementGen.{u} E n →
    SelectedFiberFloorStatementGen.{u} E n

/-! ## The frontier composition -/

/-- **`Prop_eps_reg_codim_2` on closed unit sources in dimension `n ≥ 1`**, from the three
generic §16 children at `E` (the dimension-four `epsRegCodimTwoDomain_frontierGen` uses
`finrank = 4` only to supply `NeZero`). -/
theorem epsRegCodimTwoDomain_frontierGenN {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 1 ≤ n) (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E n)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E n) :
    EpsRegCodimTwoDomainStatement.{u} E :=
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  epsRegCodimTwoDomain_of_native'
    (nativeCodimTwoRegularity_frontierGen hdim hFlatG hConeLimG hDegG)

/-- **The cone-link charts from the staged statement at its use level `Δ = 3`**, once the
level-`2` premises are supplied. -/
theorem nSplitConeLinkCharts_of_staged {n : ℕ}
    (hStaged : NSplitConeLinkChartsStagedStatementGen'.{u} E n 3)
    (hW : WorkingAssumptionStatement.{u} E 2)
    (hCSR : CanonicalSplittingRegularity.{u} n 2)
    (h1528 : Thm1528NullSliceAEStatement.{u} E n 2)
    (h1550 : Thm1550Statement.{u} E n 2 (n - 2))
    (h1560 : Thm1560StaticStatement.{u} E n 2)
    (h1569 : Thm1569Statement.{u} E n 2)
    (hCone : SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2) :
    NSplitConeLinkChartsStatementGen.{u} E n :=
  hStaged hW hCSR h1528 h1550 h1560 h1569 hCone

/-- **Proposition 17.3 in dimension `n`, frontier.** `Prop_eps_reg_codim_2` comes from the
generic §16 children, the working assumption at `Δ = 2` from it, the cone-link charts from the
staged statement at `Δ = 3` with level-`2` premises, and the floor on selected slices from the
centred entropy limit through the remaining slicing layer. -/
theorem prop173StatementGen_frontier {n : ℕ}
    (hLow : LowDimensionRadiusTopStatement.{u} E)
    (hNorm : SplitInteriorPoleNormalizationStatementGen.{u} E n)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E n)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E n)
    (hLim : CentredSplitStaticEntropyLimitStatementGen.{u} E n)
    (hFloorRed : SelectedFiberFloorReductionStatementGen.{u} E n)
    (hStaged : NSplitConeLinkChartsStagedStatementGen'.{u} E n 3)
    (hCSR : CanonicalSplittingRegularity.{u} n 2)
    (h1528 : Thm1528NullSliceAEStatement.{u} E n 2)
    (h1550 : Thm1550Statement.{u} E n 2 (n - 2))
    (h1560 : Thm1560StaticStatement.{u} E n 2)
    (h1569 : Thm1569Statement.{u} E n 2)
    (hCone : SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hComplete : NSplitConeLinkCompletenessStatementGen.{u} E n)
    (hGap : NegativeEntropyGapStatementGen.{u} E n) :
    Prop173StatementGen.{u} E n := by
  intro hdim
  by_cases hn : 2 ≤ n
  · have hCodim2 := epsRegCodimTwoDomain_frontierGenN hdim (by omega) hFlatG hConeLimG hDegG
    exact prop173StatementGen_of_coneChildren hLow hNorm (hFloorRed hCodim2 hLim)
      (nSplitConeLinkCharts_of_staged hStaged (workingAssumptionTwo_of_children hCodim2) hCSR
        h1528 h1550 h1560 h1569 hCone) hComplete hGap hdim
  · exact prop173StatementGen_of_children hLow hNorm (fun _ h => absurd h hn)
      (fun _ h => absurd h hn) hdim

end RicciFlow.Bamler.Structure
