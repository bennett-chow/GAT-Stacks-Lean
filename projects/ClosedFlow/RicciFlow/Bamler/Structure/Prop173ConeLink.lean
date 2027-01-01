/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Skeleton
import RicciFlow.Bamler.Structure.Prop17ConeTestMass
import RicciFlow.Bamler.Structure.UnitEndpointEntropyGap

/-! # The cone-link contradiction for Proposition 17.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker`, subsection "Proof of the main proposition"
(lines ~7290–7346), displays `eq_q_i_f_i_y_i_j_codim_3`, `eq_RR_RRp_R_n_2` and
`eq_volN_codim_4`; see also the project notes,
"Testing a link circle with finitely many chords".

The frozen `SelectedFiberConeLinkStatement` is proved from three steps.

1. *Entropy gap* (proved here from the proved Bamler I entropy ε-regularity
   `exists_negative_entropy_gap_of_actual_almostStatic_bad_radius`): since the pole
   radius tends to zero, the row entropies are eventually below a fixed `-ε < 0`, so
   every subsequential limit satisfies `W∞ < 0`.
2. *Cone limit* (open child `TwoSplitConeLinkChartsStatement`): along a subsequence
   the rows converge on the regular part to the static flat cone
   `C(N) × ℝ²`, `4τ(f∞ - W∞) = r² + |y∞|²`. This is recorded through actual row
   charts of the cone product `C(S¹_ℓ) × ℝ²` over one link circle of length `ℓ`,
   in polar coordinates `(θ, r, u₁, u₂)`, with convergence of the pulled back
   metrics, coordinates, potentials and conjugate measures.
3. *Link length upper bound* (proved here, one-sided form of `eq_volN_codim_4`): the
   row conjugate measures are probabilities, so the Gaussian macro mass
   `ℓ e^{-W∞} / (2π)` of the circle's cone sector is at most one.
4. *Completeness* (open child `TwoSplitConeLinkCompletenessStatement`): the uniform
   curvature-radius floor on the potential sublevels of the selected fibers makes
   `Σ∞ ∩ {f∞ ≤ F}` complete, so the link circle has length at least `2π`.

Then `2π ≤ ℓ ≤ 2π e^{W∞}` gives `W∞ ≥ 0`, contradicting step 1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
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

/-! ## The cone model in polar coordinates -/

/-- Polar coordinates `(θ, r, u₁, u₂)` on the cone product `C(S¹_ℓ) × ℝ²`. -/
abbrev TwoSplitConeModel : Type := ℝ × ℝ × ℝ × ℝ

/-- The flat cone metric `dr² + r² dθ² + du₁² + du₂²` as a quadratic form at `p`. -/
def twoSplitConeQuadratic (p v : TwoSplitConeModel) : ℝ :=
  v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2

/-- The limit potential `W + (r² + |u|²) / (4τ)` (`eq_q_i_f_i_y_i_j_codim_3` with
`q∞ = r²`). -/
def twoSplitConePotential (W τ : ℝ) (p : TwoSplitConeModel) : ℝ :=
  W + (p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2) / (4 * τ)

/-- The Gaussian macro density `(4πτ)^{-2} e^{-f∞} r` on the fundamental sector
`θ ∈ [0, ℓ)`, `r > 0`, in polar coordinates (the factor `r` is the cone volume
density). -/
def twoSplitConeDensity (ℓ W τ : ℝ) (p : TwoSplitConeModel) : ℝ :=
  (Ico 0 ℓ).indicator 1 p.1 *
    ((4 * Real.pi * τ)⁻¹ ^ 2 * Real.exp (-twoSplitConePotential W τ p) * max p.2.1 0)

/-- The Gaussian macro measure of one link circle's cone sector. -/
def twoSplitConeMeasure (ℓ W τ : ℝ) : Measure TwoSplitConeModel :=
  volume.withDensity fun p => ENNReal.ofReal (twoSplitConeDensity ℓ W τ p)

/-- The radial Gaussian moment `∫₀^∞ r e^{-r²/(4τ)} dr = 2τ`, as a lower integral over `ℝ`. -/
theorem lintegral_max_mul_exp_neg_div {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ r : ℝ, ENNReal.ofReal (max r 0 * Real.exp (-(4 * τ)⁻¹ * r ^ 2)) =
      ENNReal.ofReal (2 * τ) := by
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  have hpt : (fun r : ℝ => ENNReal.ofReal (max r 0 * Real.exp (-(4 * τ)⁻¹ * r ^ 2))) =
      (Ioi (0 : ℝ)).indicator
        (fun r => ENNReal.ofReal (r * Real.exp (-(4 * τ)⁻¹ * r ^ 2))) := by
    funext r
    by_cases hr : 0 < r
    · simp [hr, max_eq_left hr.le]
    · simp [hr, max_eq_right (le_of_not_gt hr)]
  rw [hpt, lintegral_indicator measurableSet_Ioi]
  have hint : IntegrableOn (fun r : ℝ => r * Real.exp (-(4 * τ)⁻¹ * r ^ 2)) (Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq hb).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) two_pos (by norm_num) hb
    simp_rw [Real.rpow_two, Real.rpow_one] at h
    rw [h]
    norm_num [Real.Gamma_one]
    rw [Real.rpow_neg_one, mul_inv, inv_inv]
    norm_num
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (le_of_lt hr) (Real.exp_pos _).le

/-- The axial Gaussian integral `∫ e^{-u²/(4τ)} du = √(4πτ)`. -/
theorem lintegral_exp_neg_div_sq {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(4 * τ)⁻¹ * u ^ 2)) =
      ENNReal.ofReal (Real.sqrt (4 * Real.pi * τ)) := by
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_gaussian]
  congr 2
  field_simp

/-- The Gaussian macro mass of one link circle's cone sector is `ℓ e^{-W} / (2π)`. -/
theorem twoSplitConeMeasure_univ {ℓ W τ : ℝ} (hℓ : 0 ≤ ℓ) (hτ : 0 < τ) :
    twoSplitConeMeasure ℓ W τ univ =
      ENNReal.ofReal (ℓ * Real.exp (-W) / (2 * Real.pi)) := by
  set b : ℝ := (4 * τ)⁻¹ with hbdef
  set c : ℝ := (4 * Real.pi * τ)⁻¹ ^ 2 * Real.exp (-W) with hcdef
  have hc : 0 ≤ c := by positivity
  let F1 : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal ((Ico 0 ℓ).indicator 1 θ * c)
  let F2 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (max r 0 * Real.exp (-b * r ^ 2))
  let G : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-b * u ^ 2))
  have hF1 : Measurable F1 :=
    ((measurable_one.indicator measurableSet_Ico).mul measurable_const).ennreal_ofReal
  have hF2 : Measurable F2 :=
    (by fun_prop : Continuous fun r : ℝ => max r 0 * Real.exp (-b * r ^ 2)).measurable
      |>.ennreal_ofReal
  have hG : Measurable G :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-b * u ^ 2)).measurable.ennreal_ofReal
  have hpt : ∀ p : TwoSplitConeModel, ENNReal.ofReal (twoSplitConeDensity ℓ W τ p) =
      F1 p.1 * (F2 p.2.1 * (G p.2.2.1 * G p.2.2.2)) := by
    intro p
    have hind : 0 ≤ (Ico 0 ℓ).indicator (1 : ℝ → ℝ) p.1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hmax : 0 ≤ max p.2.1 0 := le_max_right _ _
    simp only [F1, F2, G]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [twoSplitConeDensity, twoSplitConePotential, hcdef, hbdef]
    have hexp : Real.exp (-(W + (p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2) / (4 * τ))) =
        Real.exp (-W) * Real.exp (-(4 * τ)⁻¹ * p.2.1 ^ 2) *
          (Real.exp (-(4 * τ)⁻¹ * p.2.2.1 ^ 2) * Real.exp (-(4 * τ)⁻¹ * p.2.2.2 ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hexp]
    ring
  rw [twoSplitConeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hpt]
  have e1 := lintegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ × ℝ))) hF1.aemeasurable
    (g := fun q : ℝ × ℝ × ℝ => F2 q.1 * (G q.2.1 * G q.2.2)) (by fun_prop)
  have e2 := lintegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) hF2.aemeasurable
    (g := fun q : ℝ × ℝ => G q.1 * G q.2) (by fun_prop)
  have e3 := lintegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) hG.aemeasurable hG.aemeasurable
  beta_reduce at e1 e2
  rw [Measure.volume_eq_prod, e1, Measure.volume_eq_prod, e2, Measure.volume_eq_prod, e3]
  have h1 : ∫⁻ θ, F1 θ = ENNReal.ofReal c * ENNReal.ofReal ℓ := by
    have : F1 = (Ico 0 ℓ).indicator (fun _ => ENNReal.ofReal c) := by
      funext θ
      by_cases hθ : θ ∈ Ico 0 ℓ <;> simp [F1, hθ]
    rw [this, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_zero]
  have h2 : ∫⁻ r, F2 r = ENNReal.ofReal (2 * τ) := lintegral_max_mul_exp_neg_div hτ
  have h3 : ∫⁻ u, G u = ENNReal.ofReal (Real.sqrt (4 * Real.pi * τ)) :=
    lintegral_exp_neg_div_sq hτ
  rw [h1, h2, h3, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs : Real.sqrt (4 * Real.pi * τ) * Real.sqrt (4 * Real.pi * τ) = 4 * Real.pi * τ :=
    Real.mul_self_sqrt (by positivity)
  rw [hcdef, hs]
  field_simp
  ring

/-- Row charts of the cone sector over one link circle of the limit cone, at the
given row times `t i`. Bamler III, `eq_RR_RRp_R_n_2` and Theorem
`Thm_limit_from_almost_cone`: along a subsequence, the regular part of the limit is
the static product `C(N) × ℝ² × ℝ₋`, the coordinates converge to the `ℝ²` factor and
`4τ(f∞ - W∞) = r² + |y∞|²`. Here one component of the link `N` is a circle of
length `ℓ`, parametrized periodically in `θ`. The pulled back metrics, coordinates
and potentials converge on compact subsets of `{r > 0}`, and the pushed forward
actual row conjugate measures converge on the fundamental sector against compactly
supported tests. -/
structure TwoSplitConeLinkCharts (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ) where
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
  chart : ∀ i, TwoSplitConeModel → (X (subsequence i)).data.M
  /-- The charts are periodic in the angle. -/
  periodic : ∀ i (p : TwoSplitConeModel), chart i (p.1 + length, p.2) = chart i p
  /-- The open chart domains. -/
  openDomain : ℕ → Set TwoSplitConeModel
  /-- The chart domains are open. -/
  openDomain_open : ∀ i, IsOpen (openDomain i)
  /-- The chart domains avoid the vertex. -/
  openDomain_subset : ∀ i, openDomain i ⊆ {p | 0 < p.2.1}
  /-- The chart domains exhaust the cone product without its vertex. -/
  exhausts : ∀ K : Set TwoSplitConeModel, IsCompact K → K ⊆ {p | 0 < p.2.1} →
    ∀ᶠ i in atTop, K ⊆ openDomain i
  /-- The charts are smooth on their domains. -/
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) ∞ (chart i) (openDomain i)
  /-- The pulled back row metrics at the row times converge to the flat cone metric. -/
  metric_converges : ∀ K : Set TwoSplitConeModel, IsCompact K → K ⊆ {p | 0 < p.2.1} →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ K, ∀ v : TwoSplitConeModel,
      |((X (subsequence i)).data.S.base.metric (t (subsequence i))).inner (chart i p)
          (mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (chart i) p v)
          (mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (chart i) p v) -
        twoSplitConeQuadratic p v| ≤ ε * ‖v‖ ^ 2
  /-- The splitting coordinates converge to the `ℝ²` coordinates. -/
  coordinate_converges : ∀ K : Set TwoSplitConeModel, IsCompact K →
    K ⊆ {p | 0 < p.2.1} → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ K,
      |y (subsequence i) 0 (t (subsequence i)) (chart i p) - p.2.2.1| ≤ ε ∧
      |y (subsequence i) 1 (t (subsequence i)) (chart i p) - p.2.2.2| ≤ ε
  /-- The potentials converge to `W∞ + (r² + |u|²) / (4τ∞)`. -/
  potential_converges : ∀ K : Set TwoSplitConeModel, IsCompact K →
    K ⊆ {p | 0 < p.2.1} → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ K,
      |kernelPotential (X (subsequence i)).data.S.base.metric (X (subsequence i)).kernel
          (t (subsequence i)) 0 (X (subsequence i)).data.basepoint (chart i p) -
        twoSplitConePotential entropy age p| ≤ ε
  /-- The measurable chart domains in the fundamental sector. -/
  domain : ℕ → Set TwoSplitConeModel
  /-- They lie in the open chart domains and in the fundamental sector. -/
  domain_subset : ∀ i, domain i ⊆ openDomain i ∩ {p | p.1 ∈ Ico 0 length}
  /-- On the sector each chart is a measurable embedding. -/
  chart_embedding : ∀ i, MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Compact-test convergence of the actual row conjugate measures at the row times. -/
  tests : ∀ h : CompactlySupportedContinuousMap TwoSplitConeModel ℝ, 0 ≤ h →
    (∀ p, h p ≤ 1) → Tendsto (fun i => ∫ p, h p ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel 0 (X (subsequence i)).data.basepoint
          (t (subsequence i))).comap ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ p, h p ∂twoSplitConeMeasure length entropy age))

/-! ## Children -/

/-- **Child (cone limit).** Bamler III, proof of `Prop_eps_reg_codim_4_weaker`
(`RF-30-arxiv-2.tex` ~7300–7316): `𝔽`-convergence of the normalized rows, the
regular-singular decomposition (`Thm_SS_dimension_bound_limit`), and
`Thm_limit_from_almost_cone`, giving `\Ric \equiv 0`, local smooth convergence
`f_i → f_∞`, `\vec y^{\,i} → \vec y^{\,\infty}`, `q_i → q_∞`
(`eq_q_i_f_i_y_i_j_codim_3`) and the static cone form `eq_RR_RRp_R_n_2` over a
compact one-dimensional link `N`. Any component of `N` is a circle; the charts of
its cone sector at the row times are `TwoSplitConeLinkCharts`. -/
def TwoSplitConeLinkChartsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
    Nonempty (TwoSplitConeLinkCharts X y t)

/-- **Child (completeness of the limit fibers).** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7326–7340): by the implicit
function theorem points of the selected fibers `\vec y_i(\cdot, t'_i)^{-1}(\vec a_i)`
approach every point of `\Sigma_\infty`; the uniform curvature-radius floor
`\sigma(Y, F)` on their potential sublevels makes `\Sigma_\infty \cap \{f_\infty \le F\}`
complete, so `(M'_\infty, g'_\infty)` is complete and each link circle has
circumference `2π`. Recorded as the lower bound `2π ≤ ℓ` for the link circle of any
cone charts at the fiber times (the circle test with chords of
the project notes). -/
def TwoSplitConeLinkCompletenessStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : TwoSplitConeLinkCharts X y t,
  ∀ a b : ℕ → ℝ, (∀ i, a i ∈ Icc (-1 : ℝ) 1 ∧ b i ∈ Icc (-1 : ℝ) 1) →
  (∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      y i 0 (t i) x = a i → y i 1 (t i) x = b i →
        kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
          (X i).data.basepoint x ≤ F →
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (t i)) →
  2 * Real.pi ≤ C.length

/-! ## Step 1: the entropy gap -/

/-- **Entropy gap.** Bamler III (`RF-30-arxiv-2.tex` ~7298), from Bamler I's entropy
ε-regularity (`HKThmEpsRegularity`): if the pole radius tends to zero then the row
entropies are eventually below a fixed negative number. -/
theorem NormalizedTwoSplitRows.exists_entropy_gap (hdim : Module.finrank ℝ E = 4)
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (h : NormalizedTwoSplitRows A X δ y)
    (hrad : Tendsto (fun i => (X i).radius) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, (X i).entropy < -ε := by
  obtain ⟨ε, η₀, hε, hη₀, hgap⟩ :=
    exists_negative_entropy_gap_of_actual_almostStatic_bad_radius.{u} (E := E) hdim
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

/-! ## Step 3: the link length upper bound -/

/-- **Link length upper bound** (one-sided `eq_volN_codim_4`). The row conjugate
measures are probabilities, so the Gaussian macro mass `ℓ e^{-W∞}/(2π)` of the
cone sector is at most one. -/
theorem TwoSplitConeLinkCharts.length_le {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}
    (hrows : NormalizedTwoSplitRows A X δ y) {t : ℕ → ℝ}
    (ht : ∀ i, t i ∈ Icc (-2 : ℝ) (-1)) (C : TwoSplitConeLinkCharts X y t) :
    C.length ≤ 2 * Real.pi * Real.exp C.entropy := by
  have hτ := C.age_pos
  have hmass := twoSplitConeMeasure_univ (W := C.entropy) C.length_pos.le hτ
  have : IsFiniteMeasure (twoSplitConeMeasure C.length C.entropy C.age) :=
    ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hle : twoSplitConeMeasure C.length C.entropy C.age univ ≤ 1 := by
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

/-! ## Assembly -/

/-- **The cone-link contradiction over its two geometric children.** -/
theorem selectedFiberConeLink_of_children
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E)
    (hComplete : TwoSplitConeLinkCompletenessStatement.{u} E) :
    SelectedFiberConeLinkStatement.{u} E := by
  intro hdim A X δ y hrows hrad e g4 w Cst z hfloor
  have ht : ∀ i, (z i).time ∈ Icc (-2 : ℝ) (-1) := fun i => by
    have h := (z i).time_mem
    norm_num at h
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨C⟩ := hCharts hdim A X δ y hrows (fun i => (z i).time) ht
  have hlow := hComplete hdim A X δ y hrows (fun i => (z i).time) ht C
    (fun i => (z i).first) (fun i => (z i).second)
    (fun i => ⟨Ioo_subset_Icc_self (z i).first_mem, Ioo_subset_Icc_self (z i).second_mem⟩)
    hfloor
  have hup := C.length_le hrows ht
  obtain ⟨ε, hε, hgap⟩ := hrows.exists_entropy_gap hdim hrad
  have hW : C.entropy ≤ -ε := le_of_tendsto C.entropy_converges
    ((C.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  have hexp : Real.exp C.entropy < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

end RicciFlow.Bamler.Structure
