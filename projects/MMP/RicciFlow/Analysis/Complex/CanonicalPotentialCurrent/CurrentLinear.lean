/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper1, Claude-assisted)
-/
/-
UNIT L4r — repair of unit L4 (frozen seal 10a3272d…) from the P017 compiler diagnostics
(`attempts/P017/08-CurrentLinear.DIAGNOSTICS.txt`). Every declaration name and statement is
preserved. NEW: `norm_domDomCongr_le`, `chartPullback_castForm_wedge` and the R12 estimate
`chartPullback_castForm_wedge_le` (parent assignment), and the bundled-weight lemma
`weightedTopIntegral_castForm_formDdc_eq_smooth`, which carries the 2(c) chain formerly inlined in
`weightedTopIntegral_castForm_formDdc_eq`. Section variables are minimal; extra instances are
section variables only where every lemma uses them, otherwise theorem binders.

STILL REQUIRED FROM THE PARENT (kind (c) of the L6 ledger, exact types there; referenced by name
only, not proved here): R11 `chartPullback_castForm_formDdc_le`, R13
`castForm_differentialWedge_formDc`, R14 `castForm_wedge_manifoldDdc_jPullback`.

STATUS: elaborated in the final run. No `sorry`, `admit`, `axiom`, `native_decide` or placeholder
proof, and no hypothesis containing its conclusion.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TestForms
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.WeightedIntegral
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Cast
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDc
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Support
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDcWedge
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDdcBound
import DifferentialGeometry.Tensor.Exterior.Leibniz

/-!
# The canonical potential current: linearity, estimate, continuity, smooth agreement

Helper1 unit L4 (repaired as L4r). Support lemmas; the chart wedge estimate (R12); Stokes,
integration by parts and the Leibniz rule through degree casts; the smooth-weight lemma;
chart-local integrability; Output 1; the order-2 estimate and LF continuity of Output 2(a);
smooth agreement (Output 2(c)) with transpose sign `+1`.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
-- (L4r) short names, to respect the 100-character limit
open DifferentialGeometry.Integral.Measure
  (riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict)

universe uE uM

/-! ## §0 (contract binders, minimal form) -/

-- (L4r) Only the binders every lemma uses (`unusedSectionVars`); the remaining §0 instances are
-- section variables or theorem binders below, exactly where they are used.
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- The Borel σ-algebra of the ORIGINAL topology (A05: `private`).
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- (repair 1, project review; A03) Local compactness is derived from the finite-dimensional charted
-- structure and supplied by a proof-local `let` where it is needed.

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

-- (L4) the production form `du ∧ β`
open DifferentialGeometry.DifferentialForm (differentialWedge)

/-! ## Support lemmas (DG level; no J-pullback, dᶜ or cast algebra) -/

section Support

/-- The exterior derivative of a form vanishing off a compact set vanishes off it. -/
theorem vanishesOff_exteriorDerivative [T2Space M] {k : ℕ} {α : Form E M k} {K : Set M}
    (hK : IsCompact K) (hα : VanishesOff α K) : VanishesOff (exteriorDerivative α) K :=
  fun x hx =>
    DifferentialGeometry.DifferentialForm.exteriorDerivative_eq_zero_of_eventually α
      (by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with p hp using hα p hp)

/-- A wedge with a right factor vanishing off `K` vanishes off `K`. -/
theorem vanishesOff_wedge_right {k l : ℕ} (θ : Form E M k) {η : Form E M l} {K : Set M}
    (hη : VanishesOff η K) : VanishesOff (wedge θ η) K := by
  intro x hx
  have h1 : (wedge θ η) x = (wedge θ ((0 : ℝ) • η)) x := by
    change ContinuousAlternatingMap.wedgeProduct (θ x) (η x) (ContinuousLinearMap.mul ℝ ℝ) =
      ContinuousAlternatingMap.wedgeProduct (θ x) ((0 : ℝ) • η x) (ContinuousLinearMap.mul ℝ ℝ)
    rw [hη x hx, smul_zero]
  rw [h1, DifferentialGeometry.DifferentialForm.wedge_smul,
    DifferentialGeometry.DifferentialForm.smul_apply, zero_smul]

/-- Support of the ddᶜ-term (assembled from the upstream support lemmas). -/
theorem vanishesOff_castForm_formDdc [T2Space M] (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {k N : ℕ} (h : k + 2 = N) {α : Form E M k} {K : Set M} (hK : IsCompact K)
    (hα : VanishesOff α K) : VanishesOff (castForm h (formDdc hJ α)) K :=
  vanishesOff_castForm h (vanishesOff_exteriorDerivative hK (vanishesOff_formDc hJ hK hα))

end Support

/-! ## The chart wedge estimate (R12, parent assignment) -/

section WedgeBound

/-- Reindexing an alternating map does not increase its operator norm. -/
theorem norm_domDomCongr_le {k N : ℕ} (σ : Fin k ≃ Fin N) (G : E [⋀^Fin k]→L[ℝ] ℝ) :
    ‖ContinuousAlternatingMap.domDomCongr σ G‖ ≤ ‖G‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg G) fun v => ?_
  rw [ContinuousAlternatingMap.domDomCongr_apply]
  calc ‖G (v ∘ σ)‖ ≤ ‖G‖ * ∏ i, ‖(v ∘ σ) i‖ := G.le_opNorm _
    _ = ‖G‖ * ∏ i, ‖v i‖ := congrArg (fun t => ‖G‖ * t) (Equiv.prod_comp σ fun i => ‖v i‖)

/-- The chart pullback of a cast wedge is the cast wedge of the chart pullbacks. -/
theorem chartPullback_castForm_wedge {k l N : ℕ} (h : k + l = N) (θ : Form E M k)
    (η : Form E M l) (c : OpenPartialHomeomorph M E) (z : E) :
    chartPullback c (castForm h (wedge θ η)) z =
      ContinuousAlternatingMap.domDomCongr (finCongr h)
        ((chartPullback c θ z) ∧[ℝ] (chartPullback c η z)) := by
  have hdd := DifferentialGeometry.DifferentialForm.domDomCongr_compContinuousLinearMap
    (E := TangentSpace 𝓘(ℝ, E) (c.symm z)) (finCongr h)
    ((θ (c.symm z)) ∧[ℝ] (η (c.symm z))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z)
  have hwp := DifferentialGeometry.DifferentialForm.wedge_product_compContinuousLinearMap
    (E := TangentSpace 𝓘(ℝ, E) (c.symm z)) (θ (c.symm z)) (η (c.symm z))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z)
  -- (P022 parent repair) The calc steps live in defeq-but-distinct fibre types
  -- (`Trans Eq Eq` failed);
  -- the same chain as a term, checked at default transparency.
  refine (show chartPullback c (castForm h (wedge θ η)) z =
      ContinuousAlternatingMap.domDomCongr (finCongr h)
        (((θ (c.symm z)) ∧[ℝ] (η (c.symm z))).compContinuousLinearMap
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z)) from hdd).trans ?_
  exact congrArg (ContinuousAlternatingMap.domDomCongr (finCongr h)) hwp

/-- R12: on a compact subset of a holomorphic chart target, the chart pullback of `θ ∧ η` (cast to
degree `N`) is bounded by a constant times the chart pullback of `η`. -/
theorem chartPullback_castForm_wedge_le {k l N : ℕ} (h : k + l = N) (θ : Form E M k)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {S : Set E}
    (hS : IsCompact S) (hSt : S ⊆ c.target) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (η : Form E M l), ∀ z ∈ S,
      ‖chartPullback c (castForm h (wedge θ η)) z‖ ≤ Λ * ‖chartPullback c η z‖ := by
  have hes : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    ((DifferentialForm.contDiffOn_chartPullback c hes θ).continuousOn.mono hSt)
  refine ⟨(Fintype.card (Equiv.Perm.ModSumCongr (Fin k) (Fin l)) : ℝ) *
      (‖ContinuousLinearMap.mul ℝ ℝ‖ * max C 0),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_right _ _)),
    fun η z hz => ?_⟩
  have hθz : ‖chartPullback c θ z‖ ≤ max C 0 := (hC z hz).trans (le_max_left _ _)
  rw [chartPullback_castForm_wedge h θ η c z]
  calc ‖ContinuousAlternatingMap.domDomCongr (finCongr h)
          ((chartPullback c θ z) ∧[ℝ] (chartPullback c η z))‖
      ≤ ‖(chartPullback c θ z) ∧[ℝ] (chartPullback c η z)‖ := norm_domDomCongr_le _ _
    _ ≤ (Fintype.card (Equiv.Perm.ModSumCongr (Fin k) (Fin l)) : ℝ) *
          (‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖chartPullback c θ z‖ * ‖chartPullback c η z‖) :=
        ContinuousAlternatingMap.norm_wedge_product_le _ _ _
    _ ≤ (Fintype.card (Equiv.Perm.ModSumCongr (Fin k) (Fin l)) : ℝ) *
          (‖ContinuousLinearMap.mul ℝ ℝ‖ * max C 0 * ‖chartPullback c η z‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθz (norm_nonneg _))
            (norm_nonneg _)) (Nat.cast_nonneg _)
    _ = (Fintype.card (Equiv.Perm.ModSumCongr (Fin k) (Fin l)) : ℝ) *
          (‖ContinuousLinearMap.mul ℝ ℝ‖ * max C 0) * ‖chartPullback c η z‖ := by ring

end WedgeBound

/-! ## Top integrals: negation, Stokes and integration by parts through casts -/

section TopIntegralCast

variable [MeasurableSpace E] [BorelSpace E]

/-- The oriented top integral is odd in the form. -/
theorem topIntegral_neg_form {N : ℕ} (b : Module.Basis (Fin N) ℝ E) (τ : Form E M N) :
    ComplexManifold.topIntegral b (-τ) = -ComplexManifold.topIntegral b τ := by
  rw [← neg_one_smul ℝ τ, ComplexManifold.topIntegral_smul, neg_one_mul]

/-- Stokes through a degree cast. -/
theorem topIntegral_castForm_exteriorDerivative_eq_zero [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {k N : ℕ} (h : k + 1 = N)
    (b : Module.Basis (Fin N) ℝ E) (α : Form E M k) {K : Set M} (hK : IsCompact K)
    (hα : VanishesOff α K) :
    ComplexManifold.topIntegral b (castForm h (exteriorDerivative α)) = 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  rw [topIntegral_castForm]
  exact ComplexManifold.topIntegral_exteriorDerivative_eq_zero _ α hK hα

/-- Integration by parts `∫ u • dβ = -∫ du ∧ β` through a degree cast. -/
theorem topIntegral_castForm_smul_exteriorDerivative [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {k N : ℕ} (h : k + 1 = N)
    (b : Module.Basis (Fin N) ℝ E) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : Form E M k) {K : Set M}
    (hK : IsCompact K) (hβ : VanishesOff β K) :
    ComplexManifold.topIntegral b (castForm h (u • exteriorDerivative β)) =
      -ComplexManifold.topIntegral b (castForm h (differentialWedge u β)) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hsm : ∀ x, x ∉ K → (u • β) x = 0 := fun x hx => by
    change u x • β x = 0
    rw [hβ x hx, smul_zero]
  rw [topIntegral_castForm, topIntegral_castForm,
    ComplexManifold.topIntegral_differentialWedge_eq_neg _ u β hK hsm, neg_neg]

/-- LEIBNIZ + STOKES in top degree: `∫ α ∧ dγ = ∫ dα ∧ γ` for a 1-form `α` and a compactly
supported `γ`. Uses only DG `exteriorDerivative_wedge`, production Stokes and cast algebra. -/
theorem topIntegral_castForm_wedge_one_exteriorDerivative [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {N l : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (α : Form E M 1) (γ : Form E M l) {K : Set M}
    (hK : IsCompact K) (hγ : VanishesOff γ K) (h1 : 1 + (l + 1) = N) (h2 : 2 + l = N) :
    ComplexManifold.topIntegral b (castForm h1 (wedge α (exteriorDerivative γ))) =
      ComplexManifold.topIntegral b (castForm h2 (wedge (exteriorDerivative α) γ)) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hdγ : VanishesOff (exteriorDerivative γ) K := vanishesOff_exteriorDerivative hK hγ
  have hL := congrArg (fun X => ComplexManifold.topIntegral b (castForm h1 X))
    (DifferentialGeometry.DifferentialForm.exteriorDerivative_wedge α γ)
  have h0 : ComplexManifold.topIntegral b
      (castForm h1 (castForm (Nat.add_assoc 1 l 1) (exteriorDerivative (wedge α γ)))) = 0 := by
    rw [castForm_castForm]
    exact topIntegral_castForm_exteriorDerivative_eq_zero _ b (wedge α γ) hK
      (vanishesOff_wedge_right α hγ)
  have hsum := h0.symm.trans hL
  change 0 = ComplexManifold.topIntegral b
    (castForm h1 (castForm (show 1 + 1 + l = 1 + (l + 1) by omega)
        (wedge (exteriorDerivative α) γ) +
      (-1 : ℝ) ^ 1 • wedge α (exteriorDerivative γ))) at hsum
  have hs1 : VanishesOff (castForm (show 1 + 1 + l = 1 + (l + 1) by omega)
      (wedge (exteriorDerivative α) γ)) K :=
    vanishesOff_castForm _ (vanishesOff_wedge_right _ hγ)
  have hs2 : VanishesOff ((-1 : ℝ) ^ 1 • wedge α (exteriorDerivative γ)) K :=
    (vanishesOff_wedge_right α hdγ).smul _
  have hflip : castForm h1 (castForm (show 1 + 1 + l = 1 + (l + 1) by omega)
      (wedge (exteriorDerivative α) γ)) = castForm h2 (wedge (exteriorDerivative α) γ) :=
    castForm_castForm _ _ _
  rw [castForm_add, ComplexManifold.topIntegral_add b _ _ hK hK (vanishesOff_castForm h1 hs1)
      (vanishesOff_castForm h1 hs2), castForm_smul, ComplexManifold.topIntegral_smul, hflip,
    pow_one] at hsum
  linarith

end TopIntegralCast

/-! ## The smooth-weight lemma -/

section SmoothWeight

/-- For a smooth weight, the weighted integral of a test top form is the oriented integral of
the product form. No integrability hypothesis is needed. -/
theorem weightedTopIntegral_eq_topIntegral_smul [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [SecondCountableTopology M] {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (φ : M → ℝ) (hu : ∀ x, u x = φ x)
    (τ : Form E M N) (hτ : IsTestForm τ) :
    weightedTopIntegral b φ τ = ComplexManifold.topIntegral b (u • τ) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨K, hK, hτK⟩ := hτ
  have hex : ∃ (K : Set M) (_ : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K),
      IsCompact K ∧ VanishesOff τ K :=
    ⟨K, (ComplexManifold.exists_finiteChartPartition_holomorphic hK).some, hK, hτK⟩
  have huτ : VanishesOff (u • τ) hex.choose := fun x hx => by
    change u x • τ x = 0
    rw [hex.choose_spec.choose_spec.2 x hx, smul_zero]
  unfold weightedTopIntegral
  rw [dite_eq_left hex, ComplexManifold.topIntegral_eq_finiteChartIntegral
    hex.choose_spec.choose b (u • τ) hex.choose_spec.choose_spec.1 huτ]
  unfold finiteChartWeightedIntegral finiteChartIntegral
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold weightedChartIntegral chartTopIntegral
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [DifferentialGeometry.DifferentialForm.chartTopCoefficient_fun_smul, hu]
  ring

end SmoothWeight

/-! ## Chart-local integrability (CLI; the first L3 gap) -/

section CLI

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Holomorphic transition maps are differentiable on any subset of their source. -/
theorem hasFDerivWithinAt_coordChange_holomorphic {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {S : Set E}
    (hS : S ⊆ (c.symm.trans c').source) :
    ∀ z ∈ S, HasFDerivWithinAt (c' ∘ c.symm) (fderiv ℝ (c' ∘ c.symm) z) S z := by
  intro z hz
  have hz' := hS hz
  rw [OpenPartialHomeomorph.trans_source] at hz'
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)
  have he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c' c'.source :=
    contMDiffOn_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc')
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c' ∘ c.symm) z :=
    (he'.contMDiffAt (c'.open_source.mem_nhds hz'.2)).comp z
      (he.contMDiffAt (c.open_target.mem_nhds hz'.1))
  have h2 := ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)).hasFDerivAt
  exact h2.hasFDerivWithinAt

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- CLI in a `chartAt` chart. -/
theorem integrableOn_comp_chartAt_symm {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) (α : M) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) {S : Set E} (hS : IsCompact S)
    (hSt : S ⊆ (chartAt E α).target) :
    IntegrableOn (fun z => φ ((chartAt E α).symm z)) S b.addHaar := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain rfl : (‹MeasurableSpace E› = borel E) := BorelSpace.measurable_eq
  have hLc : IsCompact ((chartAt E α).symm '' S) :=
    hS.image_of_continuousOn ((chartAt E α).continuousOn_symm.mono hSt)
  have hLs : (chartAt E α).symm '' S ⊆ (chartAt E α).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt E α).map_target (hSt hz)
  have hrestr :=
    riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict (I := 𝓘(ℝ, E)) g α hLc hLs
  have h1 : IntegrableOn φ ((chartAt E α).symm '' S)
      (DifferentialGeometry.Integral.Measure.chartLocalMeasure g α) := by
    unfold IntegrableOn
    rw [← hrestr]
    exact LocallyIntegrable.integrableOn_isCompact hφ hLc
  have h2 : Integrable (((chartAt E α).symm '' S).indicator φ)
      (DifferentialGeometry.Integral.Measure.chartLocalMeasure g α) :=
    (integrable_indicator_iff hLc.measurableSet).2 h1
  rw [DifferentialGeometry.Integral.Measure.chartLocalMeasure_def] at h2
  have haem : AEMeasurable (extChartAt 𝓘(ℝ, E) α).symm
      (((DifferentialGeometry.Integral.Measure.modelHaar (E := E)).restrict
          (extChartAt 𝓘(ℝ, E) α).target).withDensity fun y =>
        ENNReal.ofReal (DifferentialGeometry.Integral.Measure.chartDensity g α
          ((extChartAt 𝓘(ℝ, E) α).symm y))) :=
    (DifferentialGeometry.Integral.Measure.aemeasurable_extChartAt_symm_restrict_target
      (I := 𝓘(ℝ, E)) (M := M) α).mono_ac (withDensity_absolutelyContinuous _ _)
  have h3 := (integrable_map_measure h2.aestronglyMeasurable haem).1 h2
  have h4 := (integrable_withDensity_iff_integrable_smul₀'
    (DifferentialGeometry.Integral.Measure.aemeasurable_chartDensity_symm_pullback
      (I := 𝓘(ℝ, E)) g α)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 h3
  have hcd : ∀ z : M, 0 ≤ DifferentialGeometry.Integral.Measure.chartDensity g α z :=
    fun _ => Real.sqrt_nonneg _
  have hT := extChartAt_target_self (E := E) α
  have h5 : IntegrableOn (fun y =>
      DifferentialGeometry.Integral.Measure.chartDensity g α ((chartAt E α).symm y) *
        φ ((chartAt E α).symm y)) S DifferentialGeometry.Integral.Measure.modelHaar := by
    have h4' : IntegrableOn (fun y =>
        (ENNReal.ofReal (DifferentialGeometry.Integral.Measure.chartDensity g α
          ((extChartAt 𝓘(ℝ, E) α).symm y))).toReal •
          ((((chartAt E α).symm '' S).indicator φ) ∘ (extChartAt 𝓘(ℝ, E) α).symm) y)
        (extChartAt 𝓘(ℝ, E) α).target DifferentialGeometry.Integral.Measure.modelHaar := h4
    refine (h4'.mono_set (by rw [hT]; exact hSt)).congr_fun (fun y hy => ?_) hS.measurableSet
    have hyL : (chartAt E α).symm y ∈ (chartAt E α).symm '' S := ⟨y, hy, rfl⟩
    change (ENNReal.ofReal (DifferentialGeometry.Integral.Measure.chartDensity g α
        ((extChartAt 𝓘(ℝ, E) α).symm y))).toReal •
        ((chartAt E α).symm '' S).indicator φ ((extChartAt 𝓘(ℝ, E) α).symm y) = _
    rw [extChartAt_symm_self, ENNReal.toReal_ofReal (hcd _), Set.indicator_of_mem hyL,
      smul_eq_mul]
  have hinv : ContinuousOn (fun y =>
      (DifferentialGeometry.Integral.Measure.chartDensity g α ((chartAt E α).symm y))⁻¹) S :=
    ((DifferentialGeometry.Integral.Measure.chartDensity_continuousOn g α).comp
      ((chartAt E α).continuousOn_symm.mono hSt)
      (fun y hy => (chartAt E α).map_target (hSt hy))).inv₀
      (fun y hy => (DifferentialGeometry.Integral.Measure.chartDensity_pos g α
        ((chartAt E α).map_target (hSt hy))).ne')
  have h6 : IntegrableOn (fun y => φ ((chartAt E α).symm y)) S
      DifferentialGeometry.Integral.Measure.modelHaar :=
    (IntegrableOn.continuousOn_mul hinv h5 hS).congr_fun
      (fun y hy => inv_mul_cancel_left₀ (DifferentialGeometry.Integral.Measure.chartDensity_pos g α
        ((chartAt E α).map_target (hSt hy))).ne' _) hS.measurableSet
  have hb : b.addHaar = ENNReal.ofReal |b.det (modelBasisFin b)| •
      (DifferentialGeometry.Integral.Measure.modelHaar : Measure E) := by
    have h := DifferentialGeometry.DifferentialForm.ofReal_abs_det_smul_addHaar b (modelBasisFin b)
    rw [Module.Basis.addHaar_reindex] at h
    exact h.symm
  rw [hb]
  unfold IntegrableOn
  rw [Measure.restrict_smul]
  exact Integrable.smul_measure h6 ENNReal.ofReal_ne_top

/-- CLI on a compact set inside the overlap of a holomorphic chart with a `chartAt` chart. -/
theorem integrableOn_comp_symm_of_subset_source {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (α : M) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) {S : Set E} (hS : IsCompact S)
    (hSt : S ⊆ (c.symm.trans (chartAt E α)).source) :
    IntegrableOn (fun z => φ (c.symm z)) S b.addHaar := by
  have hc' : chartAt E α ∈ maximalAtlas 𝓘(ℂ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) α
  have hTs : (c.symm.trans (chartAt E α)).source = c.target ∩ c.symm ⁻¹' (chartAt E α).source :=
    OpenPartialHomeomorph.trans_source c.symm (chartAt E α)
  have hS' : S ⊆ c.target ∩ c.symm ⁻¹' (chartAt E α).source := by rw [← hTs]; exact hSt
  have hcont : ContinuousOn ((chartAt E α) ∘ c.symm) S :=
    ((chartAt E α).continuousOn.comp (c.continuousOn_symm.mono inter_subset_left)
      (fun z hz => hz.2)).mono hS'
  have hTS : IsCompact (((chartAt E α) ∘ c.symm) '' S) := hS.image_of_continuousOn hcont
  have hTSt : ((chartAt E α) ∘ c.symm) '' S ⊆ (chartAt E α).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt E α).map_source (hS' hz).2
  have h1 := integrableOn_comp_chartAt_symm g hφ α b hTS hTSt
  have hjac := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul b.addHaar
    hS.measurableSet (hasFDerivWithinAt_coordChange_holomorphic hc hc' hSt)
    ((c.symm.trans (chartAt E α)).injOn.mono hSt) (fun w => φ ((chartAt E α).symm w))
  have h2 := hjac.1 h1
  have hcd : ContDiffOn ℝ ∞ ((chartAt E α) ∘ c.symm)
      (c.target ∩ c.symm ⁻¹' (chartAt E α).source) :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc')).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)).mono
          inter_subset_left)
        (fun z hz => hz.2))
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (chartAt E α).source) :=
    c.isOpen_inter_preimage_symm (chartAt E α).open_source
  have hfd : ContinuousOn (fun z => |(fderiv ℝ ((chartAt E α) ∘ c.symm) z).det|) S :=
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn
      (hcd.continuousOn_fderiv_of_isOpen hopen (by simp))).mono hS'
  have hpos : ∀ z ∈ S, 0 < (fderiv ℝ ((chartAt E α) ∘ c.symm) z).det := by
    intro z hz
    have h := ComplexManifold.fderiv_coordChange_det_pos hc hc' (x := c.symm z)
      ⟨c.map_target (hS' hz).1, (hS' hz).2⟩
    rwa [c.right_inv (hS' hz).1] at h
  have hinv : ContinuousOn (fun z => |(fderiv ℝ ((chartAt E α) ∘ c.symm) z).det|⁻¹) S :=
    hfd.inv₀ fun z hz => (abs_pos.2 (hpos z hz).ne').ne'
  refine (IntegrableOn.continuousOn_mul hinv h2 hS).congr_fun (fun z hz => ?_) hS.measurableSet
  have hz' := hS' hz
  change |(fderiv ℝ ((chartAt E α) ∘ c.symm) z).det|⁻¹ *
      (|(fderiv ℝ ((chartAt E α) ∘ c.symm) z).det| •
        φ ((chartAt E α).symm ((chartAt E α) (c.symm z)))) = φ (c.symm z)
  rw [(chartAt E α).left_inv hz'.2, smul_eq_mul,
    inv_mul_cancel_left₀ (abs_pos.2 (hpos z hz).ne').ne']

/-- CHART-LOCAL INTEGRABILITY (CLI): a physically locally integrable weight is integrable,
in every holomorphic chart, on every compact subset of the chart target. -/
theorem integrableOn_comp_symm_of_physicalL1Loc {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) {S : Set E} (hS : IsCompact S) (hSt : S ⊆ c.target) :
    IntegrableOn (fun z => φ (c.symm z)) S b.addHaar := by
  refine LocallyIntegrableOn.integrableOn_isCompact (fun z hz => ?_) hS
  have hz' : z ∈ (c.symm.trans (chartAt E (c.symm z))).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hSt hz, mem_chart_source E (c.symm z)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((c.symm.trans (chartAt E (c.symm z))).open_source.mem_nhds hz')
  refine ⟨S ∩ Metric.closedBall z (ε / 2),
    inter_mem_nhdsWithin S (Metric.closedBall_mem_nhds z (half_pos hε)), ?_⟩
  exact integrableOn_comp_symm_of_subset_source g hφ hc (c.symm z) b
    (hS.inter_right Metric.isClosed_closedBall)
    (fun w hw => hball (Metric.closedBall_subset_ball (half_lt_self hε) hw.2))

end CLI

/-! ## Output 1: linearity, support/locality, degree -/

section Output1Proofs

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M]

/-- The current value is additive on test forms. -/
theorem currentValue_add (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) {η η' : Form E M m} (hη : IsTestForm η) (hη' : IsTestForm η') :
    currentValue hJ b hm θ φ (η + η') =
      currentValue hJ b hm θ φ η + currentValue hJ b hm θ φ η' := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨K, hK, hηK⟩ := hη
  obtain ⟨K', hK', hηK'⟩ := hη'
  unfold currentValue
  rw [DifferentialGeometry.DifferentialForm.wedge_add, castForm_add,
    ComplexManifold.topIntegral_add b _ _ hK hK'
      (vanishesOff_castForm (show 2 + m = n * 2 by omega) (vanishesOff_wedge_right θ hηK))
      (vanishesOff_castForm (show 2 + m = n * 2 by omega) (vanishesOff_wedge_right θ hηK')),
    formDdc_add, castForm_add,
    weightedTopIntegral_add g b hφ ⟨K, hK, vanishesOff_castForm_formDdc hJ hm hK hηK⟩
      ⟨K', hK', vanishesOff_castForm_formDdc hJ hm hK' hηK'⟩]
  ring

/-- The current value is homogeneous on test forms. -/
theorem currentValue_smul (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) (c : ℝ) {η : Form E M m} (hη : IsTestForm η) :
    currentValue hJ b hm θ φ (c • η) = c * currentValue hJ b hm θ φ η := by
  obtain ⟨K, hK, hηK⟩ := hη
  unfold currentValue
  rw [DifferentialGeometry.DifferentialForm.wedge_smul, castForm_smul,
    ComplexManifold.topIntegral_smul, formDdc_smul, castForm_smul,
    weightedTopIntegral_smul g b hφ c ⟨K, hK, vanishesOff_castForm_formDdc hJ hm hK hηK⟩]
  ring

/-- Output 1(i): the current is real-linear on test forms. -/
theorem currentLinearStatement_of_physicalL1Loc
    (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) : currentLinearStatement hJ b hm θ φ :=
  ⟨fun η η' => currentValue_add hJ b hm g θ hφ η.property η'.property,
    fun c η => currentValue_smul hJ b hm g θ hφ c η.property⟩

/-- Output 1(ii): support/locality, via the (★★)-based locality of the weighted integral. -/
theorem currentValue_congr (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {θ θ' : Form E M 2} {φ φ' : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) (hφ' : IsPhysicalL1Loc g φ') {η : Form E M m} {K : Set M}
    (hK : IsCompact K) (hηK : VanishesOff η K) (hθ : ∀ x ∈ K, θ' x = θ x)
    (hφφ : ∀ᵐ x ∂(μ g), x ∈ K → φ' x = φ x) :
    currentValue hJ b hm θ' φ' η = currentValue hJ b hm θ φ η := by
  have hw : wedge θ' η = wedge θ η := by
    apply ContMDiffSection.ext
    intro x
    by_cases hx : x ∈ K
    · change ContinuousAlternatingMap.wedgeProduct (θ' x) (η x) (ContinuousLinearMap.mul ℝ ℝ) =
        ContinuousAlternatingMap.wedgeProduct (θ x) (η x) (ContinuousLinearMap.mul ℝ ℝ)
      rw [hθ x hx]
    · rw [vanishesOff_wedge_right θ' hηK x hx, vanishesOff_wedge_right θ hηK x hx]
  unfold currentValue
  rw [hw, weightedTopIntegral_congr_ae g b hφ hφ' hK
    (vanishesOff_castForm_formDdc hJ hm hK hηK) hφφ]

/-- OUTPUT 1. -/
theorem output1 (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) : Output1 hJ b hm := by
  intro g θ φ _ hφ
  refine ⟨currentLinearStatement_of_physicalL1Loc hJ b hm g θ hφ, ?_, ⟨by omega, by omega⟩,
    fun hn => by omega⟩
  intro θ' φ' η K _ hφ' hK hηK hθθ hφφ
  exact currentValue_congr hJ b hm g hφ hφ' hK hηK hθθ hφφ

end Output1Proofs

/-! ## Output 2(a): the order-2 estimate and LF continuity -/

section Output2a

variable {𝒜 : Set (OpenPartialHomeomorph M E)} {K : Set M}

/-- The order-≤2 jet seminorm of `η` on the `i`-th piece of a partition. -/
def pieceJet {k : ℕ} (P : FiniteChartPartition 𝒜 K) (η : Form E M k) (i : P.ι) : ℝ :=
  ∑ j ∈ Finset.range 3, ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
    ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖

/-- The chart `L¹` norm of a weight on the `i`-th piece. -/
def pieceL1 [MeasurableSpace E] [BorelSpace E] {N : ℕ} (P : FiniteChartPartition 𝒜 K)
    (b : Module.Basis (Fin N) ℝ E) (ψ : M → ℝ) (i : P.ι) : ℝ :=
  ∫ z in (P.chart i) '' (K ∩ tsupport (P.ρ i)), |ψ ((P.chart i).symm z)| ∂b.addHaar

/-- The jet seminorm of a partition piece is nonnegative. -/
theorem pieceJet_nonneg {k : ℕ} (P : FiniteChartPartition 𝒜 K) (η : Form E M k) (i : P.ι) :
    0 ≤ pieceJet P η i :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The weighted `L¹` mass of a partition piece is nonnegative. -/
theorem pieceL1_nonneg [MeasurableSpace E] [BorelSpace E] {N : ℕ}
    (P : FiniteChartPartition 𝒜 K) (b : Module.Basis (Fin N) ℝ E) (ψ : M → ℝ) (i : P.ι) :
    0 ≤ pieceL1 P b ψ i :=
  integral_nonneg fun _ => abs_nonneg _

omit [NormedSpace ℂ E] in
/-- A continuous function on a compact subset of its domain of continuity is bounded by its
supremum there. -/
theorem le_biSup_of_continuousOn {S T : Set E} (hS : IsCompact S) (hST : S ⊆ T) {F : E → ℝ}
    (hF : ContinuousOn F T) {z : E} (hz : z ∈ S) : F z ≤ ⨆ w ∈ S, F w := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hF.mono hST)
  have hbdd : BddAbove (Set.range fun w => ⨆ (_ : w ∈ S), F w) := by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨w, rfl⟩
    refine Real.iSup_le (fun hw => ?_) (le_max_right _ _)
    have h1 := hC w hw
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  refine le_ciSup_of_le hbdd z ?_
  change F z ≤ ⨆ (_ : z ∈ S), F z
  rw [ciSup_pos hz]

/-- Partition estimate of a weighted integral by chart-pullback bounds and the jets of `η`. -/
theorem abs_finiteChartWeightedIntegral_le_pieceJet [MeasurableSpace E] [BorelSpace E]
    {N k : ℕ} (hK : IsCompact K)
    (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K) (b : Module.Basis (Fin N) ℝ E)
    (ψ : M → ℝ)
    (hψ : ∀ i, IntegrableOn (fun z => ψ ((P.chart i).symm z))
      ((P.chart i) '' (K ∩ tsupport (P.ρ i))) b.addHaar)
    (τ : Form E M N) (hτ : VanishesOff τ K) (η : Form E M k) (Λ : P.ι → ℝ)
    (hΛ0 : ∀ i, 0 ≤ Λ i)
    (hΛ : ∀ i, ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      ‖chartPullback (P.chart i) τ z‖ ≤
        Λ i * ∑ j ∈ Finset.range 3,
          ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖) :
    |finiteChartWeightedIntegral P b ψ τ| ≤
      ∑ i, (∏ k', ‖b k'‖) * Λ i * pieceL1 P b ψ i * pieceJet P η i := by
  have hLc : ∀ i, IsCompact ((P.chart i) '' (K ∩ tsupport (P.ρ i))) := fun i =>
    (hK.inter_right (isClosed_tsupport _)).image_of_continuousOn
      ((P.chart i).continuousOn.mono fun x hx => P.tsupport_subset i hx.2)
  have hLt : ∀ i, (P.chart i) '' (K ∩ tsupport (P.ρ i)) ⊆ (P.chart i).target := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (P.chart i).map_source (P.tsupport_subset i hx.2)
  have hBb0 : 0 ≤ ∏ k', ‖b k'‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hsum : ∀ i, ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      ∑ j ∈ Finset.range 3,
          ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖ ≤
        pieceJet P η i := by
    intro i z hz
    refine Finset.sum_le_sum fun j _ => ?_
    have hcont : ContinuousOn (fun w =>
        ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target w‖)
        (P.chart i).target :=
      ((DifferentialForm.contDiffOn_chartPullback (P.chart i)
        (contMDiffOn_symm_of_mem_maximalAtlas
          (ComplexManifold.maximalAtlas_real (P.chart_mem i))) η).continuousOn_iteratedFDerivWithin
        (m := j) (by exact_mod_cast le_top) (P.chart i).open_target.uniqueDiffOn).norm
    exact le_biSup_of_continuousOn (hLc i) (hLt i) hcont hz
  have hA : ∀ i, ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      |chartTopCoefficient (P.chart i) b (P.ρ i • τ) z| ≤
        (∏ k', ‖b k'‖) * (Λ i * pieceJet P η i) := by
    intro i z hz
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_fun_smul, abs_mul,
      DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_chartPullback]
    have hρ : |P.ρ i ((P.chart i).symm z)| ≤ 1 :=
      abs_le.2 ⟨by linarith [P.ρ.nonneg i ((P.chart i).symm z)], P.ρ.le_one i _⟩
    have h1 := ContinuousAlternatingMap.le_opNorm (chartPullback (P.chart i) τ z)
      (fun k' => b k')
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖chartPullback (P.chart i) τ z‖ ≤ Λ i * pieceJet P η i :=
      (hΛ i z hz).trans (mul_le_mul_of_nonneg_left (hsum i z hz) (hΛ0 i))
    calc |P.ρ i ((P.chart i).symm z)| * |chartPullback (P.chart i) τ z (fun k' => b k')|
        ≤ 1 * (‖chartPullback (P.chart i) τ z‖ * ∏ k', ‖b k'‖) :=
          mul_le_mul hρ h1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * ((Λ i * pieceJet P η i) * ∏ k', ‖b k'‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hBb0) zero_le_one
      _ = (∏ k', ‖b k'‖) * (Λ i * pieceJet P η i) := by ring
  refine (abs_finiteChartWeightedIntegral_le P b ψ hK τ hτ hψ
    (fun i => (∏ k', ‖b k'‖) * (Λ i * pieceJet P η i)) hA).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [pieceL1]
  ring

/-- OUTPUT 2(a), the estimate: the exact order-2 seminorm bound on every Fréchet piece, for
every given holomorphic partition. -/
theorem output2a_estimate [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
    [SecondCountableTopology M] (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) (K : Set M) (hK : IsCompact K)
    (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : Form E M m, VanishesOff η K →
      |currentValue hJ b hm θ φ η| ≤
        C * ∑ i, ∑ j ∈ Finset.range 3,
          ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
            ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hLc : ∀ i, IsCompact ((P.chart i) '' (K ∩ tsupport (P.ρ i))) := fun i =>
    (hK.inter_right (isClosed_tsupport _)).image_of_continuousOn
      ((P.chart i).continuousOn.mono fun x hx => P.tsupport_subset i hx.2)
  have hLt : ∀ i, (P.chart i) '' (K ∩ tsupport (P.ρ i)) ⊆ (P.chart i).target := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (P.chart i).map_source (P.tsupport_subset i hx.2)
  choose Λθ hΛθ0 hΛθ using fun i =>
    chartPullback_castForm_wedge_le (show 2 + m = n * 2 by omega) θ (P.chart_mem i) (hLc i)
      (hLt i)
  choose Λd hΛd0 hΛd using fun i =>
    chartPullback_castForm_formDdc_le hJ hm (P.chart_mem i) (hLc i) (hLt i)
  have hBb0 : 0 ≤ ∏ k, ‖b k‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have ha0 : ∀ i, 0 ≤ (∏ k, ‖b k‖) *
      (Λθ i * pieceL1 P b (fun _ => (1 : ℝ)) i + Λd i * pieceL1 P b φ i) := fun i =>
    mul_nonneg hBb0 (add_nonneg (mul_nonneg (hΛθ0 i) (pieceL1_nonneg P b _ i))
      (mul_nonneg (hΛd0 i) (pieceL1_nonneg P b φ i)))
  refine ⟨∑ i, (∏ k, ‖b k‖) *
      (Λθ i * pieceL1 P b (fun _ => (1 : ℝ)) i + Λd i * pieceL1 P b φ i),
    Finset.sum_nonneg fun i _ => ha0 i, fun η hη => ?_⟩
  have hτ1 : VanishesOff (castForm (show 2 + m = n * 2 by omega) (wedge θ η)) K :=
    vanishesOff_castForm _ (vanishesOff_wedge_right θ hη)
  have hτ2 : VanishesOff (castForm hm (formDdc hJ η)) K :=
    vanishesOff_castForm_formDdc hJ hm hK hη
  have e1 : ComplexManifold.topIntegral b (castForm (show 2 + m = n * 2 by omega) (wedge θ η)) =
      finiteChartWeightedIntegral P b (fun _ => (1 : ℝ))
        (castForm (show 2 + m = n * 2 by omega) (wedge θ η)) :=
    (ComplexManifold.topIntegral_eq_finiteChartIntegral P b _ hK hτ1).trans
      (finiteChartWeightedIntegral_one b P _).symm
  have e2 : weightedTopIntegral b φ (castForm hm (formDdc hJ η)) =
      finiteChartWeightedIntegral P b φ (castForm hm (formDdc hJ η)) :=
    weightedTopIntegral_eq_finiteChartWeightedIntegral g hφ P b _ hK hτ2
  have hzero : ∀ i, ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      ‖chartPullback (P.chart i) η z‖ ≤
        ∑ j ∈ Finset.range 3,
          ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖ := by
    intro i z _
    have h0 : ‖iteratedFDerivWithin ℝ 0 (chartPullback (P.chart i) η) (P.chart i).target z‖ ≤
        ∑ j ∈ Finset.range 3,
          ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖ :=
      Finset.single_le_sum
        (f := fun j => ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η)
          (P.chart i).target z‖) (fun j _ => norm_nonneg _) (by simp)
    rwa [norm_iteratedFDerivWithin_zero] at h0
  have b1 := abs_finiteChartWeightedIntegral_le_pieceJet hK P b (fun _ => (1 : ℝ))
    (fun i => (integrableOn_const (hLc i).measure_lt_top.ne :
      IntegrableOn (fun _ : E => (1 : ℝ)) ((P.chart i) '' (K ∩ tsupport (P.ρ i))) b.addHaar))
    _ hτ1 η Λθ hΛθ0
    (fun i z hz => (hΛθ i η z hz).trans (mul_le_mul_of_nonneg_left (hzero i z hz) (hΛθ0 i)))
  have b2 := abs_finiteChartWeightedIntegral_le_pieceJet hK P b φ
    (fun i => integrableOn_comp_symm_of_physicalL1Loc g hφ (P.chart_mem i) b (hLc i) (hLt i))
    _ hτ2 η Λd hΛd0 (fun i z hz => hΛd i η z hz)
  calc |currentValue hJ b hm θ φ η|
      = |finiteChartWeightedIntegral P b (fun _ => (1 : ℝ))
            (castForm (show 2 + m = n * 2 by omega) (wedge θ η)) +
          finiteChartWeightedIntegral P b φ (castForm hm (formDdc hJ η))| := by
        unfold currentValue
        rw [e1, e2]
    _ ≤ |finiteChartWeightedIntegral P b (fun _ => (1 : ℝ))
            (castForm (show 2 + m = n * 2 by omega) (wedge θ η))| +
          |finiteChartWeightedIntegral P b φ (castForm hm (formDdc hJ η))| := abs_add_le _ _
    _ ≤ (∑ i, (∏ k, ‖b k‖) * Λθ i * pieceL1 P b (fun _ => (1 : ℝ)) i * pieceJet P η i) +
          ∑ i, (∏ k, ‖b k‖) * Λd i * pieceL1 P b φ i * pieceJet P η i := add_le_add b1 b2
    _ = ∑ i, ((∏ k, ‖b k‖) *
          (Λθ i * pieceL1 P b (fun _ => (1 : ℝ)) i + Λd i * pieceL1 P b φ i)) *
            pieceJet P η i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, ((∏ k, ‖b k‖) *
          (Λθ i * pieceL1 P b (fun _ => (1 : ℝ)) i + Λd i * pieceL1 P b φ i)) *
            ∑ i', pieceJet P η i' :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i' _ => pieceJet_nonneg P η i') (Finset.mem_univ i)) (ha0 i)
    _ = (∑ i, (∏ k, ‖b k‖) *
          (Λθ i * pieceL1 P b (fun _ => (1 : ℝ)) i + Λd i * pieceL1 P b φ i)) *
            ∑ i, pieceJet P η i := by
        rw [Finset.sum_mul]

/-- OUTPUT 2(a), continuity in the native LF topology (via L3 / frozen L2 O2). -/
theorem output2a_continuous [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [T2Space M] [SecondCountableTopology M] (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) (hlin : currentLinearStatement hJ b hm θ φ) :
    @Continuous _ _ (testTopology E M m) _ (currentLinear hJ b hm θ φ hlin) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  refine continuous_testLinear_of_jetBound (currentLinear hJ b hm θ φ hlin) fun K hK => ?_
  obtain ⟨P⟩ := ComplexManifold.exists_finiteChartPartition_holomorphic (E := E) hK
  obtain ⟨C, -, hC⟩ := output2a_estimate hJ b hm g θ hφ K hK P
  exact ⟨P, C, fun η hη => hC η hη⟩

/-- OUTPUT 2(a), in the exact shape of the contract conjunct. -/
theorem output2a_clause [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
    [SecondCountableTopology M] (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) (hlin : currentLinearStatement hJ b hm θ φ) :
    @Continuous _ _ (testTopology E M m) _ (currentLinear hJ b hm θ φ hlin) ∧
    (∀ (K : Set M), IsCompact K →
      ∀ (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η : Form E M m, VanishesOff η K →
        |currentValue hJ b hm θ φ η| ≤
          C * ∑ i, ∑ j ∈ Finset.range 3,
            ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
              ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖) :=
  ⟨output2a_continuous hJ b hm g θ hφ hlin, fun K hK P => output2a_estimate hJ b hm g θ hφ K hK P⟩

end Output2a

/-! ## Output 2(c): smooth agreement, transpose sign `+1` -/

section Output2c

/-- (L4r) The ddᶜ-pairing for a BUNDLED smooth weight `u`; every step is an explicit `have`. -/
theorem weightedTopIntegral_castForm_formDdc_eq_smooth [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M]
    (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (η : Form E M m) {K : Set M} (hK : IsCompact K) (hηK : VanishesOff η K) :
    weightedTopIntegral b u (castForm hm (formDdc hJ η)) =
      ComplexManifold.topIntegral b
        (castForm (show 2 + m = n * 2 by omega)
          (wedge (manifoldDdc (J (E := E) (M := M)) u u.contMDiff) η)) := by
  have h11 : m + 1 + 1 = n * 2 := by omega
  have h1m : 1 + (m + 1) = n * 2 := by omega
  have h2m : 2 + m = n * 2 := by omega
  have hdc : VanishesOff (formDc hJ η) K := vanishesOff_formDc hJ hK hηK
  have hτ : VanishesOff (castForm hm (formDdc hJ η)) K :=
    vanishesOff_castForm_formDdc hJ hm hK hηK
  have s1 : weightedTopIntegral b u (castForm hm (formDdc hJ η)) =
      ComplexManifold.topIntegral b (u • castForm hm (formDdc hJ η)) :=
    weightedTopIntegral_eq_topIntegral_smul b u u (fun _ => rfl) _ ⟨K, hK, hτ⟩
  have s2 : u • castForm hm (formDdc hJ η) =
      castForm h11 (u • exteriorDerivative (formDc hJ η)) :=
    (castForm_fun_smul h11 u (exteriorDerivative (formDc hJ η))).symm
  have s3 : ComplexManifold.topIntegral b (castForm h11 (u • exteriorDerivative (formDc hJ η))) =
      -ComplexManifold.topIntegral b (castForm h11 (differentialWedge u (formDc hJ η))) :=
    topIntegral_castForm_smul_exteriorDerivative h11 b u (formDc hJ η) hK hdc
  have s4 : castForm h11 (differentialWedge u (formDc hJ η)) =
      -castForm h1m (wedge (manifoldDc (J (E := E) (M := M)) u u.contMDiff)
        (exteriorDerivative (jPullback hJ η))) :=
    castForm_differentialWedge_formDc hJ b hm u u.contMDiff η
  have s5 : ComplexManifold.topIntegral b (castForm h1m
        (wedge (manifoldDc (J (E := E) (M := M)) u u.contMDiff)
          (exteriorDerivative (jPullback hJ η)))) =
      ComplexManifold.topIntegral b (castForm h2m
        (wedge (exteriorDerivative (manifoldDc (J (E := E) (M := M)) u u.contMDiff))
          (jPullback hJ η))) :=
    topIntegral_castForm_wedge_one_exteriorDerivative b _ _ hK (vanishesOff_jPullback hJ hηK)
      h1m h2m
  have s6 : castForm h2m
        (wedge (exteriorDerivative (manifoldDc (J (E := E) (M := M)) u u.contMDiff))
          (jPullback hJ η)) =
      castForm h2m (wedge (manifoldDdc (J (E := E) (M := M)) u u.contMDiff) η) :=
    castForm_wedge_manifoldDdc_jPullback hJ b h2m u u.contMDiff η
  rw [s1, s2, s3, s4, topIntegral_neg_form, neg_neg, s5, s6]

/-- The ddᶜ-pairing of a smooth weight: `∫ φ · ddᶜη = ∫ ddᶜφ ∧ η` for test forms `η`. -/
theorem weightedTopIntegral_castForm_formDdc_eq [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [SecondCountableTopology M]
    (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) {φ : M → ℝ}
    (hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) (η : Form E M m) {K : Set M} (hK : IsCompact K)
    (hηK : VanishesOff η K) :
    weightedTopIntegral b φ (castForm hm (formDdc hJ η)) =
      ComplexManifold.topIntegral b
        (castForm (show 2 + m = n * 2 by omega)
          (wedge (manifoldDdc (J (E := E) (M := M)) φ hφs) η)) :=
  weightedTopIntegral_castForm_formDdc_eq_smooth hJ b hm ⟨φ, hφs⟩ η hK hηK

/-- OUTPUT 2(c), in the exact shape of the contract conjunct. -/
theorem output2c_clause [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
    [SecondCountableTopology M] (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) (θ : Form E M 2) (φ : M → ℝ) :
    ∀ (hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) (η : Form E M m), IsTestForm η →
      currentValue hJ b hm θ φ η =
        ComplexManifold.topIntegral b
          (castForm (by omega) (wedge (θ + manifoldDdc (J (E := E) (M := M)) φ hφs) η)) := by
  intro hφs η hη
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨K, hK, hηK⟩ := hη
  have hsplit : castForm (show 2 + m = n * 2 by omega)
      (wedge (θ + manifoldDdc (J (E := E) (M := M)) φ hφs) η) =
      castForm (show 2 + m = n * 2 by omega) (wedge θ η) +
        castForm (show 2 + m = n * 2 by omega)
          (wedge (manifoldDdc (J (E := E) (M := M)) φ hφs) η) := by
    rw [DifferentialGeometry.DifferentialForm.add_wedge, castForm_add]
  rw [hsplit, ComplexManifold.topIntegral_add b _ _ hK hK
      (vanishesOff_castForm (show 2 + m = n * 2 by omega) (vanishesOff_wedge_right θ hηK))
      (vanishesOff_castForm (show 2 + m = n * 2 by omega) (vanishesOff_wedge_right _ hηK)),
    ← weightedTopIntegral_castForm_formDdc_eq hJ b hm hφs η hK hηK]
  rfl

end Output2c

end ComplexManifold.PotentialCurrent
