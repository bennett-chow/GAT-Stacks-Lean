/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper1, Claude-assisted)
-/
/-
UNIT L5r — repair of unit L5 (Output 3 and Output 5 (a)–(c)) from the P027 compiler
diagnostics (`attempts/P027/19-ConvergenceRestriction.DIAGNOSTICS.txt`). Every contract statement
and every declaration name is unchanged.

STATUS: elaborated in the final whole-chain run. No `sorry`, `admit`, `axiom`, `native_decide` or
placeholder proof, and no hypothesis containing its conclusion.

Base: A05 `RicciFlow.Analysis.Complex.CanonicalPotentialCurrent` (sha256 2cdcd1b9…b507).
Owned modules imported, names used unchanged: TestForms, WeightedIntegral, CurrentLinear,
JPullbackSmooth (parent line, kept) and the parent module SubtypeRestriction, which supplies
R15 `chartPullback_castForm_wedge_le_mul`, R16 `castForm_pullback_subtypeVal` and
R17 `formDdc_pullback_subtypeVal` (used by name only).
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TestForms
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.WeightedIntegral
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.CurrentLinear
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullbackSmooth
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.SubtypeRestriction
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-!
# The canonical potential current: convergence (Output 3) and restriction (Output 5)

Helper1 unit L5 (repaired as L5r). Physical densities; the explicit Output 3 bound and the
convergence of the current; the one-chart formula 5(a); restriction to an open set `U` with its
restricted metric 5(b); identification `φ = ψ` a.e. on `U` and the smooth formula 5(c).

On every open set `U` the measurable structure is the Borel σ-algebra of `U`, exactly as for the
contract measure `μ (M := U) (g.restrictOpen U)` and in DG `Measure/OpenSubtype`.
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

universe uE uM

/-! ## §0 (contract binders, minimal form) -/

-- (L5r) Only the binders every lemma uses (`unusedSectionVars`); the other §0 instances are
-- section variables or theorem binders below, exactly where they are used.
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- The Borel σ-algebra of the ORIGINAL topology (A05: `private`).
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- (L5r) The Borel σ-algebra of every open set `U`, as in DG `Measure/OpenSubtype`: the contract
-- measure `μ (M := U) …` and the DG restriction lemmas are stated for `borel U`, so instance
-- search on `↥U` must not return Mathlib's comap instance `Subtype.instMeasurableSpace`.
private local instance (priority := high) (U : TopologicalSpace.Opens M) :
    MeasurableSpace U :=
  borel U
private local instance (priority := high) (U : TopologicalSpace.Opens M) : BorelSpace U :=
  ⟨rfl⟩

-- (repair 1, project review; A03) Local compactness is derived from the finite-dimensional charted
-- structure and supplied by a proof-local `let` where it is needed.

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-! ## Densities and physical integrability -/

section Density

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- A continuous function is locally integrable for the native Riemannian measure. -/
theorem isPhysicalL1Loc_of_continuous [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {ψ : M → ℝ} (hψ : Continuous ψ) : IsPhysicalL1Loc g ψ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have : IsFiniteMeasureOnCompacts (μ g) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasureOnCompacts
      (I := 𝓘(ℝ, E)) (M := M) g
  change LocallyIntegrable ψ (μ g)
  exact hψ.locallyIntegrable

/-- The density of a form vanishing off a compact set is integrable. -/
theorem integrable_formDensity_of_vanishesOff [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (σ : Form E M N) {K : Set M} (hK : IsCompact K) (hσ : VanishesOff σ K) :
    Integrable (formDensity g b σ) (μ g) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have : IsFiniteMeasureOnCompacts (μ g) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasureOnCompacts
      (I := 𝓘(ℝ, E)) (M := M) g
  exact (continuous_formDensity g b σ).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun x hx => formDensity_eq_zero_of_vanish g b (hσ x hx))

/-- The density of a form vanishing off a compact set is bounded. -/
theorem exists_bound_formDensity [FiniteDimensional ℂ E] [T2Space M] {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (σ : Form E M N)
    {K : Set M} (hK : IsCompact K) (hσ : VanishesOff σ K) :
    ∃ A : ℝ, ∀ x, |formDensity g b σ x| ≤ A := by
  obtain ⟨C, hC⟩ := (continuous_formDensity g b σ).bounded_above_of_compact_support
    (HasCompactSupport.intro hK fun x hx => formDensity_eq_zero_of_vanish g b (hσ x hx))
  exact ⟨C, fun x => (Real.norm_eq_abs _).symm.le.trans (hC x)⟩

/-- (★★) with weight one: the oriented integral is the physical integral of the density. -/
theorem topIntegral_eq_integral_formDensity [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [SecondCountableTopology M] {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (σ : Form E M N) (hσ : IsTestForm σ) :
    ComplexManifold.topIntegral b σ = ∫ x, formDensity g b σ x ∂(μ g) := by
  have h1 : IsPhysicalL1Loc g (fun _ => (1 : ℝ)) := isPhysicalL1Loc_of_continuous g continuous_const
  rw [← weightedTopIntegral_one b σ, weightedTopIntegral_eq_integral g h1 b σ hσ]
  simp only [one_mul]

/-- The weight part of the Output 3 bound. -/
theorem abs_weightedTopIntegral_sub_le [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [SecondCountableTopology M] {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) {φ φ' : M → ℝ}
    (hφ' : IsPhysicalL1Loc g φ') (hφ : IsPhysicalL1Loc g φ) {τ : Form E M N} {K : Set M}
    (hK : IsCompact K) (hτ : VanishesOff τ K) {A : ℝ} (hA : ∀ x, |formDensity g b τ x| ≤ A) :
    |weightedTopIntegral b φ' τ - weightedTopIntegral b φ τ| ≤
      A * ∫ x in K, |φ' x - φ x| ∂(μ g) := by
  have hK0 : ∫ x in K, (φ' x - φ x) * formDensity g b τ x ∂(μ g) =
      ∫ x, (φ' x - φ x) * formDensity g b τ x ∂(μ g) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [formDensity_eq_zero_of_vanish g b (hτ x hx), mul_zero]
  have he : weightedTopIntegral b φ' τ - weightedTopIntegral b φ τ =
      ∫ x in K, (φ' x - φ x) * formDensity g b τ x ∂(μ g) := by
    rw [hK0, weightedTopIntegral_eq_integral g hφ' b τ ⟨K, hK, hτ⟩,
      weightedTopIntegral_eq_integral g hφ b τ ⟨K, hK, hτ⟩,
      ← integral_sub (integrable_mul_formDensity g b hφ' τ hK hτ)
        (integrable_mul_formDensity g b hφ τ hK hτ)]
    exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  have hint : IntegrableOn (fun x => |φ' x - φ x|) K (μ g) :=
    (Integrable.sub (LocallyIntegrable.integrableOn_isCompact hφ' hK)
      (LocallyIntegrable.integrableOn_isCompact hφ hK)).abs
  rw [he]
  calc |∫ x in K, (φ' x - φ x) * formDensity g b τ x ∂(μ g)|
      ≤ ∫ x in K, |(φ' x - φ x) * formDensity g b τ x| ∂(μ g) := abs_integral_le_integral_abs
    _ ≤ ∫ x in K, A * |φ' x - φ x| ∂(μ g) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (Integrable.const_mul hint A)
          (Eventually.of_forall fun x => by
            change |(φ' x - φ x) * formDensity g b τ x| ≤ A * |φ' x - φ x|
            rw [abs_mul, mul_comm A]
            exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _))
    _ = A * ∫ x in K, |φ' x - φ x| ∂(μ g) := integral_const_mul A _

end Density

/-! ## Output 3 -/

section Output3Proofs

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M]

/-- OUTPUT 3, the explicit bound (for one pair of backgrounds and potentials). -/
theorem currentValue_sub_le (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {θ θ' : Form E M 2} {φ φ' : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) (hφ' : IsPhysicalL1Loc g φ') {η : Form E M m} {K : Set M}
    (hK : IsCompact K) (hη : VanishesOff η K) {A B : ℝ}
    (hA : ∀ x, |formDensity g b (castForm hm (formDdc hJ η)) x| ≤ A)
    (hB : ∀ x ∈ K,
      |formDensity g b (castForm (show 2 + m = n * 2 by omega) (wedge (θ' - θ) η)) x| ≤ B) :
    |currentValue hJ b hm θ' φ' η - currentValue hJ b hm θ φ η| ≤
      B * (μ g K).toReal + A * ∫ x in K, |φ' x - φ x| ∂(μ g) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have : IsFiniteMeasureOnCompacts (μ g) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasureOnCompacts
      (I := 𝓘(ℝ, E)) (M := M) g
  have h2 : 2 + m = n * 2 := by omega
  have hτ : VanishesOff (castForm hm (formDdc hJ η)) K := vanishesOff_castForm_formDdc hJ hm hK hη
  have hσ' : VanishesOff (castForm h2 (wedge θ' η)) K :=
    vanishesOff_castForm h2 (vanishesOff_wedge_right θ' hη)
  have hσ : VanishesOff (castForm h2 (wedge θ η)) K :=
    vanishesOff_castForm h2 (vanishesOff_wedge_right θ hη)
  have hΔ : VanishesOff (castForm h2 (wedge (θ' - θ) η)) K :=
    vanishesOff_castForm h2 (vanishesOff_wedge_right (θ' - θ) hη)
  have hdec : castForm h2 (wedge (θ' - θ) η) =
      castForm h2 (wedge θ' η) + (-1 : ℝ) • castForm h2 (wedge θ η) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ θ, DifferentialGeometry.DifferentialForm.add_wedge,
      DifferentialGeometry.DifferentialForm.smul_wedge, castForm_add, castForm_smul]
  have hΔpt : ∀ x, formDensity g b (castForm h2 (wedge (θ' - θ) η)) x =
      formDensity g b (castForm h2 (wedge θ' η)) x -
        formDensity g b (castForm h2 (wedge θ η)) x := by
    intro x
    rw [hdec, formDensity_add, formDensity_smul]
    ring
  have hK0 : ∫ x in K, formDensity g b (castForm h2 (wedge (θ' - θ) η)) x ∂(μ g) =
      ∫ x, formDensity g b (castForm h2 (wedge (θ' - θ) η)) x ∂(μ g) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      formDensity_eq_zero_of_vanish g b (hΔ x hx)
  have hθpart : ComplexManifold.topIntegral b (castForm h2 (wedge θ' η)) -
      ComplexManifold.topIntegral b (castForm h2 (wedge θ η)) =
      ∫ x in K, formDensity g b (castForm h2 (wedge (θ' - θ) η)) x ∂(μ g) := by
    rw [hK0, topIntegral_eq_integral_formDensity g b (castForm h2 (wedge θ' η)) ⟨K, hK, hσ'⟩,
      topIntegral_eq_integral_formDensity g b (castForm h2 (wedge θ η)) ⟨K, hK, hσ⟩,
      ← integral_sub (integrable_formDensity_of_vanishesOff g b _ hK hσ')
        (integrable_formDensity_of_vanishesOff g b _ hK hσ)]
    exact integral_congr_ae (Eventually.of_forall fun x => (hΔpt x).symm)
  have bound1 : |∫ x in K, formDensity g b (castForm h2 (wedge (θ' - θ) η)) x ∂(μ g)| ≤
      B * (μ g K).toReal := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ g)
      (f := fun x => formDensity g b (castForm h2 (wedge (θ' - θ) η)) x) hK.measure_lt_top
      (fun x hx => (Real.norm_eq_abs _).le.trans (hB x hx))
    rw [Real.norm_eq_abs, measureReal_def] at h1
    exact h1
  have bound2 := abs_weightedTopIntegral_sub_le g b hφ' hφ hK hτ hA
  unfold currentValue
  rw [add_sub_add_comm, hθpart]
  exact (abs_add_le _ _).trans (add_le_add bound1 bound2)

/-- θ-part of the convergence: chart-pullback convergence of the backgrounds on compacts
(the literal `SmoothlyTendsto`, unfolded by frozen L2) gives convergence of `∫ θⱼ ∧ η`. -/
theorem tendsto_topIntegral_castForm_wedge {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E)
    (h : 2 + m = n * 2) {θs : ℕ → Form E M 2} {θ : Form E M 2} (hθ : SmoothlyTendsto θs θ)
    (η : Form E M m) {K : Set M} (hK : IsCompact K) (hη : VanishesOff η K) :
    Tendsto (fun j => ComplexManifold.topIntegral b (castForm h (wedge (θs j) η))) atTop
      (𝓝 (ComplexManifold.topIntegral b (castForm h (wedge θ η)))) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨P⟩ := ComplexManifold.exists_finiteChartPartition_holomorphic (E := E) hK
  have hLc : ∀ i, IsCompact ((P.chart i) '' (K ∩ tsupport (P.ρ i))) := fun i =>
    (hK.inter_right (isClosed_tsupport _)).image_of_continuousOn
      ((P.chart i).continuousOn.mono fun x hx => P.tsupport_subset i hx.2)
  have hLt : ∀ i, (P.chart i) '' (K ∩ tsupport (P.ρ i)) ⊆ (P.chart i).target := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (P.chart i).map_source (P.tsupport_subset i hx.2)
  have hes : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (P.chart i).symm (P.chart i).target := fun i =>
    contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real (P.chart_mem i))
  obtain ⟨Cw, hCw0, hCw⟩ := chartPullback_castForm_wedge_le_mul (E := E) (M := M) h
  have hMη : ∀ i, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      ‖chartPullback (P.chart i) η z‖ ≤ Mi := by
    intro i
    obtain ⟨C, hC⟩ := (hLc i).exists_bound_of_continuousOn
      ((DifferentialGeometry.DifferentialForm.contDiffOn_chartPullback (P.chart i) (hes i)
        η).continuousOn.mono (hLt i))
    exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩
  choose Mη hMη0 hMη using hMη
  have hBb0 : 0 ≤ ∏ k, ‖b k‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  set Cst : ℝ := ∑ i, (∏ k, ‖b k‖) * Cw * Mη i * pieceL1 P b (fun _ => (1 : ℝ)) i with hCst
  have hCst0 : 0 ≤ Cst :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hBb0 hCw0) (hMη0 i)) (pieceL1_nonneg P b _ i)
  have hclose := (tendsto_formSmooth_iff_dist (F := θs) (l := atTop) (β := θ)).1 hθ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (Cst + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hev : ∀ᶠ j in atTop, ∀ i, ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      ‖chartPullback (P.chart i) (θs j) z - chartPullback (P.chart i) θ z‖ < δ := by
    rw [Filter.eventually_all]
    intro i
    have hSc : IsCompact (Subtype.val ⁻¹' ((P.chart i) '' (K ∩ tsupport (P.ρ i))) :
        Set (P.chart i).target) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
        (fun z hz => ⟨⟨z, hLt i hz⟩, rfl⟩)).2 (hLc i)
    filter_upwards [hclose ⟨P.chart i, ComplexManifold.maximalAtlas_real (P.chart_mem i)⟩ 0 _
      hSc δ hδ] with j hj z hz
    have h1 := hj ⟨z, hLt i hz⟩ hz
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.dist_map] at h1
    rw [dist_comm, dist_eq_norm] at h1
    exact h1
  filter_upwards [hev] with j hj
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Form E M 2, Δ = θs j + (-1 : ℝ) • θ := ⟨_, rfl⟩
  have hθj : θs j = θ + Δ := by
    rw [hΔ, neg_one_smul]
    abel
  have hv0 : VanishesOff (castForm h (wedge θ η)) K :=
    vanishesOff_castForm h (vanishesOff_wedge_right θ hη)
  have hvΔ : VanishesOff (castForm h (wedge Δ η)) K :=
    vanishesOff_castForm h (vanishesOff_wedge_right Δ hη)
  have hsplit : ComplexManifold.topIntegral b (castForm h (wedge (θs j) η)) =
      ComplexManifold.topIntegral b (castForm h (wedge θ η)) +
        ComplexManifold.topIntegral b (castForm h (wedge Δ η)) := by
    rw [hθj, DifferentialGeometry.DifferentialForm.add_wedge, castForm_add,
      ComplexManifold.topIntegral_add b _ _ hK hK hv0 hvΔ]
  rw [Real.dist_eq, hsplit, add_sub_cancel_left]
  have e1 : ComplexManifold.topIntegral b (castForm h (wedge Δ η)) =
      finiteChartWeightedIntegral P b (fun _ => (1 : ℝ)) (castForm h (wedge Δ η)) :=
    (ComplexManifold.topIntegral_eq_finiteChartIntegral P b _ hK hvΔ).trans
      (finiteChartWeightedIntegral_one b P _).symm
  have hA : ∀ i, ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      |chartTopCoefficient (P.chart i) b (P.ρ i • castForm h (wedge Δ η)) z| ≤
        (∏ k, ‖b k‖) * Cw * Mη i * δ := by
    intro i z hz
    have hΔz : ‖chartPullback (P.chart i) Δ z‖ < δ := by
      have hc : chartPullback (P.chart i) Δ =
          chartPullback (P.chart i) (θs j) + (-1 : ℝ) • chartPullback (P.chart i) θ := by
        rw [hΔ, chartPullback_add_neg_smul]
      rw [hc, Pi.add_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg]
      exact hj i z hz
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_fun_smul, abs_mul,
      DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_chartPullback]
    have hρ : |P.ρ i ((P.chart i).symm z)| ≤ 1 :=
      abs_le.2 ⟨by linarith [P.ρ.nonneg i ((P.chart i).symm z)], P.ρ.le_one i _⟩
    have h1 := ContinuousAlternatingMap.le_opNorm
      (chartPullback (P.chart i) (castForm h (wedge Δ η)) z) (fun k => b k)
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖chartPullback (P.chart i) (castForm h (wedge Δ η)) z‖ ≤ Cw * δ * Mη i :=
      (hCw (P.chart i) Δ η z).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hΔz.le hCw0) (hMη i z hz) (norm_nonneg _)
          (mul_nonneg hCw0 hδ.le))
    calc |P.ρ i ((P.chart i).symm z)| *
          |chartPullback (P.chart i) (castForm h (wedge Δ η)) z (fun k => b k)|
        ≤ 1 * (‖chartPullback (P.chart i) (castForm h (wedge Δ η)) z‖ * ∏ k, ‖b k‖) :=
          mul_le_mul hρ h1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * ((Cw * δ * Mη i) * ∏ k, ‖b k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hBb0) zero_le_one
      _ = (∏ k, ‖b k‖) * Cw * Mη i * δ := by ring
  have hbound := abs_finiteChartWeightedIntegral_le P b (fun _ => (1 : ℝ)) hK _ hvΔ
    (fun i => (integrableOn_const (hLc i).measure_lt_top.ne :
      IntegrableOn (fun _ : E => (1 : ℝ)) ((P.chart i) '' (K ∩ tsupport (P.ρ i))) b.addHaar))
    (fun i => (∏ k, ‖b k‖) * Cw * Mη i * δ) hA
  rw [e1]
  calc |finiteChartWeightedIntegral P b (fun _ => (1 : ℝ)) (castForm h (wedge Δ η))|
      ≤ ∑ i, (∏ k, ‖b k‖) * Cw * Mη i * δ * pieceL1 P b (fun _ => (1 : ℝ)) i := hbound
    _ = δ * Cst := by
        rw [hCst, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ < ε := by
        rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- OUTPUT 3. -/
theorem output3 (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) : Output3 hJ b hm := by
  intro g θ φ _ hφ _ S η K hK hη
  have hτ : VanishesOff (castForm hm (formDdc hJ η)) K := vanishesOff_castForm_formDdc hJ hm hK hη
  have hφs : ∀ j, IsPhysicalL1Loc g (S.φs j) := fun j =>
    isPhysicalL1Loc_of_continuous g (S.smooth j).continuous
  have hA := exists_bound_formDensity g b (castForm hm (formDdc hJ η)) hK hτ
  refine ⟨hA, fun A B hA' hB j => currentValue_sub_le hJ b hm g hφ (hφs j) hK hη hA' (hB j), ?_⟩
  obtain ⟨A, hA'⟩ := hA
  have hlim1 := tendsto_topIntegral_castForm_wedge b (show 2 + m = n * 2 by omega)
    S.θ_tendsto η hK hη
  have hlim2 : Tendsto (fun j => weightedTopIntegral b (S.φs j) (castForm hm (formDdc hJ η)))
      atTop (𝓝 (weightedTopIntegral b φ (castForm hm (formDdc hJ η)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (S.φ_tendsto K hK).const_mul A
    rw [mul_zero] at h0
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h0
    rw [Real.norm_eq_abs]
    exact abs_weightedTopIntegral_sub_le g b (hφs j) hφ hK hτ hA'
  exact hlim1.add hlim2

end Output3Proofs

/-! ## Output 5(a): one holomorphic chart -/

section Output5a

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M]

/-- Output 5 (a): the one-chart formula for test forms supported in a holomorphic chart domain. -/
theorem output5a_clause (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) :
    ∀ (c : OpenPartialHomeomorph M E), c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M →
      ∀ (η : Form E M m) (K : Set M), IsCompact K → K ⊆ c.source → VanishesOff η K →
        currentValue hJ b hm θ φ η =
          chartTopIntegral c b (castForm (by omega) (wedge θ η)) +
            weightedChartIntegral c b φ (castForm hm (formDdc hJ η)) := by
  intro c hc η K hK hKs hη
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hσ : VanishesOff (castForm (show 2 + m = n * 2 by omega) (wedge θ η)) K :=
    vanishesOff_castForm _ (vanishesOff_wedge_right θ hη)
  have hτ : VanishesOff (castForm hm (formDdc hJ η)) K := vanishesOff_castForm_formDdc hJ hm hK hη
  unfold currentValue
  rw [ComplexManifold.topIntegral_eq_chartTopIntegral hc b _ hK hKs hσ,
    weightedTopIntegral_eq_integral g hφ b (castForm hm (formDdc hJ η)) ⟨K, hK, hτ⟩,
    (weightedChartIntegral_eq_integral g hφ hc b (castForm hm (formDdc hJ η)) hK hKs hτ).1]

end Output5a

/-! ## Fatou: an L¹ limit and a pointwise limit agree almost everywhere -/

section Fatou

/-- If `fsⱼ → f` in `L¹(ν)` and `fsⱼ → f₀` pointwise, then `f = f₀` `ν`-a.e. (Fatou's lemma). -/
theorem ae_eq_of_tendsto_integral_abs_sub {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {fs : ℕ → X → ℝ} {f f₀ : X → ℝ} (hint : ∀ j, Integrable (fun x => |fs j x - f x|) ν)
    (hL1 : Tendsto (fun j => ∫ x, |fs j x - f x| ∂ν) atTop (𝓝 0))
    (hpt : ∀ x, Tendsto (fun j => fs j x) atTop (𝓝 (f₀ x)))
    (hmeas : AEMeasurable (fun x => f₀ x - f x) ν) :
    ∀ᵐ x ∂ν, f x = f₀ x := by
  have hfatou := lintegral_liminf_le' (μ := ν) (u := atTop)
    (f := fun j x => ENNReal.ofReal |fs j x - f x|)
    fun j => (hint j).aemeasurable.ennreal_ofReal
  have hlim : Tendsto (fun j => ∫⁻ x, ENNReal.ofReal |fs j x - f x| ∂ν) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hL1
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun j =>
      ofReal_integral_eq_lintegral_ofReal (hint j) (Eventually.of_forall fun _ => abs_nonneg _)
  have hli : ∀ x, liminf (fun j => ENNReal.ofReal |fs j x - f x|) atTop =
      ENNReal.ofReal |f₀ x - f x| := fun x =>
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (((hpt x).sub tendsto_const_nhds).abs)).liminf_eq
  have hle : ∫⁻ x, ENNReal.ofReal |f₀ x - f x| ∂ν ≤ 0 :=
    calc ∫⁻ x, ENNReal.ofReal |f₀ x - f x| ∂ν
        = ∫⁻ x, liminf (fun j => ENNReal.ofReal |fs j x - f x|) atTop ∂ν :=
          lintegral_congr fun x => (hli x).symm
      _ ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal |fs j x - f x| ∂ν) atTop := hfatou
      _ = 0 := hlim.liminf_eq
  have hm : AEMeasurable (fun x => ENNReal.ofReal |f₀ x - f x|) ν :=
    (continuous_abs.measurable.comp_aemeasurable hmeas).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' hm).1 (nonpos_iff_eq_zero.1 hle)] with x hx
  have h2 : ENNReal.ofReal |f₀ x - f x| = 0 := hx
  have h3 : f₀ x - f x = 0 := abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 h2)
  linarith

end Fatou

/-! ## Restriction to an open set -/

section Restriction

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M)

/-- The density of a pulled-back form for the restricted metric is the density downstairs. -/
theorem formDensity_pullback_subtypeVal [FiniteDimensional ℂ E] [T2Space M] {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E M N) (y : U) :
    formDensity (M := U) (g.restrictOpen U) b
        (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val τ) y =
      formDensity g b τ y := by
  have h1 : (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val τ) y
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) y)) =
      τ (y : M) (fun i => (b i : TangentSpace 𝓘(ℝ, E) (y : M))) := by
    change τ (y : M) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) y (b i)) = _
    exact congrArg (τ (y : M)) (funext fun i =>
      DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) U y (b i))
  exact congrArg (fun t => t / Real.sqrt (Matrix.det (Matrix.of fun i j =>
    g.inner (y : M) (b i) (b j)))) h1

/-- Pulled-back forms vanish off the preimage. -/
theorem vanishesOff_pullback_subtypeVal {k : ℕ} {τ : Form E M k} {K : Set M}
    (hτ : VanishesOff τ K) :
    VanishesOff (M := U) (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val τ)
      (Subtype.val ⁻¹' K) := by
  intro y hy
  rw [DifferentialGeometry.DifferentialForm.pullback_apply, hτ (y : M) hy]
  ext v
  rfl

/-- Physical local integrability restricts to open sets (restricted metric). -/
theorem isPhysicalL1Loc_restrictOpen [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) :
    IsPhysicalL1Loc (M := U) (g.restrictOpen U) (fun x : U => φ x) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  -- (P029) state the embedding on `↥U`, so its σ-algebra is this file's `borel U` instance
  -- (on `{x // x ∈ ↑U}` instance search finds Mathlib's comap `Subtype.instMeasurableSpace`)
  have hme : MeasurableEmbedding (Subtype.val : U → M) :=
    Topology.IsOpenEmbedding.measurableEmbedding (show Topology.IsOpenEmbedding
      (Subtype.val : U → M) from U.isOpen.isOpenEmbedding_subtypeVal)
  have hmap : Measure.map (Subtype.val : U → M) (μ (M := U) (g.restrictOpen U)) =
      (μ g).restrict U :=
    DifferentialGeometry.Integral.Measure.map_riemannianVolumeMeasure_restrictOpen
      (I := 𝓘(ℝ, E)) g U
  change LocallyIntegrable (fun x : U => φ x) (μ (M := U) (g.restrictOpen U))
  rw [locallyIntegrable_iff]
  intro C hC
  have h1 : IntegrableOn φ (Subtype.val '' C)
      (Measure.map Subtype.val (μ (M := U) (g.restrictOpen U))) := by
    rw [hmap]
    exact (LocallyIntegrable.integrableOn_isCompact hφ
      (hC.image continuous_subtype_val)).mono_measure Measure.restrict_le_self
  have h2 := hme.integrableOn_map_iff.1 h1
  rw [Subtype.val_injective.preimage_image] at h2
  exact h2

/-- Weighted integrals of forms supported in `U` agree upstairs and on `U`. -/
theorem weightedTopIntegral_pullback_subtypeVal [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [SecondCountableTopology M] {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E M N) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) (hτ : VanishesOff τ K) :
    weightedTopIntegral (M := U) b (fun x : U => φ x)
        (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val τ) =
      weightedTopIntegral b φ τ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  -- (P029) state the embedding on `↥U`, so its σ-algebra is this file's `borel U` instance
  -- (on `{x // x ∈ ↑U}` instance search finds Mathlib's comap `Subtype.instMeasurableSpace`)
  have hme : MeasurableEmbedding (Subtype.val : U → M) :=
    Topology.IsOpenEmbedding.measurableEmbedding (show Topology.IsOpenEmbedding
      (Subtype.val : U → M) from U.isOpen.isOpenEmbedding_subtypeVal)
  have hmap : Measure.map (Subtype.val : U → M) (μ (M := U) (g.restrictOpen U)) =
      (μ g).restrict U :=
    DifferentialGeometry.Integral.Measure.map_riemannianVolumeMeasure_restrictOpen
      (I := 𝓘(ℝ, E)) g U
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)).2 hK
  have hτU := vanishesOff_pullback_subtypeVal U hτ
  have hK0 : ∫ x in (U : Set M), φ x * formDensity g b τ x ∂(μ g) =
      ∫ x, φ x * formDensity g b τ x ∂(μ g) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [formDensity_eq_zero_of_vanish g b (hτ x fun hxK => hx (hKU hxK)), mul_zero]
  rw [weightedTopIntegral_eq_integral (M := U) (g.restrictOpen U)
      (isPhysicalL1Loc_restrictOpen g U hφ) b _ ⟨_, hK', hτU⟩,
    weightedTopIntegral_eq_integral g hφ b τ ⟨K, hK, hτ⟩]
  calc ∫ y, φ y * formDensity (M := U) (g.restrictOpen U) b
          (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val τ) y
          ∂(μ (M := U) (g.restrictOpen U))
      = ∫ y : U, (fun x => φ x * formDensity g b τ x) (y : M)
          ∂(μ (M := U) (g.restrictOpen U)) :=
        integral_congr_ae (Eventually.of_forall fun y =>
          congrArg (fun t => φ y * t) (formDensity_pullback_subtypeVal g U b τ y))
    _ = ∫ x, φ x * formDensity g b τ x
          ∂(Measure.map Subtype.val (μ (M := U) (g.restrictOpen U))) :=
        (hme.integral_map (fun x => φ x * formDensity g b τ x)).symm
    _ = ∫ x in (U : Set M), φ x * formDensity g b τ x ∂(μ g) := by rw [hmap]
    _ = ∫ x, φ x * formDensity g b τ x ∂(μ g) := hK0

include g in
/-- Top integrals of forms supported in `U` agree upstairs and on `U`. -/
theorem topIntegral_pullback_subtypeVal [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [SecondCountableTopology M] {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (σ : Form E M N)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hσ : VanishesOff σ K) :
    ComplexManifold.topIntegral (M := U) b
        (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val σ) =
      ComplexManifold.topIntegral b σ := by
  rw [← weightedTopIntegral_one (M := U) b, ← weightedTopIntegral_one b]
  exact weightedTopIntegral_pullback_subtypeVal g U
    (isPhysicalL1Loc_of_continuous g continuous_const) b σ hK hKU hσ

/-- OUTPUT 5(b) on one open set, for any `J`-pullback witness on `U`. -/
theorem currentValue_restrictOpen [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [T2Space M] [SecondCountableTopology M] (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) (θ : Form E M 2)
    {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) (hJU : JPullbackSmoothStatement (E := E) (M := U))
    (η : Form E M m) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hη : VanishesOff η K) :
    currentValue hJ b hm θ φ η =
      currentValue (M := U) hJU b hm
        (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val θ)
        (fun x : U => φ x)
        (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val η) := by
  have hσ : VanishesOff (castForm (show 2 + m = n * 2 by omega) (wedge θ η)) K :=
    vanishesOff_castForm _ (vanishesOff_wedge_right θ hη)
  have hτ : VanishesOff (castForm hm (formDdc hJ η)) K := vanishesOff_castForm_formDdc hJ hm hK hη
  unfold currentValue
  rw [← DifferentialGeometry.DifferentialForm.pullback_wedge (Subtype.val : U → M)
      contMDiff_subtype_val θ η,
    castForm_pullback_subtypeVal U, formDdc_pullback_subtypeVal hJ U hJU η,
    castForm_pullback_subtypeVal U,
    topIntegral_pullback_subtypeVal g U b _ hK hKU hσ,
    weightedTopIntegral_pullback_subtypeVal g U hφ b _ hK hKU hτ]

/-- Transfer of an a.e. statement on `U` (restricted metric) to the ambient measure. -/
theorem ae_restrictOpen_transfer [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {φ : M → ℝ} {ψ : U → ℝ}
    (h : ∀ᵐ (y : U) ∂(μ (M := U) (g.restrictOpen U)), φ y = ψ y) :
    ∀ᵐ x ∂(μ g), ∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  -- (P029) state the embedding on `↥U`, so its σ-algebra is this file's `borel U` instance
  -- (on `{x // x ∈ ↑U}` instance search finds Mathlib's comap `Subtype.instMeasurableSpace`)
  have hme : MeasurableEmbedding (Subtype.val : U → M) :=
    Topology.IsOpenEmbedding.measurableEmbedding (show Topology.IsOpenEmbedding
      (Subtype.val : U → M) from U.isOpen.isOpenEmbedding_subtypeVal)
  have hmap : Measure.map (Subtype.val : U → M) (μ (M := U) (g.restrictOpen U)) =
      (μ g).restrict U :=
    DifferentialGeometry.Integral.Measure.map_riemannianVolumeMeasure_restrictOpen
      (I := 𝓘(ℝ, E)) g U
  rw [ae_iff] at h ⊢
  have hsub : {x : M | ¬∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩} ⊆ (U : Set M) := fun x hx => by
    by_contra hxU
    exact hx fun h' => absurd h' hxU
  have hpre : Subtype.val ⁻¹' {x : M | ¬∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩} =
      {y : U | ¬φ y = ψ y} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h1 h2 => h1 fun _ => h2, fun h1 h2 => h1 (h2 y.2)⟩
  calc μ g {x | ¬∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩}
      = (μ g).restrict U {x | ¬∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩} :=
        (Measure.restrict_eq_self (μ := μ g) hsub).symm
    _ = Measure.map (Subtype.val : U → M) (μ (M := U) (g.restrictOpen U))
          {x | ¬∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩} := by rw [hmap]
    _ = μ (M := U) (g.restrictOpen U)
          (Subtype.val ⁻¹' {x | ¬∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩}) := hme.map_apply _ _
    _ = 0 := by
        rw [hpre]
        exact h

/-- Identification `φ = ψ` a.e. on `U`, from L¹_loc convergence to `φ` and the convergence of the
restricted potentials to `ψ` assumed by the contract (a `Tendsto` at the subtype
`{f // ContMDiff …}` of `U → ℝ`, hence pointwise on `U`), via Fatou's lemma. -/
theorem ae_eq_restrictOpen_of_smoothlyTendsto [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {θ : Form E M 2} {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) (S : SmoothApproximation g θ φ) (ψ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯)
    (hψ : Tendsto (fun j => (⟨fun x : U => S.φs j x,
        (S.smooth j).comp contMDiff_subtype_val⟩ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯)) atTop (𝓝 ψ)) :
    ∀ᵐ (y : U) ∂(μ (M := U) (g.restrictOpen U)), φ y = ψ y := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  -- (P029) state the embedding on `↥U`, so its σ-algebra is this file's `borel U` instance
  -- (on `{x // x ∈ ↑U}` instance search finds Mathlib's comap `Subtype.instMeasurableSpace`)
  have hme : MeasurableEmbedding (Subtype.val : U → M) :=
    Topology.IsOpenEmbedding.measurableEmbedding (show Topology.IsOpenEmbedding
      (Subtype.val : U → M) from U.isOpen.isOpenEmbedding_subtypeVal)
  have hmap : Measure.map (Subtype.val : U → M) (μ (M := U) (g.restrictOpen U)) =
      (μ g).restrict U :=
    DifferentialGeometry.Integral.Measure.map_riemannianVolumeMeasure_restrictOpen
      (I := 𝓘(ℝ, E)) g U
  have hφU := isPhysicalL1Loc_restrictOpen g U hφ
  have hjU : ∀ j, IsPhysicalL1Loc (M := U) (g.restrictOpen U) (fun y : U => S.φs j y) :=
    fun j => isPhysicalL1Loc_of_continuous (M := U) _
      ((S.smooth j).continuous.comp continuous_subtype_val)
  -- The topology of `hψ` is the subspace topology of `U → ℝ`: convergence is pointwise on `U`.
  have hpt : ∀ y : U, Tendsto (fun j => S.φs j y) atTop (𝓝 (ψ y)) := fun y =>
    tendsto_pi_nhds.1 ((continuous_subtype_val.tendsto ψ).comp hψ) y
  have htrans : ∀ C : Set U, IsCompact C → ∀ F : M → ℝ,
      ∫ y in C, F y ∂(μ (M := U) (g.restrictOpen U)) = ∫ x in Subtype.val '' C, F x ∂(μ g) := by
    intro C hC F
    have hsub : Subtype.val '' C ⊆ (U : Set M) := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have h1 := hme.setIntegral_map (μ := μ (M := U) (g.restrictOpen U)) F (Subtype.val '' C)
    rw [Subtype.val_injective.preimage_image, hmap,
      Measure.restrict_restrict (hC.image continuous_subtype_val).measurableSet,
      inter_eq_left.2 hsub] at h1
    exact h1.symm
  have haeC : ∀ C : Set U, IsCompact C →
      ∀ᵐ (y : U) ∂(μ (M := U) (g.restrictOpen U)), y ∈ C → φ y = ψ y := by
    intro C hC
    have hφC := LocallyIntegrable.integrableOn_isCompact hφU hC
    have hint : ∀ j, Integrable (fun y : U => |S.φs j y - φ y|)
        ((μ (M := U) (g.restrictOpen U)).restrict C) := fun j =>
      (Integrable.sub (LocallyIntegrable.integrableOn_isCompact (hjU j) hC) hφC).abs
    have hL1 : Tendsto (fun j => ∫ y in C, |S.φs j y - φ y| ∂(μ (M := U) (g.restrictOpen U)))
        atTop (𝓝 0) :=
      (S.φ_tendsto _ (hC.image continuous_subtype_val)).congr fun j =>
        (htrans C hC fun x => |S.φs j x - φ x|).symm
    have hmeas : AEMeasurable (fun y : U => ψ y - φ y)
        ((μ (M := U) (g.restrictOpen U)).restrict C) :=
      ψ.contMDiff.continuous.aemeasurable.sub (Integrable.aemeasurable hφC)
    rw [← ae_restrict_iff' hC.measurableSet]
    exact ae_eq_of_tendsto_integral_abs_sub (fs := fun j (y : U) => S.φs j y)
      (f := fun y : U => φ y) (f₀ := ⇑ψ) hint hL1 hpt hmeas
  have hall : ∀ᵐ (y : U) ∂(μ (M := U) (g.restrictOpen U)),
      ∀ k : ℕ, y ∈ compactCovering U k → φ y = ψ y :=
    ae_all_iff.2 fun k => haeC _ (isCompact_compactCovering U k)
  filter_upwards [hall] with y hy
  obtain ⟨k, hk⟩ := mem_iUnion.1
    (show y ∈ ⋃ k, compactCovering U k by rw [iUnion_compactCovering]; exact mem_univ y)
  exact hy k hk

/-- OUTPUT 5(c), second part, on one open set. -/
theorem currentValue_eq_smooth_restrictOpen [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [SecondCountableTopology M]
    (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) (θ : Form E M 2)
    {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) (ψ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯)
    (hae : ∀ᵐ (y : U) ∂(μ (M := U) (g.restrictOpen U)), φ y = ψ y) (η : Form E M m)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hη : VanishesOff η K) :
    currentValue hJ b hm θ φ η =
      ComplexManifold.topIntegral (M := U) b
        (castForm (by omega)
          (wedge (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val θ +
              manifoldDdc (J (E := E) (M := U)) ψ ψ.contMDiff)
            (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val η))) := by
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)).2 hK
  have hη' := vanishesOff_pullback_subtypeVal U hη
  rw [currentValue_restrictOpen g U hJ b hm θ hφ (jPullbackSmooth (E := E) (M := U)) η hK hKU hη,
    ← currentValue_congr (M := U) (jPullbackSmooth (E := E) (M := U)) b hm (g.restrictOpen U)
      (θ := DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val θ)
      (θ' := DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val θ)
      (φ := fun x : U => φ x) (φ' := ψ)
      (isPhysicalL1Loc_restrictOpen g U hφ)
      (isPhysicalL1Loc_of_continuous (M := U) _ ψ.contMDiff.continuous)
      hK' hη' (fun _ _ => rfl) (by filter_upwards [hae] with y hy _ using hy.symm)]
  exact output2c_clause (M := U) (jPullbackSmooth (E := E) (M := U)) b hm
    (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val θ) ψ ψ.contMDiff
    (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val η) ⟨_, hK', hη'⟩

end Restriction

/-! ## Output 5 -/

/-- OUTPUT 5. -/
theorem output5 [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
    [SecondCountableTopology M] (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) : Output5 hJ b hm := by
  intro g θ φ _ hφ _
  refine ⟨output5a_clause hJ b hm g θ hφ,
    fun U => ⟨jPullbackSmooth, fun η K hK hKU hη =>
      currentValue_restrictOpen g U hJ b hm θ hφ _ η hK hKU hη⟩, ?_⟩
  intro U S ψ hψ
  have hae := ae_eq_restrictOpen_of_smoothlyTendsto g U hφ S ψ hψ
  exact ⟨ae_restrictOpen_transfer g U hae, fun η K hK hKU hη =>
    currentValue_eq_smooth_restrictOpen g U hJ b hm θ hφ ψ hae η hK hKU hη⟩

end ComplexManifold.PotentialCurrent
