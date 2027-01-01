/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper1, Claude-assisted)
-/
/-
UNIT L3r — repair of unit L3 (frozen sha 24d24a95…) from the P008 compiler diagnostics
(`attempts/P008/06-WeightedIntegral.DIAGNOSTICS.txt`). Every declaration name is preserved;
only `det_symmL_chartAt_pos` has its statement re-typed (`ContinuousLinearMap.det`, which unfolds
to the original `LinearMap.det ↑·`), because the original was ill-typed. Section variables are
minimal (only the binders each lemma uses); extra instances are section variables of the
sections whose lemmas all use them, or explicit theorem binders.

STATUS: elaborated in the final whole-chain run (the project notes). It contains no `sorry`,
`admit`, `axiom`, `native_decide` or placeholder proof, and no hypothesis containing its
conclusion.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TestForms
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-!
# The physical L¹ pairing with top forms (FC6, FC7)

Helper1 unit L3 (repaired as L3r). The density of a top form and its chart formula, the
weighted change of variables between holomorphic charts, the physical representation (★★)
`weightedTopIntegral b φ τ = ∫ φ · formDensity g b τ dμ_g` for every smooth metric `g`,
partition and metric independence, the Output 2(d) clause, linearity and locality of the
weighted integral, chart estimates, and the LF-continuity criterion feeding Output 2(a).
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

-- (P016 repair) short names, to respect the 100-character limit
open DifferentialGeometry.Integral.Measure
  (riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict
    integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset)

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)

universe uE uM

/-! ## §0 (contract binders, minimal form) -/

-- (L3r) Only the binders every lemma uses (`unusedSectionVars`); the remaining §0 instances are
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

/-! ## Charts of the model: identifications used below -/

section ChartIdentifications

/-- The DG model basis of `E`, reindexed by `Fin N` along `finrank ℝ E = N`. -/
abbrev modelBasisFin [FiniteDimensional ℂ E] {N : ℕ} (b : Module.Basis (Fin N) ℝ E) :
    Module.Basis (Fin N) ℝ E :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).reindex
    (finCongr ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin N)))

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The extended chart of the self model has the target of the chart. -/
theorem extChartAt_target_self (α : M) :
    (extChartAt 𝓘(ℝ, E) α).target = (chartAt E α).target := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id,
    modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The inverse of the extended chart of the self model is the inverse of the chart. -/
theorem extChartAt_symm_self (α : M) :
    ⇑(extChartAt 𝓘(ℝ, E) α).symm = ⇑(chartAt E α).symm := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]

/-- The chart frame of the tangent trivialization at `α`, read at `x`, is the derivative of the
inverse chart. -/
theorem symmL_chartAt_eq_mfderiv (α : M) {x : M} (hx : x ∈ (chartAt E α).source) (v : E) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).symmL ℝ x v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E α).symm (chartAt E α x) v := by
  rw [TangentBundle.symmL_trivializationAt hx]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Set.range_id, mfderivWithin_univ, Function.id_comp,
    Function.comp_id]
  rfl

/-- The same frame has positive determinant: it is a holomorphic transition derivative.
(L3r: stated with `ContinuousLinearMap.det`, which unfolds to `LinearMap.det ↑·`.) -/
theorem det_symmL_chartAt_pos (α : M) {x : M} (hx : x ∈ (chartAt E α).source) :
    0 < ContinuousLinearMap.det (R := ℝ) (M := E)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).symmL ℝ x) := by
  have h1 : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).symmL ℝ x : E →L[ℝ] E) =
      fderiv ℝ ((chartAt E x) ∘ (chartAt E α).symm) (chartAt E α x) := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange_achart]
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id, fderivWithin_univ, Function.id_comp,
      Function.comp_id]
    rfl
  rw [h1]
  exact ComplexManifold.fderiv_coordChange_det_pos
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) α)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x) ⟨hx, mem_chart_source E x⟩

end ChartIdentifications

/-! ## FC7: the density of a top form -/

section FC7Lemmas

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {N : ℕ} (b : Module.Basis (Fin N) ℝ E)

/-- The density vanishes where the form vanishes. -/
theorem formDensity_eq_zero_of_vanish {τ : Form E M N} {x : M} (h : τ x = 0) :
    formDensity g b τ x = 0 := by
  unfold formDensity
  rw [h]
  exact zero_div _

/-- The density is additive in the form. -/
theorem formDensity_add (τ τ' : Form E M N) (x : M) :
    formDensity g b (τ + τ') x = formDensity g b τ x + formDensity g b τ' x := by
  unfold formDensity
  exact add_div (τ x fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
    (τ' x fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) _

/-- The density is homogeneous in the form. -/
theorem formDensity_smul (c : ℝ) (τ : Form E M N) (x : M) :
    formDensity g b (c • τ) x = c * formDensity g b τ x := by
  unfold formDensity
  exact mul_div_assoc c (τ x fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) _

/-- The density of `u • τ` is `u` times the density of `τ`. -/
theorem formDensity_fun_smul (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (τ : Form E M N) (x : M) :
    formDensity g b (u • τ) x = u x * formDensity g b τ x := by
  unfold formDensity
  exact mul_div_assoc (u x) (τ x fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) _

/-- FC7 CHART FORMULA. In the chart at `α`, the density times the DG chart density (and the
constant change of basis to the DG model basis) is the chart coefficient. No orientation
hypothesis on `b` is needed. -/
theorem formDensity_mul_chart [FiniteDimensional ℂ E] (τ : Form E M N) (α : M) {x : M}
    (hx : x ∈ (chartAt E α).source) :
    formDensity g b τ x *
        (|(modelBasisFin b).det b| * DifferentialGeometry.Integral.Measure.chartDensity g α x) =
      chartTopCoefficient (chartAt E α) b τ (chartAt E α x) := by
  classical
  let F : E →L[ℝ] E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).symmL ℝ x
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    ContinuousLinearMap.toLinearMap₁₂ (g.inner x : E →L[ℝ] E →L[ℝ] ℝ)
  let BF : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B.compl₁₂ (F : E →ₗ[ℝ] E) (F : E →ₗ[ℝ] E)
  have hdF : 0 < LinearMap.det (F : E →ₗ[ℝ] E) := det_symmL_chartAt_pos α hx
  have hd : (modelBasisFin b).det b ≠ 0 := ((modelBasisFin b).isUnit_det b).ne_zero
  -- the Gram matrix of `b`
  have hGb : Matrix.det (Matrix.of fun i j => g.inner x (b i) (b j)) =
      Matrix.det (LinearMap.toMatrix₂ b b B) := by
    congr 1
    ext i j
    rw [Matrix.of_apply, LinearMap.toMatrix₂_apply]
    rfl
  -- the DG chart Gram matrix, reindexed
  have hGe : Matrix.det (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x) =
      Matrix.det (LinearMap.toMatrix₂ (modelBasisFin b) (modelBasisFin b) BF) := by
    have hre : LinearMap.toMatrix₂ (modelBasisFin b) (modelBasisFin b) BF =
        Matrix.reindex (finCongr ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin N)))
          (finCongr ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin N)))
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x) := by
      ext i j
      rw [LinearMap.toMatrix₂_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
        Module.Basis.reindex_apply, Module.Basis.reindex_apply]
      rfl
    rw [hre, Matrix.det_reindex_self]
  -- change of basis `e' ↦ b` for the pulled-back form
  have hchange : Matrix.det (LinearMap.toMatrix₂ b b BF) =
      (modelBasisFin b).det b *
        Matrix.det (LinearMap.toMatrix₂ (modelBasisFin b) (modelBasisFin b) BF) *
        (modelBasisFin b).det b := by
    rw [← LinearMap.toMatrix₂_mul_basis_toMatrix (b₁ := modelBasisFin b) (b₂ := modelBasisFin b)
      b b BF, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Module.Basis.det_apply]
  -- change of frame `F`
  have hframe : Matrix.det (LinearMap.toMatrix₂ b b BF) =
      LinearMap.det (F : E →ₗ[ℝ] E) * Matrix.det (LinearMap.toMatrix₂ b b B) *
        LinearMap.det (F : E →ₗ[ℝ] E) := by
    rw [LinearMap.toMatrix₂_compl₁₂ (b₁ := b) (b₂ := b) (b₁' := b) (b₂' := b) B
      (F : E →ₗ[ℝ] E) (F : E →ₗ[ℝ] E), Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      LinearMap.det_toMatrix]
  have hGEpos : 0 < Matrix.det (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x) :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos g α hx
  have hGBpos : 0 < Matrix.det (LinearMap.toMatrix₂ b b B) := by
    have h1 : 0 < LinearMap.det (F : E →ₗ[ℝ] E) * Matrix.det (LinearMap.toMatrix₂ b b B) *
        LinearMap.det (F : E →ₗ[ℝ] E) := by
      rw [← hframe, hchange, ← hGe]
      have h2 : (modelBasisFin b).det b *
          Matrix.det (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x) *
          (modelBasisFin b).det b =
          ((modelBasisFin b).det b * (modelBasisFin b).det b) *
            Matrix.det (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x) := by ring
      rw [h2]
      exact mul_pos (mul_self_pos.mpr hd) hGEpos
    exact (mul_pos_iff_of_pos_left hdF).mp ((mul_pos_iff_of_pos_right hdF).mp h1)
  have hsq : |(modelBasisFin b).det b| *
        Real.sqrt (Matrix.det (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x)) =
      LinearMap.det (F : E →ₗ[ℝ] E) * Real.sqrt (Matrix.det (LinearMap.toMatrix₂ b b B)) := by
    have h1 : ((modelBasisFin b).det b) ^ 2 *
          Matrix.det (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x) =
        (LinearMap.det (F : E →ₗ[ℝ] E)) ^ 2 * Matrix.det (LinearMap.toMatrix₂ b b B) := by
      have h2 := hchange.symm.trans hframe
      rw [← hGe] at h2
      linear_combination h2
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), h1, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hdF.le]
  -- the numerator
  have hnum : chartTopCoefficient (chartAt E α) b τ (chartAt E α x) =
      LinearMap.det (F : E →ₗ[ℝ] E) * τ x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
    let G : M → (E [⋀^Fin N]→L[ℝ] ℝ) := fun y => τ y
    have hG : G ((chartAt E α).symm (chartAt E α x)) = G x :=
      congrArg G ((chartAt E α).left_inv hx)
    have hv : (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E α).symm (chartAt E α x) (b i)) =
        fun i => F (b i) :=
      funext fun i => (symmL_chartAt_eq_mfderiv α hx (b i)).symm
    have h1 : chartTopCoefficient (chartAt E α) b τ (chartAt E α x) = G x (fun i => F (b i)) := by
      change G ((chartAt E α).symm (chartAt E α x))
        (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E α).symm (chartAt E α x) (b i)) = _
      rw [hG, hv]
    rw [h1]
    exact AlternatingMap.map_linearMap_eq_det_mul b (G x).toAlternatingMap
      (F : E →ₗ[ℝ] E) (fun i => b i)
  have hcd : DifferentialGeometry.Integral.Measure.chartDensity g α x =
      Real.sqrt (Matrix.det (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α x)) := rfl
  have hs : Real.sqrt (Matrix.det (LinearMap.toMatrix₂ b b B)) ≠ 0 :=
    (Real.sqrt_pos.mpr hGBpos).ne'
  unfold formDensity
  rw [hGb, hcd, hsq, hnum, div_mul_eq_mul_div, div_eq_iff hs]
  ring

/-- The density is continuous on each chart source. -/
theorem continuousOn_formDensity_chartAt [FiniteDimensional ℂ E] (τ : Form E M N) (α : M) :
    ContinuousOn (formDensity g b τ) (chartAt E α).source := by
  have hd : |(modelBasisFin b).det b| ≠ 0 :=
    abs_ne_zero.mpr ((modelBasisFin b).isUnit_det b).ne_zero
  have hpos : ∀ x ∈ (chartAt E α).source,
      |(modelBasisFin b).det b| * DifferentialGeometry.Integral.Measure.chartDensity g α x ≠ 0 :=
    fun x hx => mul_ne_zero hd (DifferentialGeometry.Integral.Measure.chartDensity_pos g α hx).ne'
  have heq : EqOn (formDensity g b τ)
      (fun x => chartTopCoefficient (chartAt E α) b τ (chartAt E α x) /
        (|(modelBasisFin b).det b| * DifferentialGeometry.Integral.Measure.chartDensity g α x))
      (chartAt E α).source := fun x hx => by
    rw [eq_div_iff (hpos x hx)]
    exact formDensity_mul_chart g b τ α hx
  have hcoef : ContinuousOn (fun x => chartTopCoefficient (chartAt E α) b τ (chartAt E α x))
      (chartAt E α).source :=
    (DifferentialGeometry.DifferentialForm.contDiffOn_chartTopCoefficient (chartAt E α)
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) α)) b τ).continuousOn.comp
      (chartAt E α).continuousOn fun x hx => (chartAt E α).map_source hx
  have hden : ContinuousOn
      (fun x => |(modelBasisFin b).det b| *
        DifferentialGeometry.Integral.Measure.chartDensity g α x)
      (chartAt E α).source :=
    continuousOn_const.mul (DifferentialGeometry.Integral.Measure.chartDensity_continuousOn g α)
  exact (hcoef.div hden hpos).congr heq

/-- The density of a smooth top form is continuous. -/
theorem continuous_formDensity [FiniteDimensional ℂ E] (τ : Form E M N) :
    Continuous (formDensity g b τ) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousOn_formDensity_chartAt g b τ x).continuousAt
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))

/-- Support of a function multiple. -/
theorem vanishesOff_fun_smul_inter (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {γ : Form E M N} {L : Set M}
    (hγ : VanishesOff γ L) : VanishesOff (u • γ) (L ∩ tsupport u) := by
  intro x hx
  change u x • γ x = 0
  by_cases hxL : x ∈ L
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ⟨hxL, h⟩), zero_smul]
  · rw [hγ x hxL, smul_zero]

/-- A physically locally integrable weight times the density of a compactly supported top form
is integrable. -/
theorem integrable_mul_formDensity [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) (γ : Form E M N)
    {L : Set M} (hL : IsCompact L) (hγ : VanishesOff γ L) :
    Integrable (fun x => φ x * formDensity g b γ x) (μ g) := by
  have h := LocallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ
    (continuous_formDensity g b γ)
    (HasCompactSupport.intro hL fun x hx => formDensity_eq_zero_of_vanish g b (hγ x hx))
  refine h.congr (Eventually.of_forall fun x => ?_)
  change formDensity g b γ x * φ x = φ x * formDensity g b γ x
  exact mul_comm _ _

end FC7Lemmas

/-! ## FC6: elementary lemmas -/

section FC6Lemmas

variable [MeasurableSpace E] [BorelSpace E] {N : ℕ} (b : Module.Basis (Fin N) ℝ E)

/-- With weight one, the weighted chart integral is the chart top integral. -/
theorem weightedChartIntegral_one (e : OpenPartialHomeomorph M E) (τ : Form E M N) :
    weightedChartIntegral e b (fun _ => 1) τ = chartTopIntegral e b τ := by
  unfold weightedChartIntegral chartTopIntegral
  simp only [one_mul]

/-- With weight one, the finite weighted chart integral is the finite chart integral. -/
theorem finiteChartWeightedIntegral_one {𝒜 : Set (OpenPartialHomeomorph M E)} {K : Set M}
    (P : FiniteChartPartition 𝒜 K) (τ : Form E M N) :
    finiteChartWeightedIntegral P b (fun _ => 1) τ = finiteChartIntegral P b τ := by
  unfold finiteChartWeightedIntegral finiteChartIntegral
  exact Finset.sum_congr rfl fun i _ => weightedChartIntegral_one b (P.chart i) (P.ρ i • τ)

/-- Output 2(d), second part: weight one gives the oriented top integral. No hypotheses. -/
theorem weightedTopIntegral_one (τ : Form E M N) :
    weightedTopIntegral b (fun _ => 1) τ = ComplexManifold.topIntegral b τ := by
  by_cases h : ∃ (K : Set M) (_ : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K),
      IsCompact K ∧ VanishesOff τ K
  · rw [ComplexManifold.topIntegral_eq_finiteChartIntegral h.choose_spec.choose b τ
      h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2]
    unfold weightedTopIntegral
    rw [dite_eq_left h]
    exact finiteChartWeightedIntegral_one b h.choose_spec.choose τ
  · unfold weightedTopIntegral
    rw [dite_eq_right h]
    exact (orientedTopIntegral_of_not_exists b τ h).symm

/-- The weighted integral of the zero form vanishes. No hypotheses. -/
theorem weightedTopIntegral_zero (φ : M → ℝ) :
    weightedTopIntegral b φ (0 : Form E M N) = 0 := by
  unfold weightedTopIntegral
  split_ifs with h
  · unfold finiteChartWeightedIntegral
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold weightedChartIntegral
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_fun_smul,
      DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero _ b (0 : Form E M N)
        (DifferentialGeometry.DifferentialForm.zero_apply _), mul_zero, mul_zero]
  · rfl

/-- Constant multiples of the weight factor out. No hypotheses. -/
theorem weightedTopIntegral_const_mul (φ : M → ℝ) (c : ℝ) (τ : Form E M N) :
    weightedTopIntegral b (fun x => c * φ x) τ = c * weightedTopIntegral b φ τ := by
  unfold weightedTopIntegral
  split_ifs with h
  · unfold finiteChartWeightedIntegral weightedChartIntegral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mul_assoc]
  · rw [mul_zero]

/-- The zero weight. No hypotheses. -/
theorem weightedTopIntegral_zero_weight (τ : Form E M N) :
    weightedTopIntegral b (fun _ => (0 : ℝ)) τ = 0 := by
  have h := weightedTopIntegral_const_mul b (fun _ => (1 : ℝ)) 0 τ
  simp only [zero_mul] at h
  exact h

end FC6Lemmas

/-! ## Weighted change of variables between holomorphic charts -/

section ChangeOfVariables

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem transition_hasFDerivWithinAt {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) :
    ∀ z ∈ (c.symm.trans c').source,
      HasFDerivWithinAt (c' ∘ c.symm) (fderiv ℝ (c' ∘ c.symm) z) (c.symm.trans c').source z := by
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)
  have he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c' c'.source :=
    contMDiffOn_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc')
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c' ∘ c.symm) z :=
    (he'.contMDiffAt (c'.open_source.mem_nhds hz.2)).comp z
      (he.contMDiffAt (c.open_target.mem_nhds hz.1))
  have h2 := ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)).hasFDerivAt
  exact h2.hasFDerivWithinAt

/-- The pointwise transition identity for weighted coefficients. -/
private theorem weighted_transition_eq {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (φ : M → ℝ) (γ : Form E M N) {L : Set M}
    (hL : L ⊆ c.source ∩ c'.source) (hγ : VanishesOff γ L) {z : E}
    (hz : z ∈ c.target ∩ c.symm ⁻¹' c'.source) :
    φ (c.symm z) * chartTopCoefficient c b γ z =
      |(fderiv ℝ (c' ∘ c.symm) z).det| *
        (φ (c'.symm ((c' ∘ c.symm) z)) * chartTopCoefficient c' b γ ((c' ∘ c.symm) z)) := by
  have hcR := ComplexManifold.maximalAtlas_real hc
  have hcR' := ComplexManifold.maximalAtlas_real hc'
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hcR
  have he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c' c'.source := contMDiffOn_of_mem_maximalAtlas hcR'
  have he's : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hcR'
  change φ (c.symm z) * chartTopCoefficient c b γ z =
    |(fderiv ℝ (c' ∘ c.symm) z).det| *
      (φ (c'.symm (c' (c.symm z))) * chartTopCoefficient c' b γ (c' (c.symm z)))
  rw [c'.left_inv hz.2]
  by_cases hzL : c.symm z ∈ L
  · have hdet := ComplexManifold.fderiv_coordChange_det_pos hc hc' (hL hzL)
    rw [c.right_inv hz.1] at hdet
    rw [abs_of_pos hdet, DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_det_mul
      c c' he he' he's b γ hz.1 hz.2]
    ring
  · have h0 : chartTopCoefficient c b γ z = 0 :=
      DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero c b γ (hγ _ hzL)
    have h0' : chartTopCoefficient c' b γ (c' (c.symm z)) = 0 :=
      DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero c' b γ
        (by rw [c'.left_inv hz.2]; exact hγ _ hzL)
    simp [h0, h0']

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- WEIGHTED CHANGE OF VARIABLES, for an ARBITRARY weight (no integrability): a form vanishing off
a subset of the overlap of two holomorphic charts has the same weighted chart integral in both. -/
theorem weightedChartIntegral_eq_of_holomorphic {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (φ : M → ℝ) (γ : Form E M N) {L : Set M}
    (hL : L ⊆ c.source ∩ c'.source) (hγ : VanishesOff γ L) :
    weightedChartIntegral c b φ γ = weightedChartIntegral c' b φ γ := by
  have hTs : (c.symm.trans c').source = c.target ∩ c.symm ⁻¹' c'.source :=
    OpenPartialHomeomorph.trans_source c.symm c'
  have hTt : (c.symm.trans c').target = c'.target ∩ c'.symm ⁻¹' c.source :=
    OpenPartialHomeomorph.trans_target c.symm c'
  have hmeas : MeasurableSet (c.target ∩ c.symm ⁻¹' c'.source) :=
    (c.continuousOn_symm.isOpen_inter_preimage c.open_target c'.open_source).measurableSet
  have h1 : weightedChartIntegral c b φ γ =
      ∫ z in c.target ∩ c.symm ⁻¹' c'.source,
        φ (c.symm z) * chartTopCoefficient c b γ z ∂b.addHaar := by
    unfold weightedChartIntegral
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.open_target.measurableSet
      inter_subset_left fun z hz => ?_
    have hz' : c.symm z ∉ L := fun hKz => hz.2 ⟨hz.1, (hL hKz).2⟩
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero c b γ (hγ _ hz'),
      mul_zero]
  have h3 : weightedChartIntegral c' b φ γ =
      ∫ w in (c.symm.trans c').target,
        φ (c'.symm w) * chartTopCoefficient c' b γ w ∂b.addHaar := by
    unfold weightedChartIntegral
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c'.open_target.measurableSet
      (by rw [hTt]; exact inter_subset_left) fun w hw => ?_
    have hw' : c'.symm w ∉ L := fun hKw => hw.2 (by rw [hTt]; exact ⟨hw.1, (hL hKw).1⟩)
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero c' b γ (hγ _ hw'),
      mul_zero]
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul b.addHaar
    (c.symm.trans c').open_source.measurableSet (transition_hasFDerivWithinAt hc hc')
    (c.symm.trans c').injOn (fun w => φ (c'.symm w) * chartTopCoefficient c' b γ w)
  have himg : (c' ∘ c.symm) '' (c.symm.trans c').source = (c.symm.trans c').target :=
    (c.symm.trans c').image_source_eq_target
  rw [himg, hTs] at hjac
  rw [h1, h3, hjac]
  refine setIntegral_congr_fun hmeas fun z hz => ?_
  exact (weighted_transition_eq hc hc' b φ γ hL hγ hz).trans (smul_eq_mul _ _).symm

/-- Integrability transfer for the same change of variables. -/
theorem integrableOn_weighted_iff_of_holomorphic {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (φ : M → ℝ) (γ : Form E M N) {L : Set M}
    (hL : L ⊆ c.source ∩ c'.source) (hγ : VanishesOff γ L) :
    IntegrableOn (fun z => φ (c.symm z) * chartTopCoefficient c b γ z) c.target b.addHaar ↔
      IntegrableOn (fun w => φ (c'.symm w) * chartTopCoefficient c' b γ w) c'.target
        b.addHaar := by
  have hTs : (c.symm.trans c').source = c.target ∩ c.symm ⁻¹' c'.source :=
    OpenPartialHomeomorph.trans_source c.symm c'
  have hTt : (c.symm.trans c').target = c'.target ∩ c'.symm ⁻¹' c.source :=
    OpenPartialHomeomorph.trans_target c.symm c'
  have hcs : IntegrableOn (fun z => φ (c.symm z) * chartTopCoefficient c b γ z) c.target
        b.addHaar ↔
      IntegrableOn (fun z => φ (c.symm z) * chartTopCoefficient c b γ z)
        (c.symm.trans c').source b.addHaar := by
    refine ⟨fun h => h.mono_set (by rw [hTs]; exact inter_subset_left),
      fun h => h.of_forall_sdiff_eq_zero c.open_target.measurableSet fun z hz => ?_⟩
    have hz' : c.symm z ∉ L := fun hKz => hz.2 (by rw [hTs]; exact ⟨hz.1, (hL hKz).2⟩)
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero c b γ (hγ _ hz'),
      mul_zero]
  have hc's : IntegrableOn (fun w => φ (c'.symm w) * chartTopCoefficient c' b γ w) c'.target
        b.addHaar ↔
      IntegrableOn (fun w => φ (c'.symm w) * chartTopCoefficient c' b γ w)
        (c.symm.trans c').target b.addHaar := by
    refine ⟨fun h => h.mono_set (by rw [hTt]; exact inter_subset_left),
      fun h => h.of_forall_sdiff_eq_zero c'.open_target.measurableSet fun w hw => ?_⟩
    have hw' : c'.symm w ∉ L := fun hKw => hw.2 (by rw [hTt]; exact ⟨hw.1, (hL hKw).1⟩)
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero c' b γ (hγ _ hw'),
      mul_zero]
  have hjac := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul b.addHaar
    (c.symm.trans c').open_source.measurableSet (transition_hasFDerivWithinAt hc hc')
    (c.symm.trans c').injOn (fun w => φ (c'.symm w) * chartTopCoefficient c' b γ w)
  have himg : (c' ∘ c.symm) '' (c.symm.trans c').source = (c.symm.trans c').target :=
    (c.symm.trans c').image_source_eq_target
  rw [himg] at hjac
  rw [hcs, hc's, hjac]
  refine integrableOn_congr_fun (fun z hz => ?_) (c.symm.trans c').open_source.measurableSet
  have hz' : z ∈ c.target ∩ c.symm ⁻¹' c'.source := by rw [← hTs]; exact hz
  exact (weighted_transition_eq hc hc' b φ γ hL hγ hz').trans (smul_eq_mul _ _).symm

end ChangeOfVariables

/-! ## The physical representation (★★) -/

section Physical

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- (★α) The `chartAt` case: the weighted chart integral is the physical integral of the weight
against the density, and the chart integrand is integrable. -/
theorem weightedChartIntegral_chartAt_eq_integral {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ)
    (α : M) {N : ℕ} (b : Module.Basis (Fin N) ℝ E) (γ : Form E M N) {L : Set M}
    (hL : IsCompact L) (hLs : L ⊆ (chartAt E α).source) (hγ : VanishesOff γ L) :
    weightedChartIntegral (chartAt E α) b φ γ = ∫ x, φ x * formDensity g b γ x ∂(μ g) ∧
      IntegrableOn (fun z => φ ((chartAt E α).symm z) * chartTopCoefficient (chartAt E α) b γ z)
        (chartAt E α).target b.addHaar := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain rfl : (‹MeasurableSpace E› = borel E) := BorelSpace.measurable_eq
  have hfK : ∀ x, x ∉ L → φ x * formDensity g b γ x = 0 := fun x hx => by
    rw [formDensity_eq_zero_of_vanish g b (hγ x hx), mul_zero]
  have hf_int : Integrable (fun x => φ x * formDensity g b γ x) (μ g) :=
    integrable_mul_formDensity g b hφ γ hL hγ
  have hcs : HasCompactSupport (fun x => φ x * formDensity g b γ x) :=
    HasCompactSupport.intro hL hfK
  have hsupp : Function.support (fun x => φ x * formDensity g b γ x) ⊆ L := fun x hx => by
    by_contra hxL
    exact (Function.mem_support.1 hx) (hfK x hxL)
  have hts : tsupport (fun x => φ x * formDensity g b γ x) ⊆ (chartAt E α).source :=
    (closure_minimal hsupp hL.isClosed).trans hLs
  have hrestr :=
    riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict
      (I := 𝓘(ℝ, E)) g α hL hLs
  have hfν : Integrable (fun x => φ x * formDensity g b γ x)
      (DifferentialGeometry.Integral.Measure.chartLocalMeasure g α) := by
    have h0 : IntegrableOn (fun x => φ x * formDensity g b γ x) L
        (DifferentialGeometry.Integral.Measure.chartLocalMeasure g α) := by
      unfold IntegrableOn
      rw [← hrestr]
      exact hf_int.integrableOn
    exact h0.integrable_of_forall_notMem_eq_zero hfK
  have hDG :=
    integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
      g α hcs hts hfν.aestronglyMeasurable
  have hd : |(modelBasisFin b).det b| ≠ 0 :=
    abs_ne_zero.mpr ((modelBasisFin b).isUnit_det b).ne_zero
  have key : ∀ y ∈ (chartAt E α).target,
      DifferentialGeometry.Integral.Measure.chartDensity g α ((chartAt E α).symm y) *
          (φ ((chartAt E α).symm y) * formDensity g b γ ((chartAt E α).symm y)) =
        |(modelBasisFin b).det b|⁻¹ *
          (φ ((chartAt E α).symm y) * chartTopCoefficient (chartAt E α) b γ y) := by
    intro y hy
    have hFD := formDensity_mul_chart g b γ α ((chartAt E α).map_target hy)
    rw [(chartAt E α).right_inv hy] at hFD
    rw [← hFD, inv_mul_eq_div, eq_div_iff hd]
    ring
  have hmodel : (DifferentialGeometry.Integral.Measure.modelHaar : Measure E) =
      ENNReal.ofReal |(modelBasisFin b).det b| • b.addHaar := by
    rw [DifferentialGeometry.DifferentialForm.ofReal_abs_det_smul_addHaar (modelBasisFin b) b,
      Module.Basis.addHaar_reindex]
    rfl
  have hb : b.addHaar = ENNReal.ofReal |b.det (modelBasisFin b)| •
      (DifferentialGeometry.Integral.Measure.modelHaar : Measure E) := by
    rw [← DifferentialGeometry.DifferentialForm.ofReal_abs_det_smul_addHaar b (modelBasisFin b),
      Module.Basis.addHaar_reindex]
    rfl
  have hT := extChartAt_target_self (E := E) α
  have hS := extChartAt_symm_self (E := E) α
  refine ⟨?_, ?_⟩
  · symm
    calc ∫ x, φ x * formDensity g b γ x ∂(μ g)
        = ∫ y in (extChartAt 𝓘(ℝ, E) α).target,
            DifferentialGeometry.Integral.Measure.chartDensity g α ((extChartAt 𝓘(ℝ, E) α).symm y) *
              (φ ((extChartAt 𝓘(ℝ, E) α).symm y) *
                formDensity g b γ ((extChartAt 𝓘(ℝ, E) α).symm y))
            ∂DifferentialGeometry.Integral.Measure.modelHaar := hDG
      _ = ∫ y in (chartAt E α).target,
            DifferentialGeometry.Integral.Measure.chartDensity g α ((chartAt E α).symm y) *
              (φ ((chartAt E α).symm y) * formDensity g b γ ((chartAt E α).symm y))
            ∂(ENNReal.ofReal |(modelBasisFin b).det b| • b.addHaar) := by
          rw [hT, hS, hmodel]
      _ = |(modelBasisFin b).det b| * ∫ y in (chartAt E α).target,
            DifferentialGeometry.Integral.Measure.chartDensity g α ((chartAt E α).symm y) *
              (φ ((chartAt E α).symm y) * formDensity g b γ ((chartAt E α).symm y))
            ∂b.addHaar := by
          rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
            smul_eq_mul]
      _ = |(modelBasisFin b).det b| * ∫ y in (chartAt E α).target,
            |(modelBasisFin b).det b|⁻¹ *
              (φ ((chartAt E α).symm y) * chartTopCoefficient (chartAt E α) b γ y) ∂b.addHaar := by
          rw [setIntegral_congr_fun (chartAt E α).open_target.measurableSet fun y hy => key y hy]
      _ = weightedChartIntegral (chartAt E α) b φ γ := by
          rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
          rfl
  · rw [DifferentialGeometry.Integral.Measure.chartLocalMeasure_def] at hfν
    have haem : AEMeasurable (extChartAt 𝓘(ℝ, E) α).symm
        (((DifferentialGeometry.Integral.Measure.modelHaar (E := E)).restrict
            (extChartAt 𝓘(ℝ, E) α).target).withDensity fun y =>
          ENNReal.ofReal (DifferentialGeometry.Integral.Measure.chartDensity g α
            ((extChartAt 𝓘(ℝ, E) α).symm y))) :=
      (DifferentialGeometry.Integral.Measure.aemeasurable_extChartAt_symm_restrict_target
        (I := 𝓘(ℝ, E)) (M := M) α).mono_ac (withDensity_absolutelyContinuous _ _)
    have h2 := (integrable_map_measure hfν.aestronglyMeasurable haem).1 hfν
    have h3 := (integrable_withDensity_iff_integrable_smul₀'
      (DifferentialGeometry.Integral.Measure.aemeasurable_chartDensity_symm_pullback
        (I := 𝓘(ℝ, E)) g α)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 h2
    have hcd : ∀ z : M, 0 ≤ DifferentialGeometry.Integral.Measure.chartDensity g α z :=
      fun _ => Real.sqrt_nonneg _
    have h4 : IntegrableOn (fun y => |(modelBasisFin b).det b|⁻¹ *
          (φ ((chartAt E α).symm y) * chartTopCoefficient (chartAt E α) b γ y))
        (chartAt E α).target DifferentialGeometry.Integral.Measure.modelHaar := by
      rw [← hT]
      refine (integrableOn_congr_fun (fun y hy => ?_)
        (DifferentialGeometry.Integral.Measure.measurableSet_extChartAt_target
          (I := 𝓘(ℝ, E)) α)).1 h3
      have hy' : y ∈ (chartAt E α).target := hT ▸ hy
      change (ENNReal.ofReal (DifferentialGeometry.Integral.Measure.chartDensity g α
          ((chartAt E α).symm y))).toReal *
          (φ ((chartAt E α).symm y) * formDensity g b γ ((chartAt E α).symm y)) = _
      rw [ENNReal.toReal_ofReal (hcd _)]
      exact key y hy'
    have h5 : IntegrableOn
        (fun y => φ ((chartAt E α).symm y) * chartTopCoefficient (chartAt E α) b γ y)
        (chartAt E α).target DifferentialGeometry.Integral.Measure.modelHaar :=
      (integrableOn_congr_fun (fun y _ => mul_inv_cancel_left₀ hd _)
        (chartAt E α).open_target.measurableSet).1
          (Integrable.const_mul h4 |(modelBasisFin b).det b|)
    rw [hb]
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact Integrable.smul_measure h5 ENNReal.ofReal_ne_top

/-- (★c) Any holomorphic chart. -/
theorem weightedChartIntegral_eq_integral {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (γ : Form E M N) {L : Set M} (hL : IsCompact L)
    (hLs : L ⊆ c.source) (hγ : VanishesOff γ L) :
    weightedChartIntegral c b φ γ = ∫ x, φ x * formDensity g b γ x ∂(μ g) ∧
      IntegrableOn (fun z => φ (c.symm z) * chartTopCoefficient c b γ z) c.target b.addHaar := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨Q⟩ := exists_finiteChartPartition (𝒜 := Set.range fun α : M => chartAt E α) hL
    fun x _ => ⟨chartAt E x, ⟨x, rfl⟩, mem_chart_source E x⟩
  have hcomp : ∀ l, IsCompact (L ∩ tsupport (Q.ρ l)) :=
    fun l => hL.inter_right (isClosed_tsupport _)
  have hvan : ∀ l, VanishesOff (Q.ρ l • γ) (L ∩ tsupport (Q.ρ l)) :=
    fun l => vanishesOff_fun_smul_inter (Q.ρ l) hγ
  have hpiece : ∀ l,
      weightedChartIntegral c b φ (Q.ρ l • γ) =
          ∫ x, φ x * formDensity g b (Q.ρ l • γ) x ∂(μ g) ∧
        IntegrableOn (fun z => φ (c.symm z) * chartTopCoefficient c b (Q.ρ l • γ) z) c.target
          b.addHaar := by
    intro l
    obtain ⟨α, hα⟩ := Q.chart_mem l
    have hsrc : tsupport (Q.ρ l) ⊆ (chartAt E α).source := by
      rw [show chartAt E α = Q.chart l from hα]
      exact Q.tsupport_subset l
    have hsub : L ∩ tsupport (Q.ρ l) ⊆ c.source ∩ (chartAt E α).source :=
      fun x hx => ⟨hLs hx.1, hsrc hx.2⟩
    have hcα : chartAt E α ∈ maximalAtlas 𝓘(ℂ, E) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) α
    obtain ⟨h1, h2⟩ := weightedChartIntegral_chartAt_eq_integral g hφ α b (Q.ρ l • γ) (hcomp l)
      (fun x hx => hsrc hx.2) (hvan l)
    exact ⟨(weightedChartIntegral_eq_of_holomorphic hc hcα b φ _ hsub (hvan l)).trans h1,
      (integrableOn_weighted_iff_of_holomorphic hc hcα b φ _ hsub (hvan l)).2 h2⟩
  have hpt : ∀ z, φ (c.symm z) * chartTopCoefficient c b γ z =
      ∑ l, φ (c.symm z) * chartTopCoefficient c b (Q.ρ l • γ) z := by
    intro z
    simp only [DifferentialGeometry.DifferentialForm.chartTopCoefficient_fun_smul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hz : c.symm z ∈ L
    · rw [← finsum_eq_sum_of_fintype, Q.ρ.sum_eq_one hz, one_mul]
    · simp only [DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero c b γ
        (hγ _ hz), mul_zero]
  have hptμ : ∀ x, φ x * formDensity g b γ x = ∑ l, φ x * formDensity g b (Q.ρ l • γ) x := by
    intro x
    simp only [formDensity_fun_smul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hx : x ∈ L
    · rw [← finsum_eq_sum_of_fintype, Q.ρ.sum_eq_one hx, one_mul]
    · simp only [formDensity_eq_zero_of_vanish g b (hγ x hx), mul_zero]
  have hsplit_c : weightedChartIntegral c b φ γ = ∑ l, weightedChartIntegral c b φ (Q.ρ l • γ) := by
    unfold weightedChartIntegral
    rw [← integral_finsetSum Finset.univ fun l _ => (hpiece l).2]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hsplit_μ : ∫ x, φ x * formDensity g b γ x ∂(μ g) =
      ∑ l, ∫ x, φ x * formDensity g b (Q.ρ l • γ) x ∂(μ g) := by
    rw [← integral_finsetSum Finset.univ fun l _ =>
      integrable_mul_formDensity g b hφ _ (hcomp l) (hvan l)]
    exact integral_congr_ae (Eventually.of_forall hptμ)
  refine ⟨?_, ?_⟩
  · rw [hsplit_c, hsplit_μ]
    exact Finset.sum_congr rfl fun l _ => (hpiece l).1
  · exact (integrable_finsetSum Finset.univ fun l _ => (hpiece l).2).congr
      (Eventually.of_forall fun z => (hpt z).symm)

/-- (★★) for one admissible partition. -/
theorem finiteChartWeightedIntegral_eq_integral {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ)
    {N : ℕ} {K : Set M} (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K)
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E M N) (hK : IsCompact K) (hτ : VanishesOff τ K) :
    finiteChartWeightedIntegral P b φ τ = ∫ x, φ x * formDensity g b τ x ∂(μ g) := by
  have hcomp : ∀ i, IsCompact (K ∩ tsupport (P.ρ i)) :=
    fun i => hK.inter_right (isClosed_tsupport _)
  have hvan : ∀ i, VanishesOff (P.ρ i • τ) (K ∩ tsupport (P.ρ i)) :=
    fun i => vanishesOff_fun_smul_inter (P.ρ i) hτ
  have hpt : ∀ x, ∑ i, φ x * formDensity g b (P.ρ i • τ) x = φ x * formDensity g b τ x := by
    intro x
    simp only [formDensity_fun_smul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hx : x ∈ K
    · rw [← finsum_eq_sum_of_fintype, P.ρ.sum_eq_one hx, one_mul]
    · simp only [formDensity_eq_zero_of_vanish g b (hτ x hx), mul_zero]
  unfold finiteChartWeightedIntegral
  rw [Finset.sum_congr rfl fun i _ => (weightedChartIntegral_eq_integral g hφ (P.chart_mem i) b
      (P.ρ i • τ) (hcomp i) (fun x hx => P.tsupport_subset i hx.2) (hvan i)).1,
    ← integral_finsetSum Finset.univ fun i _ =>
      integrable_mul_formDensity g b hφ _ (hcomp i) (hvan i)]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- (★★) THE PHYSICAL REPRESENTATION, for every smooth metric `g`. -/
theorem weightedTopIntegral_eq_integral {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E M N) (hτ : IsTestForm τ) :
    weightedTopIntegral b φ τ = ∫ x, φ x * formDensity g b τ x ∂(μ g) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨K, hK, hτK⟩ := hτ
  have hex : ∃ (K : Set M) (_ : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K),
      IsCompact K ∧ VanishesOff τ K :=
    ⟨K, (ComplexManifold.exists_finiteChartPartition_holomorphic hK).some, hK, hτK⟩
  unfold weightedTopIntegral
  rw [dite_eq_left hex]
  exact finiteChartWeightedIntegral_eq_integral g hφ hex.choose_spec.choose b τ
    hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2

/-- FC6 PARTITION INDEPENDENCE: every admissible partition computes the weighted integral. -/
theorem weightedTopIntegral_eq_finiteChartWeightedIntegral {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) {N : ℕ} {K : Set M}
    (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K) (b : Module.Basis (Fin N) ℝ E)
    (τ : Form E M N) (hK : IsCompact K) (hτ : VanishesOff τ K) :
    weightedTopIntegral b φ τ = finiteChartWeightedIntegral P b φ τ := by
  rw [weightedTopIntegral_eq_integral g hφ b τ ⟨K, hK, hτ⟩,
    finiteChartWeightedIntegral_eq_integral g hφ P b τ hK hτ]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Physical local integrability does not depend on the metric. -/
theorem isPhysicalL1Loc_of_metric (g' : SmoothRiemannianMetric 𝓘(ℝ, E) M) {φ : M → ℝ}
    (hφ : IsPhysicalL1Loc g φ) : IsPhysicalL1Loc g' φ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  unfold IsPhysicalL1Loc at hφ ⊢
  rw [locallyIntegrable_iff] at hφ ⊢
  intro K hK
  have hρ : Continuous (DifferentialGeometry.Integral.Measure.riemannianVolumeDensity g g') :=
    (DifferentialGeometry.Integral.Measure.riemannianVolumeDensity_contMDiff g g').continuous
  have h1 : IntegrableOn
      (fun x => DifferentialGeometry.Integral.Measure.riemannianVolumeDensity g g' x * φ x) K
      (μ g) :=
    IntegrableOn.continuousOn_mul hρ.continuousOn (hφ K hK) hK
  rw [← integrable_indicator_iff hK.measurableSet] at h1 ⊢
  refine (DifferentialGeometry.Integral.Measure.integrable_riemannianVolumeMeasure_iff g g'
    (K.indicator φ)).2 (h1.congr (Eventually.of_forall fun x => ?_))
  by_cases hx : x ∈ K
  · simp only [Set.indicator_of_mem hx, smul_eq_mul]
  · simp only [Set.indicator_of_notMem hx, smul_zero]

/-- OUTPUT 2(d), in the exact shape of the contract clause. -/
theorem output2d_clause {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) {n : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) :
    ∀ (τ : Form E M (n * 2)), IsTestForm τ →
      (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) M,
        weightedTopIntegral b φ τ = ∫ x, φ x * formDensity g' b τ x ∂(μ g')) ∧
      weightedTopIntegral b (fun _ => 1) τ = ComplexManifold.topIntegral b τ :=
  fun τ hτ =>
    ⟨fun g' => weightedTopIntegral_eq_integral g' (isPhysicalL1Loc_of_metric g g' hφ) b τ hτ,
      weightedTopIntegral_one b τ⟩

end Physical

/-! ## Linearity and locality of the weighted integral (via (★★)) -/

section Linear

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {N : ℕ}
  (b : Module.Basis (Fin N) ℝ E)

/-- The weighted top integral is additive on test forms. -/
theorem weightedTopIntegral_add {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) {τ τ' : Form E M N}
    (hτ : IsTestForm τ) (hτ' : IsTestForm τ') :
    weightedTopIntegral b φ (τ + τ') = weightedTopIntegral b φ τ + weightedTopIntegral b φ τ' := by
  obtain ⟨K, hK, hτK⟩ := hτ
  obtain ⟨K', hK', hτK'⟩ := hτ'
  rw [weightedTopIntegral_eq_integral g hφ b _
      ((IsTestForm.of_vanishesOff hK hτK).add (IsTestForm.of_vanishesOff hK' hτK')),
    weightedTopIntegral_eq_integral g hφ b τ ⟨K, hK, hτK⟩,
    weightedTopIntegral_eq_integral g hφ b τ' ⟨K', hK', hτK'⟩,
    ← integral_add (integrable_mul_formDensity g b hφ τ hK hτK)
      (integrable_mul_formDensity g b hφ τ' hK' hτK')]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [formDensity_add, mul_add]

/-- The weighted top integral is homogeneous on test forms. -/
theorem weightedTopIntegral_smul {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) (c : ℝ)
    {τ : Form E M N} (hτ : IsTestForm τ) :
    weightedTopIntegral b φ (c • τ) = c * weightedTopIntegral b φ τ := by
  rw [weightedTopIntegral_eq_integral g hφ b _ (hτ.smul c),
    weightedTopIntegral_eq_integral g hφ b τ hτ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [formDensity_smul]
  ring

/-- The weighted top integral is odd on test forms. -/
theorem weightedTopIntegral_neg {φ : M → ℝ} (hφ : IsPhysicalL1Loc g φ) {τ : Form E M N}
    (hτ : IsTestForm τ) :
    weightedTopIntegral b φ (-τ) = -weightedTopIntegral b φ τ := by
  rw [← neg_one_smul ℝ τ, weightedTopIntegral_smul g b hφ (-1) hτ, neg_one_mul]

/-- The weighted top integral is additive in the weight. -/
theorem weightedTopIntegral_add_weight {φ ψ : M → ℝ} (hφ : IsPhysicalL1Loc g φ)
    (hψ : IsPhysicalL1Loc g ψ) {τ : Form E M N} (hτ : IsTestForm τ) :
    weightedTopIntegral b (fun x => φ x + ψ x) τ =
      weightedTopIntegral b φ τ + weightedTopIntegral b ψ τ := by
  obtain ⟨K, hK, hτK⟩ := hτ
  have hφψ : IsPhysicalL1Loc g (fun x => φ x + ψ x) := LocallyIntegrable.add hφ hψ
  rw [weightedTopIntegral_eq_integral g hφψ b τ ⟨K, hK, hτK⟩,
    weightedTopIntegral_eq_integral g hφ b τ ⟨K, hK, hτK⟩,
    weightedTopIntegral_eq_integral g hψ b τ ⟨K, hK, hτK⟩,
    ← integral_add (integrable_mul_formDensity g b hφ τ hK hτK)
      (integrable_mul_formDensity g b hψ τ hK hτK)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [add_mul]

/-- Locality: on a form vanishing off `K`, the value depends only on the a.e.-class of the
weight on `K`. -/
theorem weightedTopIntegral_congr_ae {φ ψ : M → ℝ} (hφ : IsPhysicalL1Loc g φ)
    (hψ : IsPhysicalL1Loc g ψ) {τ : Form E M N} {K : Set M} (hK : IsCompact K)
    (hτ : VanishesOff τ K) (h : ∀ᵐ x ∂(μ g), x ∈ K → ψ x = φ x) :
    weightedTopIntegral b ψ τ = weightedTopIntegral b φ τ := by
  rw [weightedTopIntegral_eq_integral g hψ b τ ⟨K, hK, hτ⟩,
    weightedTopIntegral_eq_integral g hφ b τ ⟨K, hK, hτ⟩]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  by_cases hxK : x ∈ K
  · rw [hx hxK]
  · simp only [formDensity_eq_zero_of_vanish g b (hτ x hxK), mul_zero]

end Linear

/-! ## Chart estimates and the LF-continuity criterion (feeding Output 2(a)) -/

section EstimateMeasure

variable [MeasurableSpace E] [BorelSpace E]

/-- Single-chart estimate given chart integrability of the weight. -/
theorem abs_weightedChartIntegral_le (e : OpenPartialHomeomorph M E) {N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (φ : M → ℝ) (τ : Form E M N) {S : Set E}
    (hS : MeasurableSet S) (hSt : S ⊆ e.target)
    (hτS : ∀ z ∈ e.target, z ∉ S → chartTopCoefficient e b τ z = 0)
    (hφ : IntegrableOn (fun z => φ (e.symm z)) S b.addHaar) {A : ℝ}
    (hA : ∀ z ∈ S, |chartTopCoefficient e b τ z| ≤ A) :
    |weightedChartIntegral e b φ τ| ≤ A * ∫ z in S, |φ (e.symm z)| ∂b.addHaar := by
  have h1 : weightedChartIntegral e b φ τ =
      ∫ z in S, φ (e.symm z) * chartTopCoefficient e b τ z ∂b.addHaar := by
    unfold weightedChartIntegral
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hSt
      fun z hz => by rw [hτS z hz.1 hz.2, mul_zero]
  calc |weightedChartIntegral e b φ τ|
      = |∫ z in S, φ (e.symm z) * chartTopCoefficient e b τ z ∂b.addHaar| := by rw [h1]
    _ ≤ ∫ z in S, |φ (e.symm z) * chartTopCoefficient e b τ z| ∂b.addHaar :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z in S, A * |φ (e.symm z)| ∂b.addHaar := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
          (Integrable.const_mul (Integrable.abs hφ) A) ?_
        refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz => ?_)
        change |φ (e.symm z) * chartTopCoefficient e b τ z| ≤ A * |φ (e.symm z)|
        rw [abs_mul, mul_comm A]
        exact mul_le_mul_of_nonneg_left (hA z hz) (abs_nonneg _)
    _ = A * ∫ z in S, |φ (e.symm z)| ∂b.addHaar := integral_const_mul A _

/-- Partition estimate: the weighted partition sum is bounded chart by chart. -/
theorem abs_finiteChartWeightedIntegral_le {N : ℕ} {K : Set M}
    (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K) (b : Module.Basis (Fin N) ℝ E)
    (φ : M → ℝ) (hK : IsCompact K) (τ : Form E M N) (hτ : VanishesOff τ K)
    (hφc : ∀ i, IntegrableOn (fun z => φ ((P.chart i).symm z))
      ((P.chart i) '' (K ∩ tsupport (P.ρ i))) b.addHaar)
    (A : P.ι → ℝ)
    (hA : ∀ i, ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      |chartTopCoefficient (P.chart i) b (P.ρ i • τ) z| ≤ A i) :
    |finiteChartWeightedIntegral P b φ τ| ≤
      ∑ i, A i * ∫ z in (P.chart i) '' (K ∩ tsupport (P.ρ i)),
        |φ ((P.chart i).symm z)| ∂b.addHaar := by
  unfold finiteChartWeightedIntegral
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hcomp : IsCompact (K ∩ tsupport (P.ρ i)) := hK.inter_right (isClosed_tsupport _)
  have hLc : IsCompact ((P.chart i) '' (K ∩ tsupport (P.ρ i))) :=
    hcomp.image_of_continuousOn
      ((P.chart i).continuousOn.mono fun x hx => P.tsupport_subset i hx.2)
  refine abs_weightedChartIntegral_le (P.chart i) b φ (P.ρ i • τ) hLc.measurableSet ?_ ?_
    (hφc i) (hA i)
  · rintro _ ⟨x, hx, rfl⟩
    exact (P.chart i).map_source (P.tsupport_subset i hx.2)
  · intro z hz hzL
    exact DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_zero_of_notMem_image
      (P.chart i) b _ (vanishesOff_fun_smul_inter (P.ρ i) hτ) hz hzL

end EstimateMeasure

section Jets

/-- Chart pullbacks of `α + (-1) • β`. -/
theorem chartPullback_add_neg_smul (e : OpenPartialHomeomorph M E) {k : ℕ}
    (α β : Form E M k) :
    chartPullback e (α + (-1 : ℝ) • β) = chartPullback e α + (-1 : ℝ) • chartPullback e β := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Jets of chart pullbacks of `α + (-1) • β`, on the chart target. -/
theorem iteratedFDerivWithin_chartPullback_add_neg_smul {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) {k : ℕ} (α β : Form E M k) (j : ℕ) {z : E}
    (hz : z ∈ c.target) :
    iteratedFDerivWithin ℝ j (chartPullback c (α + (-1 : ℝ) • β)) c.target z =
      iteratedFDerivWithin ℝ j (chartPullback c α) c.target z +
        (-1 : ℝ) • iteratedFDerivWithin ℝ j (chartPullback c β) c.target z := by
  have hes : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hc
  have hα := ((DifferentialForm.contDiffOn_chartPullback c hes α).contDiffWithinAt
    hz).of_le (m := j) (by simp)
  have hβ := ((DifferentialForm.contDiffOn_chartPullback c hes β).contDiffWithinAt
    hz).of_le (m := j) (by simp)
  have hβ' : ContDiffWithinAt ℝ j ((-1 : ℝ) • chartPullback c β) c.target z :=
    hβ.const_smul (-1 : ℝ)
  rw [chartPullback_add_neg_smul,
    iteratedFDerivWithin_add_apply hα hβ' c.open_target.uniqueDiffOn hz,
    iteratedFDerivWithin_const_smul_apply hβ c.open_target.uniqueDiffOn hz]

/-- LF-CONTINUITY CRITERION. A linear functional on test forms that, on every Fréchet piece, is
bounded by a constant times the order-≤2 chart jets of some holomorphic partition is continuous
for the native LF topology. Uses the frozen L2 universal property. -/
theorem continuous_testLinear_of_jetBound {k : ℕ} (T : TestForm E M k →ₗ[ℝ] ℝ)
    (hT : ∀ (K : Set M) (hK : IsCompact K),
      ∃ (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K) (C : ℝ),
        ∀ (η : Form E M k) (hη : VanishesOff η K),
          |T ⟨η, ⟨K, hK, hη⟩⟩| ≤ C * ∑ i, ∑ j ∈ Finset.range 3,
            ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
              ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖) :
    @Continuous _ _ (testTopology E M k) _ T := by
  refine continuous_testLinear_of_pieces T fun K hK => ?_
  obtain ⟨P, C, hC⟩ := hT K hK
  let : TopologicalSpace (Form E M k) := formSmoothTopology E M k
  have hLt : ∀ i, (P.chart i) '' (K ∩ tsupport (P.ρ i)) ⊆ (P.chart i).target := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (P.chart i).map_source (P.tsupport_subset i hx.2)
  have hLc : ∀ i, IsCompact ((P.chart i) '' (K ∩ tsupport (P.ρ i))) := fun i =>
    (hK.inter_right (isClosed_tsupport _)).image_of_continuousOn
      ((P.chart i).continuousOn.mono fun x hx => P.tsupport_subset i hx.2)
  change Continuous
    (fun α : {β : Form E M k // VanishesOff β K} => T ⟨α.val, ⟨K, hK, α.property⟩⟩)
  rw [continuous_iff_continuousAt]
  intro η₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hclose := (tendsto_formSmooth_iff_dist (F := fun β : Form E M k => β)
    (l := 𝓝 η₀.val) (β := η₀.val)).1 tendsto_id
  set D : ℝ := ∑ _i : P.ι, ∑ _j ∈ Finset.range 3, (1 : ℝ) with hDdef
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  have hA : 0 < (|C| + 1) * (D + 1) := by positivity
  set δ : ℝ := ε / ((|C| + 1) * (D + 1)) with hδdef
  have hδ : 0 < δ := div_pos hε hA
  have hev : ∀ᶠ β in 𝓝 η₀.val, ∀ i, ∀ j ∈ Finset.range 3,
      ∀ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
        ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) β) (P.chart i).target z -
          iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η₀.val) (P.chart i).target
            z‖ < δ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all_finset]
    intro j _
    have hSc : IsCompact (Subtype.val ⁻¹' ((P.chart i) '' (K ∩ tsupport (P.ρ i))) :
        Set (P.chart i).target) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_preimage_iff
        (by rw [Subtype.range_coe]; exact hLt i)]
      exact hLc i
    filter_upwards [hclose ⟨P.chart i, ComplexManifold.maximalAtlas_real (P.chart_mem i)⟩ j _
      hSc δ hδ] with β hβ z hz
    have h1 := hβ ⟨z, hLt i hz⟩ hz
    rw [dist_eq_norm, norm_sub_rev] at h1
    exact h1
  filter_upwards [(continuous_subtype_val.tendsto η₀).eventually hev] with η hη
  have hvan : VanishesOff (η.val + (-1 : ℝ) • η₀.val) K := η.property.add (η₀.property.smul (-1))
  have hTdiff : T ⟨η.val + (-1 : ℝ) • η₀.val, ⟨K, hK, hvan⟩⟩ =
      T ⟨η.val, ⟨K, hK, η.property⟩⟩ - T ⟨η₀.val, ⟨K, hK, η₀.property⟩⟩ := by
    have hsplit : (⟨η.val + (-1 : ℝ) • η₀.val, ⟨K, hK, hvan⟩⟩ : TestForm E M k) =
        (⟨η.val, ⟨K, hK, η.property⟩⟩ : TestForm E M k) +
          (-1 : ℝ) • (⟨η₀.val, ⟨K, hK, η₀.property⟩⟩ : TestForm E M k) := rfl
    rw [hsplit, map_add, map_smul, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg]
  have hsup : ∀ i, ∀ j ∈ Finset.range 3,
      (⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
        ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) (η.val + (-1 : ℝ) • η₀.val))
          (P.chart i).target z‖) ≤ δ := by
    intro i j hj
    refine Real.iSup_le (fun z => Real.iSup_le (fun hz => ?_) hδ.le) hδ.le
    rw [iteratedFDerivWithin_chartPullback_add_neg_smul
      (ComplexManifold.maximalAtlas_real (P.chart_mem i)) _ _ j (hLt i hz), neg_one_smul,
      ← sub_eq_add_neg]
    exact (hη i j hj z hz).le
  have hS0 : 0 ≤ ∑ i, ∑ j ∈ Finset.range 3, ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) (η.val + (-1 : ℝ) • η₀.val))
        (P.chart i).target z‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.iSup_nonneg fun z => Real.iSup_nonneg fun _ => norm_nonneg _
  have hSle : ∑ i, ∑ j ∈ Finset.range 3, ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
      ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) (η.val + (-1 : ℝ) • η₀.val))
        (P.chart i).target z‖ ≤ D * δ := by
    rw [hDdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => by rw [one_mul]; exact hsup i j hj
  rw [Real.dist_eq]
  change |T ⟨η.val, ⟨K, hK, η.property⟩⟩ - T ⟨η₀.val, ⟨K, hK, η₀.property⟩⟩| < ε
  rw [← hTdiff]
  calc |T ⟨η.val + (-1 : ℝ) • η₀.val, ⟨K, hK, hvan⟩⟩|
      ≤ C * ∑ i, ∑ j ∈ Finset.range 3, ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
          ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) (η.val + (-1 : ℝ) • η₀.val))
            (P.chart i).target z‖ := hC _ hvan
    _ ≤ |C| * (D * δ) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) hS0).trans
          (mul_le_mul_of_nonneg_left hSle (abs_nonneg C))
    _ < ε := by
        have hkey : |C| * (D * δ) = (|C| * D) / ((|C| + 1) * (D + 1)) * ε := by
          rw [hδdef]; ring
        rw [hkey]
        refine (mul_lt_iff_lt_one_left hε).2 ((div_lt_one hA).2 ?_)
        nlinarith [abs_nonneg C, hD]

end Jets

end ComplexManifold.PotentialCurrent
