module

public import GenericTypeI.Statements.Section13
public import GenericTypeI.EarlySeed.Section13Close
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.BochnerIdentity
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Smoothness

/-!
# Regression tests for the Section 13 statement repair

These tests record that the removed free fields of the old statement cannot be reinstated:

* the old degenerate clock coefficient `e^s * Tfun` differs from the actual chart
  coefficient `A_s(K_h)` already on the zero tensor;
* the old degenerate shape coefficient `e^{λs} * Lfun` differs from the actual mode
  coefficient `L_i(v_s(K_h))` on the zero tensor;
* the old zero scalar measurement cannot satisfy the first expansion of
  `cor:initial-synchronous-observations` whenever `Tfun 0 ≠ 0`.

They also pin the model profiles `e_1`, `e_2`, `dx²` and the normalization of the mode
coefficient, showing that the definitions are not vacuous on the model cylinder.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators RealInnerProductSpace

open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace GenericTypeI.Sec13StmtRegressions

local instance : MeasurableSpace CylinderSphere := borel CylinderSphere
local instance : BorelSpace CylinderSphere := ⟨rfl⟩

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]

/-- The actual clock coefficient of the zero tensor is zero, for every chart metric and
cutoff.  Hence it is not the old free choice `e^s * c`. -/
lemma earlySeedACoeff_zero (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (χ : Sec10Cyl → ℝ) :
    earlySeedACoeff Q χ (fun _ => 0) = 0 := by
  simp [earlySeedACoeff, earlySeedL2Inner, Tensor0SBundle.inner0S,
    Tensor0SBundle.MetricFiberData.inner]

/-- The actual mode coefficient of the zero tensor is zero. -/
lemma earlySeedLCoeff_zero (q : Sec10CylinderQuotient) :
    earlySeedLCoeff q (fun _ => 0) = 0 := by
  simp [earlySeedLCoeff, earlySeedL2Inner, Tensor0SBundle.inner0S,
    Tensor0SBundle.MetricFiberData.inner]

/-- The projection of the zero tensor is zero. -/
lemma earlySeedV_zero (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (χ : Sec10Cyl → ℝ) :
    earlySeedV Q χ (fun _ => 0) = (fun _ => 0) := by
  funext y
  simp [earlySeedV, earlySeedACoeff, earlySeedL2Inner, Tensor0SBundle.inner0S,
    Tensor0SBundle.MetricFiberData.inner]

/-- The old degenerate clock coefficient `e^s * c` is not the actual coefficient `A_s(K_h)`
on the zero tensor, for every nonzero `c`. -/
theorem old_degenerate_timeCoeff_ne (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (χ : Sec10Cyl → ℝ) (c s : ℝ) (hc : c ≠ 0) :
    Real.exp s * c ≠ earlySeedACoeff Q χ (fun _ => 0) := by
  rw [earlySeedACoeff_zero]
  exact mul_ne_zero (Real.exp_ne_zero s) hc

/-- The old degenerate shape coefficient `e^{λs} * c` is not the actual mode coefficient
`L_i(v_s(K_h))` on the zero tensor, for every nonzero `c`. -/
theorem old_degenerate_shapeCoeff_ne (q : Sec10CylinderQuotient) (c s : ℝ) (hc : c ≠ 0) :
    Real.exp (earlyLambda q * s) * c ≠ earlySeedLCoeff q (fun _ => 0) := by
  rw [earlySeedLCoeff_zero]
  exact mul_ne_zero (Real.exp_ne_zero _) hc

/-- The old zero scalar measurement cannot satisfy the first expansion of
`cor:initial-synchronous-observations` when the clock functional does not vanish on the zero
tensor.  This is the algebraic reason why `scalarMeasure := 0` is no longer a bypass. -/
theorem old_zero_scalarMeasure_fails
    (sched : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) :
    ¬ ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      |Real.exp (-(sched γ)) * (0 : ℝ) + c| ≤ γ := by
  intro h
  have hsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ < |c| := by
    have hcont : ContinuousAt (fun γ : ℝ => γ) 0 := continuousAt_id
    have hmem : ∀ᶠ γ in 𝓝 (0 : ℝ), γ < |c| :=
      hcont.eventually (isOpen_Iio.mem_nhds (abs_pos.mpr hc))
    exact hmem.filter_mono nhdsWithin_le_nhds
  have hfalse : ∀ᶠ γ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [h, hsmall] with γ hγ hlt
    have hle : |c| ≤ γ := by simpa using hγ
    linarith
  obtain ⟨γ, hγ⟩ := hfalse.exists
  exact hγ

/-- The old zero scalar measurement fails the first expansion of the new datum whenever
`Tfun 0 ≠ 0`.  This is the direct statement that `scalarMeasure := 0` is no longer a
bypass of `CorInitialSynchronousObservationsStatement`. -/
theorem zeroScalarMeasure_bypass_fails
    (T : ℝ) (hT : 0 < T)
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) (hT0 : D.Tfun 0 ≠ 0)
    (sched : ℝ → ℝ) :
    ¬ ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      |Real.exp (-(sched γ)) * (0 : ℝ) + D.Tfun 0| ≤ γ :=
  old_zero_scalarMeasure_fails sched (D.Tfun 0) hT0

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] in
/-- The signed-axis limit tensor is `Lfun v • e_1`. -/
theorem earlySeedShapeLimit_signed (q : Sec10CylinderQuotient)
    (Lfun cfun : InitialTensor M → ℝ) (v : InitialTensor M) (hq : q ≠ .reflected) :
    earlySeedShapeLimit q Lfun cfun v = fun y => Lfun v • earlySeedE1 y := by
  funext y
  simp [earlySeedShapeLimit, hq]

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] in
/-- The reflected-axis limit tensor is `cfun v • dx² + Lfun v • e_2`. -/
theorem earlySeedShapeLimit_reflected (Lfun cfun : InitialTensor M → ℝ)
    (v : InitialTensor M) :
    earlySeedShapeLimit .reflected Lfun cfun v =
      fun y => cfun v • earlySeedDx2 y + Lfun v • earlySeedE2 y := by
  funext y
  simp [earlySeedShapeLimit]

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] in
/-- The signed model profile `e_1` is normalised by `L_1`: `L_1(e_1) = 1` whenever its
`L²` norm does not vanish.  This pins the normalisation of `paper:13300--13302`. -/
theorem earlySeedLCoeff_e1 (h : earlySeedL2Inner earlySeedE1 earlySeedE1 ≠ 0) :
    earlySeedLCoeff .product earlySeedE1 = 1 := by
  simp [earlySeedLCoeff, h]

/-- The reflected model profile `e_2` is normalised by `L_2`: `L_2(e_2) = 1` whenever its
`L²` norm does not vanish. -/
theorem earlySeedLCoeff_e2 (h : earlySeedL2Inner earlySeedE2 earlySeedE2 ≠ 0) :
    earlySeedLCoeff .reflected earlySeedE2 = 1 := by
  simp [earlySeedLCoeff, h]

/-- The old degenerate profile `timeCoeff = e^s * Tfun` is therefore incompatible with the
new definition on the zero tensor. -/
example (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (χ : Sec10Cyl → ℝ)
    (c s : ℝ) (hc : c ≠ 0) : True := by
  have := old_degenerate_timeCoeff_ne Q χ c s hc
  trivial


section ModelWitness

/-- The model point `(N, 1)` with `N = (1,0,0)` on `S²` and axial coordinate `1`. -/
def modelPoint : Sec10Cyl := (⟨EuclideanSpace.single 0 1, by simp⟩, 1)

/-- A horizontal (spherical) tangent vector at `modelPoint`, nonzero. -/
def modelW : TangentSpace Sec10CylModel modelPoint :=
  (EuclideanSpace.single 1 1, (0 : ℝ))

/-- Pullback of a tensor annihilates a vector in the kernel of the differential. -/
lemma pullback_zero_of_mfderiv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (f : M → M') (α : (x : M') → Tensor0SBundle.Tensor0SSpace 2 I' x)
    (x : M) (v : TangentSpace I x) (h : mfderiv I I' f x v = 0) :
    TensorLieDeriv.mpullbackTensor0S (I := I) (M := M) (I' := I') (M' := M') f α x
      (fun _ => v) = 0 := by
  rw [TensorLieDeriv.mpullbackTensor0S]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have hfun : (fun _ : Fin 2 => (mfderiv I I' f x) v) =
      (0 : Fin 2 → TangentSpace I' (f x)) := by
    funext i
    exact h
  rw [hfun]
  simp

lemma modelW_ne_zero : modelW ≠ 0 := by
  intro h
  have h1 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    have hp := congrArg (fun z : TangentSpace Sec10CylModel modelPoint => z.1) h
    change (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 at hp
    exact hp
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h1
  simp at h2

lemma model_mfderiv_snd :
    mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun y : Sec10Cyl => y.2) modelPoint modelW = 0 := by
  rw [mfderiv_snd]
  rfl

lemma model_vec2_eq : vec2 modelW modelW = (fun _ : Fin 2 => modelW) := by
  funext i
  fin_cases i <;> simp [vec2]

lemma model_dx2_zero : earlySeedDx2 modelPoint (vec2 modelW modelW) = 0 := by
  rw [earlySeedDx2]
  rw [model_vec2_eq]
  exact pullback_zero_of_mfderiv_eq_zero (fun y : Sec10Cyl => y.2)
    (fun t => Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (euclideanMetric (E := ℝ)) t) modelPoint modelW model_mfderiv_snd

/-- The model profile `e_0 = g_S` is nonzero at the concrete point `(N,1)`, evaluated on the
nonzero horizontal vector `modelW`. -/
lemma model_e0_ne_zero : earlySeedE0 modelPoint (vec2 modelW modelW) ≠ 0 := by
  have hdx := model_dx2_zero
  have hpos : 0 < cylinderModelMetric.inner modelPoint modelW modelW :=
    cylinderModelMetric.pos modelPoint modelW modelW_ne_zero
  change (Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric modelPoint) (vec2 modelW modelW) -
    (earlySeedDx2 modelPoint) (vec2 modelW modelW) ≠ 0
  rw [hdx, sub_zero]
  rw [model_vec2_eq]
  rw [Tensor0SBundle.metricTensorField_apply]
  exact ne_of_gt hpos

/-- `e_1 = x g_S` is nonzero at `(N,1)`. -/
lemma model_e1_ne_zero : earlySeedE1 modelPoint ≠ 0 := by
  intro h
  have h1 := congrArg (fun A => A (vec2 modelW modelW)) h
  change modelPoint.2 • earlySeedE0 modelPoint (vec2 modelW modelW) = 0 at h1
  have h2 : earlySeedE0 modelPoint (vec2 modelW modelW) = 0 :=
    (smul_eq_zero.mp h1).resolve_left (by norm_num [modelPoint])
  exact model_e0_ne_zero h2

/-- `e_2 = (x²-2) g_S` is nonzero at `(N,1)`. -/
lemma model_e2_ne_zero : earlySeedE2 modelPoint ≠ 0 := by
  intro h
  have h1 := congrArg (fun A => A (vec2 modelW modelW)) h
  change (modelPoint.2 ^ 2 - 2) • earlySeedE0 modelPoint (vec2 modelW modelW) = 0 at h1
  have h2 : earlySeedE0 modelPoint (vec2 modelW modelW) = 0 :=
    (smul_eq_zero.mp h1).resolve_left (by norm_num [modelPoint])
  exact model_e0_ne_zero h2

/-- The concrete pointwise squared norm of `e_1` is positive at `(N,1)`. -/
lemma model_e1_normSq_pos :
    0 < Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric modelPoint 2 (earlySeedE1 modelPoint) := by
  have hne : Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric modelPoint 2 (earlySeedE1 modelPoint) ≠ 0 := by
    intro h0
    exact model_e1_ne_zero ((Tensor0SBundle.normSq0S_eq_zero_iff
      (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric modelPoint 2
      (earlySeedE1 modelPoint)).mp h0)
  exact lt_of_le_of_ne (Tensor0SBundle.normSq0S_nonneg
    (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric modelPoint 2
    (earlySeedE1 modelPoint)) (Ne.symm hne)

/-- The concrete pointwise squared norm of `e_2` is positive at `(N,1)`. -/
lemma model_e2_normSq_pos :
    0 < Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric modelPoint 2 (earlySeedE2 modelPoint) := by
  have hne : Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric modelPoint 2 (earlySeedE2 modelPoint) ≠ 0 := by
    intro h0
    exact model_e2_ne_zero ((Tensor0SBundle.normSq0S_eq_zero_iff
      (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric modelPoint 2
      (earlySeedE2 modelPoint)).mp h0)
  exact lt_of_le_of_ne (Tensor0SBundle.normSq0S_nonneg
    (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric modelPoint 2
    (earlySeedE2 modelPoint)) (Ne.symm hne)

end ModelWitness

/-- `earlySeedStandardCutoff m0` inhabits `EarlySeedCutoff m0`, evaluates to `0` at `s = 0`
(avoiding the old `0 < 0` vacuity), and evaluates to `1` at `(ω, 0)` for `s = 1`. -/
theorem earlySeedStandardCutoff_nonvacuous (m0 : ℝ) (p : SpatialNeckSphere) :
    Nonempty (EarlySeedCutoff m0) ∧
    (earlySeedStandardCutoff m0).cutoff 0 (p, 0) = 0 ∧
    (earlySeedStandardCutoff m0).cutoff 1 (p, 0) = 1 := by
  refine ⟨nonempty_earlySeedCutoff m0, ?_, ?_⟩
  · simp [earlySeedStandardCutoff]
  · exact (earlySeedStandardCutoff m0).cutoff_eq_one 1 one_pos (p, 0) (by norm_num)

/-- `earlySeedStandardCutoff (X.m : ℝ)` agrees with `standardCutoffProfile.scaled X 1` for
all positive rescaled times `s > 0` (and hence eventually along `atTop`). -/
theorem earlySeedStandardCutoff_agrees_with_profile (X : CylinderExponents) :
    (∀ s : ℝ, 0 < s →
      (earlySeedStandardCutoff (X.m : ℝ)).cutoff s = standardCutoffProfile.scaled X 1 s) ∧
    (∀ᶠ s in atTop,
      (earlySeedStandardCutoff (X.m : ℝ)).cutoff s = standardCutoffProfile.scaled X 1 s) :=
  ⟨fun _ hs => earlySeedStandardCutoff_eq_profileCutoff_of_pos X hs,
   earlySeedStandardCutoff_eventually_eq_profileCutoff X⟩

/-- The standard cutoff has the literal scaled form on all positive rescaled times:
`cutoff s y = standardCutoffProfile.fn (y.2 / s^m0)`. -/
theorem earlySeedStandardCutoff_is_standard (m0 : ℝ) :
    ∀ s : ℝ, 0 < s → ∀ y : Sec10Cyl,
      (earlySeedStandardCutoff m0).cutoff s y =
        standardCutoffProfile.fn (y.2 / s ^ m0) := by
  intro s hs y
  simp [earlySeedStandardCutoff, hs]

/-- The endpoint tangent of a `ProperEarlySeedData` is determined by the chart map on
late tubes: any chart family with the same underlying map and with late-tube quotient
embeddings must be tagged by `D.tangent`.  In particular, retagging the tangent to a
different quotient while keeping the same charts is impossible. -/
theorem properEarlySeedData_tangent_determined_by_embedding
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) (F : ℝ → Sec10CylChart M)
    (hfun : ∀ᶠ s in atTop, (F s).toFun = (D.charts.chart s).toFun)
    (hemb : ∀ᶠ s in atTop, Sec10QuotientTubeEmbedding (F s) (s ^ D.charts.m0)) :
    ∀ᶠ s in atTop, (F s).quotient = D.tangent :=
  D.quotient_eq_of_chart_eq hfun hemb

/-- The normalized shape response of the zero test is `0`, so it cannot be an admissible
scalar test pair of `paper:14152--14155` (whose response is normalized to `1`).  This
directly refutes the old `section13AdmitsZeroShapeTest` probe. -/
theorem not_isScalarTestPair_zero (q : Sec10CylinderQuotient) (ρ : Sec10Cyl → ℝ) :
    ¬ IsScalarTestPair q ρ (fun _ => 0) := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hshape⟩
  simp at hshape

/-- No `EarlySeedBKComparison` (for `-1 < Sstar`) can make an instantaneous jump from the
identity at `t = 0` to a nonidentity stationary map `Φ₀` on `(0, 1 - e^{-(S*+1)}]`: the
time-trace continuity theorem `EarlySeedBKComparison.psi_inv_tendsto_id_zero` forces
`Φ₀ y = y` for every `y : OrientationDoubleCover M`. -/
theorem earlySeedBKComparison_no_instantaneous_jump
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    {D : ProperEarlySeedData (M := M) (S := S) K z}
    {S' : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {J rfac Sstar : ℝ}
    (comp : EarlySeedBKComparison (M := M) S K z D S' J rfac Sstar)
    (hS : -1 < Sstar)
    (Φ₀ : OrientationDoubleCover M → OrientationDoubleCover M)
    (hjump : ∀ t ∈ Set.Ioc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))),
      ∀ y : OrientationDoubleCover M, (comp.psi t).symm y = Φ₀ y) :
    ∀ y : OrientationDoubleCover M, Φ₀ y = y := by
  intro y
  have htU_pos : 0 < 1 - Real.exp (-(Sstar + 1)) := by
    have hexp : Real.exp (-(Sstar + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have ht_id : Tendsto (fun t : ℝ => (comp.psi t).symm y) (𝓝[>] (0 : ℝ)) (𝓝 y) :=
    (comp.psi_inv_tendsto_id_zero hS y).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht => le_of_lt ht))
  have ht_const : Tendsto (fun t : ℝ => (comp.psi t).symm y) (𝓝[>] (0 : ℝ)) (𝓝 (Φ₀ y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htU_pos)]
      with t htpos htlt
    exact (hjump t ⟨htpos, htlt.le⟩ y).symm
  exact tendsto_nhds_unique ht_const ht_id

/-- Positive-witness regression for `paper/generic-type-i.tex:14148--14159`: for every
quotient `q ∈ {.product, .untwisted, .reflected}`, the concrete pair
`(earlySeedStdRho, earlySeedStdPsi q)` built from the smooth even axial bump inhabits
`IsScalarTestPair q`, has strictly positive variance, has odd parity when `q ≠ .reflected`
and even parity when `q = .reflected`, and satisfies both normalizations (`∫ ψ = 0` and
`∫ ψ (-H_q - 2 H_q'') = 1`). -/
theorem earlySeedStdPair_full_witness (q : Sec10CylinderQuotient) :
    IsEvenAxialWeight earlySeedStdRho ∧
    IsScalarTestPair q earlySeedStdRho (earlySeedStdPsi q) ∧
    0 < earlySeedVariance q earlySeedStdRho ∧
    (q ≠ .reflected → ∀ y : Sec10Cyl, earlySeedStdPsi q (y.1, -y.2) = -earlySeedStdPsi q y) ∧
    (q = .reflected → ∀ y : Sec10Cyl, earlySeedStdPsi q (y.1, -y.2) = earlySeedStdPsi q y) :=
  ⟨earlySeedStdRho_isEvenAxialWeight,
   earlySeedStdPair_isScalarTestPair q,
   earlySeedVariance_stdRho_pos q,
   fun hq => earlySeedStdPsi_odd_of_ne_reflected q hq,
   fun hq => hq ▸ earlySeedStdPsi_even_reflected⟩

/-- Onset-time validity regression (`s33`): `Real.exp (-J) ≤ T` rules out the pre-start
choice `T = Real.exp (-J) / 2` and guarantees that every rescaled time `s ≥ J` (and every
time in `[j, j + 1]` for `J ≤ j`) evaluates the flow inside `[0, T)`. -/
theorem earlySeed_onset_time_bounds_regression (T J : ℝ) (hJT : Real.exp (-J) ≤ T) :
    (∀ s : ℝ, J ≤ s → T - Real.exp (-s) ∈ Set.Ico 0 T) ∧
    (∀ j : ℤ, J ≤ (j : ℝ) → ∀ s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
      T - Real.exp (-s) ∈ Set.Ico 0 T) ∧
    ¬ (Real.exp (-J) ≤ Real.exp (-J) / 2) := by
  refine ⟨fun s hs => earlySeed_rescaled_time_mem_Ico hJT hs,
    fun j hj s hs => earlySeed_rescaled_time_mem_Ico hJT (hj.trans hs.1), ?_⟩
  have hpos : 0 < Real.exp (-J) := Real.exp_pos (-J)
  linarith

/-- Nonnegative extended unit-interval integral regression (`s33`): unlike Bochner
`intervalIntegral` (which collapses to `0` by `intervalIntegral.integral_undef` on
non-integrable functions), the extended Lebesgue integral on `Set.Icc (j : ℝ) ((j : ℝ) + 1)`
preserves `⊤` and sends the non-integrable singularity `s ↦ (s - j)⁻²` to `⊤`. -/
theorem earlySeed_unit_interval_lintegral_noncollapse (j : ℤ) :
    (∫⁻ _ in Set.Icc (j : ℝ) ((j : ℝ) + 1), (⊤ : ℝ≥0∞)) = ⊤ ∧
    (∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1),
      ENNReal.ofReal (1 / (s - (j : ℝ)) ^ 2)) = ⊤ := by
  have hvol_unit : volume (Set.Icc (j : ℝ) ((j : ℝ) + 1)) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  constructor
  · rw [setLIntegral_const, hvol_unit, mul_one]
  · have hge : ∀ n : ℕ, (n : ℝ≥0∞) ≤
        ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1),
          ENNReal.ofReal (1 / (s - (j : ℝ)) ^ 2) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
        let A : Set ℝ := Set.Ioc (j : ℝ) ((j : ℝ) + 1 / (n : ℝ))
        have hsub : A ⊆ Set.Icc (j : ℝ) ((j : ℝ) + 1) := fun s hs =>
          ⟨hs.1.le, by linarith [hs.2, hinv_le]⟩
        have hmeas : volume A = ENNReal.ofReal (1 / (n : ℝ)) := by
          simp only [A, Real.volume_Ioc]
          ring_nf
        have hlow : ∀ s ∈ A,
            ENNReal.ofReal ((n : ℝ) ^ 2) ≤ ENNReal.ofReal (1 / (s - (j : ℝ)) ^ 2) := by
          intro s hs
          apply ENNReal.ofReal_le_ofReal
          have hs_pos : 0 < s - (j : ℝ) := sub_pos.mpr hs.1
          have hs_le : s - (j : ℝ) ≤ 1 / (n : ℝ) := by linarith [hs.2]
          have hsq_pos : 0 < (s - (j : ℝ)) ^ 2 := sq_pos_of_pos hs_pos
          have hsq_le : (s - (j : ℝ)) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
            nlinarith
          rw [le_div_iff₀ hsq_pos]
          have hprod : (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2 = 1 := by
            field_simp [hn_pos.ne']
          nlinarith
        calc
          (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) ^ 2) * ENNReal.ofReal (1 / (n : ℝ)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_natCast]
            congr 1
            field_simp [hn_pos.ne']
          _ = ∫⁻ _ in A, ENNReal.ofReal ((n : ℝ) ^ 2) := by
            rw [setLIntegral_const, hmeas]
          _ ≤ ∫⁻ s in A, ENNReal.ofReal (1 / (s - (j : ℝ)) ^ 2) :=
            setLIntegral_mono' measurableSet_Ioc hlow
          _ ≤ ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1),
              ENNReal.ofReal (1 / (s - (j : ℝ)) ^ 2) :=
            lintegral_mono_set hsub
    exact eq_top_iff.mpr (by
      rw [← ENNReal.iSup_natCast]
      exact iSup_le hge)

omit [ConnectedSpace M] [T3Space M] in
/-- Volume-pairing positivity regression (`s33`): for any closed Riemannian 3-manifold `(M, g)`
and any nonzero smooth `(0,2)`-tensor field `A`, the actual Riemannian volume pairing
`initialL2Inner g A A` is strictly positive. -/
theorem initialL2Inner_smooth_definite_regression
    (g : SmoothRiemannianMetric I3 M)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (hA : (fun x => A x) ≠ 0) :
    0 < initialL2Inner g (fun x => A x) (fun x => A x) :=
  initialL2Inner_self_pos_of_ne_zero g A hA

/-- Concrete `EarlySeedVSpace`-valued trajectory regression (`s34`): the smooth cut-off
cylinder-metric family `s ↦ earlySeedToV (χ_s • (s • ḡ))` on `[1, 2]` (with `m0 = 2`) is
continuous, a.e. strongly measurable, and belongs to `MemLp · 2 (volume.restrict [1, 2])` in
the genuine Hilbert space `EarlySeedVSpace`, with strictly positive `eLpNorm`. -/
theorem earlySeedVSpace_concrete_trajectory_memLp :
    let χ := (earlySeedStandardCutoff 2).cutoff
    let hχ := (earlySeedStandardCutoff 2).cutoff_smooth
    let u : ℝ → EarlySeedVSpace := fun s =>
      earlySeedToV (earlySeedCutoffField (χ s) (hχ s)
        (s • Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl)
          cylinderModelMetric))
    let μI := volume.restrict (Set.Icc (1 : ℝ) 2)
    ContinuousOn u (Set.Icc (1 : ℝ) 2) ∧
    AEStronglyMeasurable u μI ∧
    MemLp u 2 μI ∧
    0 < eLpNorm u 2 μI := by
  intro χ hχ u μI
  let gCyl : EarlySeedField 2 :=
    Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
  let B : ℝ → EarlySeedField 2 := fun s => s • gCyl
  have hB_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (B p.1) p.2)
      (Set.Icc (1 : ℝ) 2 ×ˢ tube ((2 : ℝ) ^ (2 : ℝ))) := by
    have heq : (fun p : ℝ × Sec10Cyl => earlySeedVRep (B p.1) p.2) =
        fun p : ℝ × Sec10Cyl => p.1 • earlySeedVRep gCyl p.2 := by
      funext p
      exact earlySeedVRep_smul p.1 gCyl p.2
    rw [heq]
    exact (continuous_fst.smul ((earlySeedVRep_continuous gCyl).comp continuous_snd)).continuousOn
  have hcut := earlySeedCutoff_joint_vRep_continuousOn χ hχ B (m0 := 2) (a := 1) (b := 2)
    (by norm_num) one_pos (fun s hs y => by simp [χ, earlySeedStandardCutoff, hs]) hB_cont
  have hu_cont : ContinuousOn u (Set.Icc (1 : ℝ) 2) :=
    earlySeedToV_continuousOn_of_joint_continuous
      (fun s => earlySeedCutoffField (χ s) (hχ s) (B s)) hcut.2 hcut.1
  have hu_meas : AEStronglyMeasurable u μI := hu_cont.aestronglyMeasurable measurableSet_Icc
  have hu_mem : MemLp u 2 μI := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    refine MemLp.of_bound hu_meas (max 0 C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hC s hs).trans (le_max_right 0 C)
  have hu1_ne : u 1 ≠ 0 := by
    have hm1 : MemLp (earlySeedVRep (earlySeedCutoffField (χ 1) (hχ 1) (B 1))) 2
        cylinderGaussianMeasure :=
      earlySeedVRep_memLp_of_support_in_tube _ (hcut.1 1 ⟨le_rfl, by norm_num⟩)
    intro h0
    have hen : ‖earlySeedToV (earlySeedCutoffField (χ 1) (hχ 1) (B 1))‖ₑ ^ 2 = 0 := by
      change ‖u 1‖ₑ ^ 2 = 0
      simp [h0]
    rw [earlySeedToV_enorm_sq _ hm1] at hen
    have hpt_pos : 0 < ENNReal.ofReal
        (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
            (modelPoint.1, 0) 2
            (earlySeedCutoffField (χ 1) (hχ 1) (B 1) (modelPoint.1, 0)) +
          Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
            (modelPoint.1, 0) 3
            (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
              (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) (modelPoint.1, 0))) := by
      have hχ1 : χ 1 (modelPoint.1, 0) = 1 :=
        (earlySeedStandardCutoff 2).cutoff_eq_one 1 one_pos (modelPoint.1, 0) (by norm_num)
      have hg_ne : gCyl (modelPoint.1, 0) ≠ 0 := by
        intro hgz
        have hval := congrArg
          (fun T => T (fun _ : Fin 2 => ((0 : TangentSpace (𝓡 2) modelPoint.1), (1 : ℝ)))) hgz
        change (cylinderModelMetric.inner (modelPoint.1, 0)
            ((0 : TangentSpace (𝓡 2) modelPoint.1), (1 : ℝ))
            ((0 : TangentSpace (𝓡 2) modelPoint.1), (1 : ℝ))) = 0 at hval
        rw [cylinderModelMetric_inner_eq] at hval
        simp at hval
      have hcut_eq : earlySeedCutoffField (χ 1) (hχ 1) (B 1) (modelPoint.1, 0) =
          gCyl (modelPoint.1, 0) := by
        change χ 1 (modelPoint.1, 0) • ((1 : ℝ) • gCyl (modelPoint.1, 0)) = gCyl (modelPoint.1, 0)
        rw [hχ1, one_smul, one_smul]
      rw [hcut_eq]
      have hpos1 : 0 < Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
          cylinderModelMetric (modelPoint.1, 0) 2 (gCyl (modelPoint.1, 0)) := by
        have hne : Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
            cylinderModelMetric (modelPoint.1, 0) 2 (gCyl (modelPoint.1, 0)) ≠ 0 := fun h =>
          hg_ne ((Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mp h)
        exact lt_of_le_of_ne (Tensor0SBundle.normSq0S_nonneg _ _ _ _) (Ne.symm hne)
      have hnn2 : 0 ≤ Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
          cylinderModelMetric (modelPoint.1, 0) 3
          (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
            (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) (modelPoint.1, 0)) :=
        Tensor0SBundle.normSq0S_nonneg _ _ _ _
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hcont_f : Continuous (fun y : Sec10Cyl => ENNReal.ofReal
        (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
            (earlySeedCutoffField (χ 1) (hχ 1) (B 1) y) +
          Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 3
            (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
              (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y))) := by
      have heq : (fun y : Sec10Cyl => ENNReal.ofReal
          (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
              (earlySeedCutoffField (χ 1) (hχ 1) (B 1) y) +
            Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 3
              (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
                (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y))) =
          fun y => ENNReal.ofReal
            (‖earlySeedVRep (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y‖ ^ 2) := by
        funext y
        rw [earlySeedVRep_norm_sq]
      rw [heq]
      exact ENNReal.continuous_ofReal.comp
        ((continuous_norm.comp (earlySeedVRep_continuous _)).pow 2)
    have hopen : IsOpen {y : Sec10Cyl |
        0 < ENNReal.ofReal
          (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
              (earlySeedCutoffField (χ 1) (hχ 1) (B 1) y) +
            Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 3
              (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
                (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y))} :=
      isOpen_lt continuous_const hcont_f
    have hae : (fun y : Sec10Cyl => ENNReal.ofReal
        (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
            (earlySeedCutoffField (χ 1) (hχ 1) (B 1) y) +
          Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 3
            (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
              (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y))) =ᵐ[cylinderGaussianMeasure] 0 :=
      (lintegral_eq_zero_iff hcont_f.measurable).mp hen
    have hmeas_zero : cylinderGaussianMeasure {y : Sec10Cyl |
        0 < ENNReal.ofReal
          (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
              (earlySeedCutoffField (χ 1) (hχ 1) (B 1) y) +
            Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 3
              (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
                (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y))} = 0 := by
      have hsub : {y : Sec10Cyl |
          0 < ENNReal.ofReal
            (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
                (earlySeedCutoffField (χ 1) (hχ 1) (B 1) y) +
              Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 3
                (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
                  (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y))} ⊆
          {y : Sec10Cyl | ENNReal.ofReal
            (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
                (earlySeedCutoffField (χ 1) (hχ 1) (B 1) y) +
              Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 3
                (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
                  (earlySeedCutoffField (χ 1) (hχ 1) (B 1)) y)) ≠ 0} :=
        fun _ hy => ne_of_gt hy
      exact measure_mono_null hsub hae
    let _ : cylinderGaussianMeasure.IsOpenPosMeasure := cylinderGaussianMeasure_isOpenPos
    exact (hopen.measure_pos cylinderGaussianMeasure ⟨(modelPoint.1, 0), hpt_pos⟩).ne' hmeas_zero
  have help_pos : 0 < eLpNorm u 2 μI := by
    by_contra hle
    have h0 : eLpNorm u 2 μI = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hae : u =ᵐ[μI] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp h0
    have hopen_u : IsOpen {s : ℝ | s ∈ Set.Ioo (1 : ℝ) 2 ∧ u s ≠ 0} := by
      have hcont_ioo : ContinuousOn u (Set.Ioo (1 : ℝ) 2) := hu_cont.mono Set.Ioo_subset_Icc_self
      have hsub : {s : ℝ | s ∈ Set.Ioo (1 : ℝ) 2 ∧ u s ≠ 0} =
          Set.Ioo (1 : ℝ) 2 ∩ u ⁻¹' {0}ᶜ := rfl
      rw [hsub]
      exact hcont_ioo.isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl
    have hex_ioo : ∃ s ∈ Set.Ioo (1 : ℝ) 2, u s ≠ 0 := by
      have htend : Tendsto u (𝓝[Set.Icc (1 : ℝ) 2] 1) (𝓝 (u 1)) :=
        hu_cont 1 ⟨le_rfl, by norm_num⟩
      have hmem : ∀ᶠ s in 𝓝[Set.Icc (1 : ℝ) 2] 1, u s ≠ 0 :=
        htend.eventually (isClosed_singleton.isOpen_compl.mem_nhds hu1_ne)
      have hmem_ioo : ∀ᶠ s in 𝓝[Set.Ioo (1 : ℝ) 2] 1, u s ≠ 0 :=
        hmem.filter_mono (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
      have hnebot : (𝓝[Set.Ioo (1 : ℝ) 2] (1 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩)
      obtain ⟨s, hs_ne, hs_ioo⟩ := (hmem_ioo.and self_mem_nhdsWithin).exists
      exact ⟨s, hs_ioo, hs_ne⟩
    obtain ⟨s0, hs0_ioo, hs0_ne⟩ := hex_ioo
    have hvol_pos : 0 < volume {s : ℝ | s ∈ Set.Ioo (1 : ℝ) 2 ∧ u s ≠ 0} :=
      hopen_u.measure_pos volume ⟨s0, hs0_ioo, hs0_ne⟩
    have hnull : volume {s : ℝ | s ∈ Set.Ioo (1 : ℝ) 2 ∧ u s ≠ 0} = 0 := by
      have hsub : {s : ℝ | s ∈ Set.Ioo (1 : ℝ) 2 ∧ u s ≠ 0} ⊆
          {s : ℝ | u s ≠ 0} ∩ Set.Icc (1 : ℝ) 2 := fun s ⟨hs1, hs2⟩ =>
        ⟨hs2, Set.Ioo_subset_Icc_self hs1⟩
      have hμ0 : μI {s : ℝ | u s ≠ 0} = 0 := hae
      rw [Measure.restrict_apply' measurableSet_Icc] at hμ0
      exact measure_mono_null hsub hμ0
    exact hvol_pos.ne' hnull
  exact ⟨hu_cont, hu_meas, hu_mem, help_pos⟩

/-- Nonmeasurable indicator regression in `EarlySeedVSpace` (`s34`): even for a nonzero vector
`v₀ : EarlySeedVSpace` and any subset `S : Set ℝ` that is not null-measurable on `[0, 1]`,
the `EarlySeedVSpace`-valued indicator `S.indicator (fun _ => v₀)` has finite extended lower
integral `≤ ‖v₀‖ₑ ^ 2 < ⊤` yet is **not** in `MemLp · 2 (volume.restrict [0, 1])`.  This
demonstrates why `earlySeedVTrajectory_aestronglyMeasurable` is required in addition to a
finite `lintegral`. -/
theorem earlySeedVSpace_nonmeasurable_indicator_not_memLp
    (v₀ : EarlySeedVSpace) (hv₀ : v₀ ≠ 0) (S : Set ℝ)
    (hS : ¬ NullMeasurableSet S (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    let f : ℝ → EarlySeedVSpace := S.indicator (fun _ => v₀)
    let μ01 := volume.restrict (Set.Icc (0 : ℝ) 1)
    (∫⁻ s in Set.Icc (0 : ℝ) 1, ‖f s‖ₑ ^ 2) ≤ ‖v₀‖ₑ ^ 2 ∧
    ‖v₀‖ₑ ^ 2 < ⊤ ∧
    ¬ MemLp f 2 μ01 := by
  intro f μ01
  have hvol01 : volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  refine ⟨?_, ENNReal.pow_lt_top enorm_lt_top, ?_⟩
  · calc
      ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖f s‖ₑ ^ 2
          ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ‖v₀‖ₑ ^ 2 := by
            refine setLIntegral_mono' measurableSet_Icc fun s _ => ?_
            by_cases hs : s ∈ S
            · simp [f, hs]
            · simp [f, hs]
      _ = ‖v₀‖ₑ ^ 2 := by
            rw [setLIntegral_const, hvol01, mul_one]
  · intro hmem
    have hmeas : AEStronglyMeasurable f μ01 := hmem.aestronglyMeasurable
    have hnull : NullMeasurableSet ((fun s => ‖f s‖) ⁻¹' ({0}ᶜ : Set ℝ)) μ01 :=
      hmeas.norm.aemeasurable.nullMeasurable isClosed_singleton.isOpen_compl.measurableSet
    have hpre : (fun s => ‖f s‖) ⁻¹' ({0}ᶜ : Set ℝ) = S := by
      ext s
      by_cases hs : s ∈ S <;> simp [f, hs, hv₀]
    rw [hpre] at hnull
    exact hS hnull

/-- Sobolev subspace regression (`s35`): a nonzero ambient jet `(0, W) ∈ EarlySeedVSpace` with
zero `(0,2)`-tensor component and nonzero `(0,3)`-derivative component is explicitly excluded from
`earlySeedSobolevSubspace q` for every cylindrical quotient `q : Sec10CylinderQuotient`. -/
theorem earlySeedSobolevV_excludes_zero_tensor_nonzero_deriv_regression
    (q : Sec10CylinderQuotient) :
    let W : EarlySeedVFiber :=
      WithLp.toLp 2 (0, EuclideanSpace.single (fun _ : Fin 3 => (0 : Fin 4)) (1 : ℝ))
    let u0 : EarlySeedVSpace := MemLp.toLp (fun _ : Sec10Cyl => W) (memLp_const W)
    earlySeedAmbientToH u0 = 0 ∧
    u0 ≠ 0 ∧
    u0 ∉ earlySeedSobolevSubspace q := by
  intro W u0
  have h1 : (WithLp.ofLp W).1 = 0 := rfl
  have hW_ne : W ≠ 0 := by
    intro h0
    have h2 := congrArg (fun v : EarlySeedVFiber =>
      ((WithLp.ofLp v).2 : EuclideanSpace ℝ (Fin 3 → Fin 4)) (fun _ => 0)) h0
    simp [W] at h2
  have hH0 : earlySeedAmbientToH u0 = 0 := by
    apply Lp.ext
    filter_upwards [earlySeedVFiberFst.coeFn_compLpL u0,
      (memLp_const W).coeFn_toLp,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2 → Fin 4)) 2 cylinderGaussianMeasure]
      with y hy1 hy2 hy0
    change (earlySeedVFiberFst.compLpL 2 cylinderGaussianMeasure u0 : Sec10Cyl → _) y = _
    rw [hy1]
    change earlySeedVFiberFst
        ((MemLp.toLp (fun _ : Sec10Cyl => W) (memLp_const W) : Sec10Cyl → _) y) = _
    rw [hy2, hy0]
    exact h1
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have hae : (fun _ : Sec10Cyl => W) =ᵐ[cylinderGaussianMeasure] 0 := by
      filter_upwards [(memLp_const W).coeFn_toLp,
        Lp.coeFn_zero EarlySeedVFiber 2 cylinderGaussianMeasure] with y hy1 hy2
      rw [← hy1]
      change (u0 : Sec10Cyl → EarlySeedVFiber) y = _
      rw [h0, hy2]
    have hnull : cylinderGaussianMeasure (Set.univ : Set Sec10Cyl) = 0 :=
      measure_mono_null (fun _ _ => hW_ne) hae
    rw [cylinderGaussianMeasure_univ] at hnull
    exact one_ne_zero hnull
  exact ⟨hH0, hu0_ne, earlySeedSobolev_excludes_zero_tensor_nonzero_deriv q W h1 hW_ne⟩

/-- Quotient separation regression (`s36`): the smooth cut-off spherical mode
`χ_1 • e_1 = χ_1 • x g_S` (`g_S = ḡ - dx²`, literally `earlySeedE0`) lies in
`earlySeedSobolevSubspace .product` and `earlySeedSobolevSubspace .untwisted`, and does
**NOT** lie in `earlySeedSobolevSubspace .reflected`. -/
theorem earlySeedSobolevV_quotient_separation_regression :
    let χ1 := (earlySeedStandardCutoff 2).cutoff 1
    let hχ1 := (earlySeedStandardCutoff 2).cutoff_smooth 1
    let gCyl : EarlySeedCylField 2 :=
      Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
    let dxF : EarlySeedCylField 1 :=
      Tensor0SBundle.partialEval0SField (I := Sec10CylModel) gCyl (earlySeedFrame 3)
    let gS : EarlySeedCylField 2 :=
      gCyl - Tensor0SBundle.tensor0SFieldProduct (∞ : WithTop ℕ∞) dxF dxF
    let f1 : EarlySeedCylField 2 :=
      Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
        (fun y : Sec10Cyl => χ1 y * y.2)
        (hχ1.mul (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))) gS
    earlySeedToV f1 ∈ earlySeedSobolevSubspace .product ∧
    earlySeedToV f1 ∈ earlySeedSobolevSubspace .untwisted ∧
    earlySeedToV f1 ∉ earlySeedSobolevSubspace .reflected := by
  intro χ1 hχ1 gCyl dxF gS f1
  have hdx_apply : ∀ (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
      dxF y (fun _ : Fin 1 => w) = w.2 := by
    intro y w
    dsimp only [dxF]
    rw [Tensor0SBundle.partialEval0SField_apply, tensor0S_curry_apply_cons,
      Tensor0SBundle.metricTensorField_apply]
    simpa [Fin.cons_zero] using earlySeedFrame_inner_three y w
  have hgS_apply : ∀ (y : Sec10Cyl) (u w : TangentSpace Sec10CylModel y),
      gS y ![u, w] = 2 * ⟪dIncl (n := 2) y.1 u.1, dIncl (n := 2) y.1 w.1⟫ := by
    intro y u w
    have hsub : gS y ![u, w] =
        gCyl y ![u, w] -
          (Tensor0SBundle.tensor0SFieldProduct (∞ : WithTop ℕ∞) dxF dxF y) ![u, w] := rfl
    rw [hsub, DifferentialGeometry.Geometry.Curvature.tensor0SFieldProduct_apply,
      Tensor0SBundle.Tensor0SSpace.product_apply]
    have h0 : (![u, w] ∘ Fin.castAdd 1) = (fun _ : Fin 1 => u) := by
      funext i; fin_cases i; rfl
    have h1 : (![u, w] ∘ Fin.natAdd 1) = (fun _ : Fin 1 => w) := by
      funext i; fin_cases i; rfl
    rw [h0, h1, hdx_apply y u, hdx_apply y w]
    change cylinderModelMetric.inner y u w - u.2 * w.2 = _
    rw [cylinderModelMetric_inner_eq]
    ring
  have hSymm : IsSymmetricCylField f1 := by
    intro y u w
    change (χ1 y * y.2) * gS y ![u, w] = (χ1 y * y.2) * gS y ![w, u]
    rw [hgS_apply, hgS_apply, real_inner_comm]
  have hχ1_ax : ∀ y z : Sec10Cyl, y.2 = z.2 → χ1 y = χ1 z :=
    (earlySeedStandardCutoff 2).cutoff_axial 1
  have hχ1_even : ∀ y : Sec10Cyl, χ1 (y.1, -y.2) = χ1 y :=
    (earlySeedStandardCutoff 2).cutoff_even 1
  have hχ1_supp : ∀ y : Sec10Cyl, (1 : ℝ) < |y.2| → earlySeedVRep f1 y = 0 := by
    intro y hy
    have hgt : (1 : ℝ) ^ (2 : ℝ) < |y.2| := by simpa using hy
    have hnhds : (fun z : Sec10Cyl => χ1 z * z.2) =ᶠ[𝓝 y] 0 := by
      have hopen : IsOpen {z : Sec10Cyl | (1 : ℝ) < |z.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      filter_upwards [hopen.mem_nhds hy] with z hz
      have h0 : χ1 z = 0 := by
        by_contra hne
        have hlt := (earlySeedStandardCutoff 2).cutoff_support 1 one_pos z hne
        simp only [Real.one_rpow] at hlt
        linarith
      simp [h0]
    have hf0 : χ1 y * y.2 = 0 := hnhds.eq_of_nhds
    have hdmv : ∀ i : Fin 4,
        mvfderiv (I := Sec10CylModel) (fun z : Sec10Cyl => χ1 z * z.2) y
          (earlySeedFrame i y) = 0 := by
      intro i
      change (mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun z : Sec10Cyl => χ1 z * z.2) y)
        (earlySeedFrame i y) = 0
      rw [hnhds.mfderiv_eq]
      change (mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun _ : Sec10Cyl => (0 : ℝ)) y) _ = 0
      simp [mfderiv_const]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext I
      change (χ1 y * y.2) * gS y (fun r => earlySeedFrame (I r) y) = 0
      simp [hf0]
    · apply WithLp.ofLp_injective 2
      funext J
      change metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric f1 y
          (fun r => earlySeedFrame (J r) y) = 0
      rw [metricNabla0S_smulByFun_eval_frame _ _ gS y J, hdmv (J 0), hf0]
      simp
  have hMem : MemLp (earlySeedVRep f1) 2 cylinderGaussianMeasure :=
    earlySeedVRep_memLp_of_support_in_tube f1 hχ1_supp
  have hInv_untw : IsQuotientInvariantCylField .untwisted f1 := by
    intro y v
    have hact_d : ∀ w : TangentSpace Sec10CylModel y,
        dIncl (n := 2) (-y.1)
            (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y w).1 =
          -(dIncl (n := 2) y.1 w.1) ∧
        (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y w).2 = w.2 := by
      intro w
      have hant_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun p : SpatialNeckSphere => -p) :=
        contMDiff_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      have hprod := mfderiv_prodMk (x := y)
        ((hant_sm.comp (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := SpatialNeckSphere)
          (N := ℝ) (n := ∞))).mdifferentiableAt (by simp))
        ((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := SpatialNeckSphere)
          (N := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      have hw_eq : mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y w =
          ((mfderiv Sec10CylModel (𝓡 2) ((fun p : SpatialNeckSphere => -p) ∘ Prod.fst) y).prod
            (mfderiv Sec10CylModel 𝓘(ℝ, ℝ) Prod.snd y)) w :=
        congrArg (fun L => L w) hprod
      let w1 : TangentSpace (𝓡 2) y.1 := w.1
      have hf1 : (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y w).1 =
          mfderiv (𝓡 2) (𝓡 2) (fun p : SpatialNeckSphere => -p) y.1 w1 := by
        have h1 := congrArg Prod.fst hw_eq
        refine h1.trans ?_
        change mfderiv Sec10CylModel (𝓡 2) ((fun p : SpatialNeckSphere => -p) ∘ Prod.fst) y w = _
        rw [mfderiv_comp y (hant_sm.mdifferentiableAt (by simp))
          ((contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := SpatialNeckSphere)
            (N := ℝ) (n := ∞)).mdifferentiableAt (by simp)),
          mfderiv_fst]
        rfl
      have hf2 :
          (mfderiv Sec10CylModel Sec10CylModel
            Sec10CylinderQuotient.untwisted.act y w).2 = w.2 := by
        have h2 := congrArg Prod.snd hw_eq
        refine h2.trans ?_
        change mfderiv Sec10CylModel 𝓘(ℝ, ℝ) Prod.snd y w = w.2
        rw [mfderiv_snd]
        rfl
      refine ⟨?_, hf2⟩
      change dIncl (n := 2) (-y.1) _ = -(dIncl (n := 2) y.1 w1)
      rw [hf1]
      have hneg_eq : (Subtype.val : SpatialNeckSphere → EuclideanSpace ℝ (Fin 3)) ∘
          (fun q : SpatialNeckSphere => -q) =
          (⇑(-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) ∘ Subtype.val := by
        funext q; simp
      have h1 := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) y.1
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
          (by simp))
        (hant_sm.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) y.1
        (((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).contDiff
          (n := ∞)).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
          (by simp))
      have heq : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (-y.1) ∘L
          mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) y.1 =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
            (y.1 : EuclideanSpace ℝ (Fin 3)) ∘L
            mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val y.1 := by
        rw [← h1, hneg_eq]
        exact h2
      have happ := congrArg (fun L => L w1) heq
      change dIncl (n := 2) (-y.1) (mfderiv (𝓡 2) (𝓡 2) (fun q : SpatialNeckSphere => -q) y.1 w1) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) _
          (dIncl (n := 2) y.1 w1) at happ
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at happ
      exact happ
    simp only [TensorLieDeriv.mpullbackTensor0S]
    have hv_eq : v = ![v 0, v 1] := by funext r; fin_cases r <;> rfl
    have hcomp_eq : (fun i : Fin 2 =>
          (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y) (v i)) =
        ![(mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y) (v 0),
          (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y) (v 1)] := by
      funext r; fin_cases r <;> rfl
    change (χ1 (-y.1, y.2) * y.2) *
        gS (-y.1, y.2) (fun i =>
          (mfderiv Sec10CylModel Sec10CylModel Sec10CylinderQuotient.untwisted.act y) (v i)) =
      (χ1 y * y.2) * gS y v
    rw [hcomp_eq, hv_eq, hχ1_ax (-y.1, y.2) y rfl, hgS_apply, hgS_apply]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    obtain ⟨h01, _⟩ := hact_d (v 0)
    obtain ⟨h11, _⟩ := hact_d (v 1)
    rw [h01, h11, inner_neg_neg]
  refine ⟨Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨f1, hSymm, isQuotientInvariantCylField_product f1, hMem, rfl⟩),
    Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨f1, hSymm, hInv_untw, hMem, rfl⟩), ?_⟩
  intro hmem_refl
  let ψ : Sec10Cyl → ℝ := fun y => y.2 * standardCutoffProfile.fn (y.2 / 2)
  have hψ_cont : Continuous ψ :=
    continuous_snd.mul (standardCutoffProfile.smooth.continuous.comp (continuous_snd.div_const 2))
  have hψ_bdd : ∃ C : ℝ, ∀ y : Sec10Cyl, |ψ y| ≤ C := by
    refine ⟨2, fun y => ?_⟩
    by_cases hy : |y.2| ≤ 2
    · rw [abs_mul, abs_of_nonneg (standardCutoffProfile.nonneg _)]
      calc |y.2| * standardCutoffProfile.fn (y.2 / 2) ≤ 2 * 1 :=
            mul_le_mul hy (standardCutoffProfile.le_one _)
              (standardCutoffProfile.nonneg _) (by norm_num)
        _ = 2 := mul_one 2
    · have h0 : standardCutoffProfile.fn (y.2 / 2) = 0 := by
        by_contra hne
        have hlt := standardCutoffProfile.support_in (y.2 / 2) hne
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          div_lt_one (by norm_num : (0 : ℝ) < 2)] at hlt
        exact hy hlt.le
      simp [ψ, h0]
  have hψ_odd : ∀ y : Sec10Cyl, ψ (Sec10CylinderQuotient.reflected.act y) = -ψ y := by
    intro y
    change (-y.2) * standardCutoffProfile.fn ((-y.2) / 2) =
      -(y.2 * standardCutoffProfile.fn (y.2 / 2))
    rw [neg_div, standardCutoffProfile.even]
    ring
  have hzero := earlySeedSobolev_reflected_odd_frame00_pairing_eq_zero ψ hψ_cont hψ_bdd hψ_odd
    ⟨earlySeedToV f1, hmem_refl⟩
  have hA_coe : earlySeedToV f1 =ᵐ[cylinderGaussianMeasure] earlySeedVRep f1 := by
    simp only [earlySeedToV, hMem, ↓reduceDIte]
    exact hMem.coeFn_toLp
  have hI_eq :
      ∫ y : Sec10Cyl, ψ y * ((WithLp.ofLp (earlySeedToV f1 y)).1 (fun _ => 0))
          ∂cylinderGaussianMeasure =
        ∫ y : Sec10Cyl, ψ y * f1 y (fun _ => earlySeedFrame 0 y) ∂cylinderGaussianMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hA_coe] with y hy
    rw [hy]
    rfl
  rw [hI_eq] at hzero
  have hcont_int : Continuous (fun y : Sec10Cyl => ψ y * f1 y (fun _ => earlySeedFrame 0 y)) := by
    have hf1_cont : Continuous (fun y : Sec10Cyl => f1 y (fun _ => earlySeedFrame 0 y)) := by
      rw [continuous_iff_continuousAt]
      intro y
      exact (tensor0SField_eval_smooth_slots_contMDiffAt f1
        (fun _ => earlySeedFrame 0) y).continuousAt
    exact hψ_cont.mul hf1_cont
  have he0_snd : ∀ y : Sec10Cyl, (earlySeedFrame 0 y).2 = 0 := fun y => by
    simpa using earlySeedFrame_snd 0 y
  have hgS_e0 : ∀ y : Sec10Cyl,
      gS y (fun _ => earlySeedFrame 0 y) =
        cylinderModelMetric.inner y (earlySeedFrame 0 y) (earlySeedFrame 0 y) := by
    intro y
    have hfun : (fun _ : Fin 2 => earlySeedFrame 0 y) =
        ![earlySeedFrame 0 y, earlySeedFrame 0 y] := by
      funext r; fin_cases r <;> rfl
    rw [hfun, hgS_apply, cylinderModelMetric_inner_eq, he0_snd y]
    ring
  have hnn_int : ∀ y : Sec10Cyl, 0 ≤ ψ y * f1 y (fun _ => earlySeedFrame 0 y) := by
    intro y
    have hχ_nn : 0 ≤ χ1 y := by
      simp only [χ1, earlySeedStandardCutoff, one_pos, ↓reduceIte]
      exact standardCutoffProfile.nonneg _
    have hfn_nn : 0 ≤ standardCutoffProfile.fn (y.2 / 2) := standardCutoffProfile.nonneg _
    have hmet_nn : 0 ≤ cylinderModelMetric.inner y (earlySeedFrame 0 y) (earlySeedFrame 0 y) := by
      by_cases h0 : earlySeedFrame 0 y = 0
      · rw [h0, cylinderModelMetric_inner_eq]; simp
      · exact (cylinderModelMetric.pos y _ h0).le
    change 0 ≤ (y.2 * standardCutoffProfile.fn (y.2 / 2)) *
      ((χ1 y * y.2) * gS y (fun _ => earlySeedFrame 0 y))
    rw [hgS_e0 y]
    have hrew : (y.2 * standardCutoffProfile.fn (y.2 / 2)) *
        ((χ1 y * y.2) * cylinderModelMetric.inner y (earlySeedFrame 0 y) (earlySeedFrame 0 y)) =
        (y.2 ^ 2) * standardCutoffProfile.fn (y.2 / 2) * χ1 y *
          cylinderModelMetric.inner y (earlySeedFrame 0 y) (earlySeedFrame 0 y) := by ring
    rw [hrew]
    positivity
  have hint_int : Integrable (fun y : Sec10Cyl => ψ y * f1 y (fun _ => earlySeedFrame 0 y))
      cylinderGaussianMeasure := by
    obtain ⟨C, hC⟩ := (isCompact_tube 1).exists_bound_of_continuousOn hcont_int.continuousOn
    refine Integrable.mono' (integrable_const (max 0 C)) hcont_int.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    by_cases hy : |y.2| ≤ 1
    · exact (hC y hy).trans (le_max_right 0 C)
    · have h0 := congrArg (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).1 : EuclideanSpace ℝ (Fin 2 → Fin 4)) (fun _ => 0))
        (hχ1_supp y (lt_of_not_ge hy))
      change f1 y (fun _ => earlySeedFrame 0 y) = 0 at h0
      simp [h0]
  let γ : ℝ → SpatialNeckSphere := fun t =>
    ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin t, Real.cos t, 0], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have hsq : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      simp [Fin.sum_univ_three, hsq]⟩
  let y_test : Sec10Cyl := (γ 0, (1 / 2 : ℝ))
  have hpos_test : 0 < ψ y_test * f1 y_test (fun _ => earlySeedFrame 0 y_test) := by
    have hχ_one : χ1 y_test = 1 :=
      (earlySeedStandardCutoff 2).cutoff_eq_one 1 one_pos y_test (by norm_num [y_test])
    have hfn_one : standardCutoffProfile.fn ((1 / 2 : ℝ) / 2) = 1 :=
      standardCutoffProfile.eq_one_on _ (by norm_num)
    have he0_ne : earlySeedFrame 0 y_test ≠ 0 := by
      intro h0
      have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := by
        refine ContMDiff.codRestrict_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) ?_ _
        refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contMDiff).comp
          ?_
        exact (contDiff_pi.mpr fun k => by
          fin_cases k
          · exact Real.contDiff_sin
          · exact Real.contDiff_cos
          · exact contDiff_const).contMDiff
      let vSph : TangentSpace (𝓡 2) (γ 0) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : ℝ)
      have hdIncl_v : (dIncl (n := 2) (γ 0) vSph) 0 = 1 := by
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (0 : ℝ)
          ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
            (m := ∞)).mdifferentiableAt (by simp))
          (hγ_sm.mdifferentiableAt (by simp))
        let wA : EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            ((fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) ∘ γ) 0 (1 : ℝ)
        let wB : EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) (γ 0)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : ℝ))
        have h1_vec : wA = wB := congrArg (fun L => L (1 : ℝ)) hcomp
        have h1 : wA 0 = wB 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h1_vec
        have h0_eq : wA 0 = 1 := by
          have hproj_comp := mfderiv_comp (I := 𝓘(ℝ, ℝ))
            (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ)
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
              (n := ∞)).contMDiff.mdifferentiableAt (by simp))
            (((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
              (m := ∞)).comp hγ_sm).mdifferentiableAt (by simp))
          have hp1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘
                ((fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) ∘ γ))
              0 (1 : ℝ) =
              mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
                ((γ 0 : SpatialNeckSphere) : EuclideanSpace ℝ (Fin 3)) wA :=
            congrArg (fun L => L (1 : ℝ)) hproj_comp
          have hfun_sin : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘
              ((fun p : SpatialNeckSphere => (p : EuclideanSpace ℝ (Fin 3))) ∘ γ) = Real.sin := by
            funext t; simp [γ]
          rw [hfun_sin] at hp1
          have hsin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.sin 0 (1 : ℝ) = 1 := by
            rw [mfderiv_eq_fderiv, (Real.hasDerivAt_sin 0).hasFDerivAt.fderiv]
            simp; rfl
          have hproj_eq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
              ((γ 0 : SpatialNeckSphere) : EuclideanSpace ℝ (Fin 3)) wA = wA 0 := by
            rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
          exact hproj_eq.symm.trans (hp1.symm.trans hsin)
        exact h1.symm.trans h0_eq
      have hinner_val : cylinderModelMetric.inner y_test (earlySeedFrame 0 y_test)
          (vSph, (0 : ℝ)) = Real.sqrt 2 := by
        rw [earlySeedFrame_inner_lt_three 0 (by decide) y_test]
        change Real.sqrt 2 * (dIncl (n := 2) (γ 0) vSph) 0 = Real.sqrt 2
        rw [hdIncl_v, mul_one]
      rw [h0, cylinderModelMetric_inner_eq] at hinner_val
      simp only [Prod.fst_zero, map_zero, inner_zero_left, mul_zero, Prod.snd_zero,
        add_zero] at hinner_val
      have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hmet_pos : 0 < cylinderModelMetric.inner y_test (earlySeedFrame 0 y_test)
        (earlySeedFrame 0 y_test) := cylinderModelMetric.pos y_test _ he0_ne
    change 0 < ((1 / 2 : ℝ) * standardCutoffProfile.fn ((1 / 2 : ℝ) / 2)) *
      ((χ1 y_test * (1 / 2 : ℝ)) * gS y_test (fun _ => earlySeedFrame 0 y_test))
    rw [hgS_e0 y_test, hχ_one, hfn_one]
    positivity
  let _ : cylinderGaussianMeasure.IsOpenPosMeasure := cylinderGaussianMeasure_isOpenPos
  have hint_pos := MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hcont_int hint_int
    hnn_int (ne_of_gt hpos_test)
  linarith

/-- Caller-level consumer regression (`s35`): invokes
`propProperEarlySeedLinearUniform_sobolev_l2_bound_consumer` to verify that the genuine
`EarlySeedSobolevV q`-valued `MemLp` membership and Bochner `L²([j, j+1]; V)` estimate of
`paper/generic-type-i.tex:13320` follow directly from `PropProperEarlySeedLinearUniformStatement`
without any auxiliary `hGeom` hypothesis. -/
theorem sec13_uniform_consumer_sobolev_l2_bound_no_hGeom
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    (hUnif : PropProperEarlySeedLinearUniformStatement (M := M)) :
    letI : IsManifold I3 1 M :=
      IsManifold.of_le (I := I3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∃ (rfacMin pMin : ℕ → ℝ) (kMin : ℕ → ℕ),
      (∀ m0 : ℕ, 2 ≤ m0 → 1 < rfacMin m0 ∧ 2 < pMin m0 ∧ 4 ≤ kMin m0) ∧
      ∀ (T : ℝ) (hT : 0 < T) (q : Sec10CylinderQuotient)
        (Kfam : Set (DifferentialGeometry.SpaceOfMetrics.Met I3 M)),
        IsCompact Kfam →
        (∀ g ∈ Kfam, ENNReal.ofReal T ≤ maximalTime (I := I3) (M := M) g.toMetric) →
        ∀ (J rfac p0 c0 : ℝ) (m0 k0 : ℕ),
          0 < J → Real.exp (-J) ≤ T → 2 ≤ m0 → rfacMin m0 ≤ rfac →
            pMin m0 ≤ p0 → 0 ≤ c0 → kMin m0 ≤ k0 →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
              (K : M → ℝ → M → ℝ → ℝ)
              (z : TerminalKernel (S := S) (K := K))
              (Ccharts : EarlySeedCharts (S := S)),
              IsSolutionOn (I := I3) S →
              (⟨S.base.metric 0⟩ : DifferentialGeometry.SpaceOfMetrics.Met I3 M) ∈ Kfam →
              IsClosedRicciFlowHeatKernel (S := S) (K := K) →
              IsFastEndpoint (S := S) (K := K) z →
              HasUniformReferenceChartBounds (T := T) (hT := hT) z q Ccharts
                J rfac (m0 : ℝ) p0 c0 k0 →
              ∀ (j : ℤ), J ≤ (j : ℝ) →
                ∀ {v : InitialTensor M}, c0NormAt (S.base.metric 0) v < ⊤ →
                  ∀ (W : LinRicDeTurckSolution (S := S) v),
                    let u := earlySeedSobolevTrajectory (S := S) q Ccharts W
                    let μJ := volume.restrict (Set.Icc (j : ℝ) ((j : ℝ) + 1))
                    let B := ENNReal.ofReal (C * Real.exp (earlyLambda q * (j : ℝ))) *
                      c0NormAt (S.base.metric 0) v
                    MemLp u 2 μJ ∧
                    eLpNorm u 2 μJ ≤ B ∧
                    IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) ∧
                    ENNReal.ofReal
                      (Real.sqrt (∫ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ ^ 2)) ≤ B :=
  propProperEarlySeedLinearUniform_sobolev_l2_bound_consumer (M := M) hUnif

/-- **`s37` local spacetime smoothness consumer regression (zero `Sec13ResponseLimits`):**
directly from `PropCoherentGrowingChartsStatement` (Section 10, `paper:9517`),
`earlySeedChartsOfCoherent` supplies an `EarlySeedChartCertificate` carrying
`SmoothChartFamilyOn` on an open neighborhood `U` of the certified late tube
`{p | G.charts_smooth_onset ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ G.charts.m0)}` for the exact same chart
family and onset, with **no** `Sec13ResponseLimits` hypothesis. -/
theorem earlySeedChartsOfCoherent_local_smooth_no_response_limits
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (hCoh : PropCoherentGrowingChartsStatement (S := S) (K := K) z)
    (hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hDens : HasSmoothDensity (S := S) (K := K) z)
    (hz : IsFastEndpoint (S := S) (K := K) z) :
    let G := earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK hDens hz
    ∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
      {p : ℝ × Sec10Cyl | G.charts_smooth_onset ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ G.charts.m0)} ⊆ U ∧
      SmoothChartFamilyOn G.charts.chart U :=
  (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK hDens hz).charts_local_smooth_on

end GenericTypeI.Sec13StmtRegressions
