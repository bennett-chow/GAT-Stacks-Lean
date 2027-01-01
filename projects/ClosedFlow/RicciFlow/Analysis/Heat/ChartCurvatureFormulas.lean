/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundConjugateLocal
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricChildren
import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! # Chart curvature formulas

The curvature of a metric in a local parametrization `Φ : ℝ^d → M` (`d = dim M`) is a fixed
smooth function of the coordinate `2`-jet `(G, ∂G, ∂²G)` of `G = Φ^* h`.

## Main results

* `toMatJet`: the continuous linear identification of a `2`-jet of bilinear forms
  (`MetricJet2 d`) with the matrix jet of the pinned foundation (`MatJet`), through the Gram
  matrix in `chartModelBasis`; `jet2_coefficientGram_eq` computes the matrix jet of
  `coefficientGram P` from the `2`-jet of `P`.
* `scalarJetFormula`, `ricciJetFormula`: the classical polynomial expressions in `G⁻¹`, `∂G`,
  `∂²G` (the pinned `jetRicci`), smooth on the open set `jetDomain d = {det G ≠ 0}`, which
  contains every jet with `G` positive definite.
* `ricciTensor_bilinearComp_eq_ricciJetFormula`: for `Φ` smooth with injective differential
  on an open set, `Φ^* Ric_h = ricciJetFormula (j²_z Φ^* h)` (the shared coordinate formula).
* `chartScalarJetFormulaOn`: the add-only sibling `ChartScalarJetFormulaOnStatement E` (the
  same formula for `Φ` smooth and immersive on an open neighbourhood), proved; and
  `chartScalarUniformlySmoothLocal`: `ChartScalarUniformlySmoothLocalStatement E`, proved, by
  the proof of `chartScalarUniformlySmoothLocal_of_jetFormula` with the sibling.
* `chartScalarJetFormula_of_taylor`: `ChartScalarJetFormulaStatement E`, over the Taylor
  replacement child `ChartTaylorReplacementStatement E`. The frozen statement assumes `Φ`
  only `C^∞` *at* `z` (Mathlib's pointwise `ContMDiffAt ∞`, which gives `C^k` on a
  `k`-dependent neighbourhood only), while the naturality of the scalar curvature in the
  pinned foundation needs a local diffeomorphism. The child replaces `Φ` by a map smooth
  near `z` with the same `2`-jet of pulled back coefficients at `z`.
* `hamiltonChartMetricTensor_of_children`: `HamiltonChartMetricTensorStatement E` over the
  spatial Hamilton estimate `HamiltonChartSpatialStatement E` and the calculus child
  `CoordinateFlowJointBoundStatement`, with the coordinate Ricci flow equation
  `∂_σ g_{ab} = -2 Ric_{ab}(j²_z g)` proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Bamler.Structure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE

namespace RicciFlow.Analysis.Heat.ChartCurvature

/-! ## Matrix jets of bilinear-form jets -/

section Jet

/-- The normed group structure of bilinear forms on `ℝ^d`, recorded once (a direct search is
slow under this file's imports). -/
scoped instance instNormedAddCommGroupBil (d : ℕ) : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := inferInstance

/-- The normed space structure of bilinear forms on `ℝ^d`, recorded once. -/
scoped instance instNormedSpaceBil (d : ℕ) : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := inferInstance

/-- The normed group structure of `MetricJet2 d`, recorded once (a direct search is slow here). -/
scoped instance instNormedAddCommGroupMetricJet2 (d : ℕ) : NormedAddCommGroup (MetricJet2 d) :=
  inferInstance

/-- The normed space structure of `MetricJet2 d`, recorded once. -/
scoped instance instNormedSpaceMetricJet2 (d : ℕ) : NormedSpace ℝ (MetricJet2 d) := inferInstance

variable (d : ℕ)

/-- The Gram matrix, as a continuous linear map. -/
def gramL0 : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ) :=
  coefficientGramCLM (EuclideanSpace ℝ (Fin d))

/-- The Gram matrix on first-order jets. -/
def gramL1 : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ)) :=
  ContinuousLinearMap.compL ℝ _ _ _ (gramL0 d)

/-- The Gram matrix on second-order jets. -/
def gramL2 : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ)) :=
  ContinuousLinearMap.compL ℝ _ _ _ (gramL1 d)

/-- The Gram-matrix jet of a `2`-jet of bilinear forms on `ℝ^d`, in `chartModelBasis`, as a
continuous linear map. -/
def toMatJetL : MetricJet2 d →L[ℝ]
    MatJet (EuclideanSpace ℝ (Fin d)) (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
  (gramL0 d).prodMap ((gramL1 d).prodMap (gramL2 d))

/-- The Gram-matrix jet of a `2`-jet of bilinear forms on `ℝ^d`, in `chartModelBasis`. -/
def toMatJet (p : MetricJet2 d) :
    MatJet (EuclideanSpace ℝ (Fin d)) (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
  toMatJetL d p

theorem toMatJet_def (p : MetricJet2 d) :
    toMatJet d p = (gramL0 d p.1, gramL1 d p.2.1, gramL2 d p.2.2) := rfl

theorem contDiff_toMatJet : ContDiff ℝ ∞ (toMatJet d) := (toMatJetL d).contDiff

/-- The open set of jets with nondegenerate Gram matrix. -/
def jetDomain : Set (MetricJet2 d) := {p | (Matrix.of (toMatJet d p).1).det ≠ 0}

theorem isOpen_jetDomain : IsOpen (jetDomain d) := by
  have hc : Continuous fun p : MetricJet2 d => (Matrix.of (toMatJet d p).1).det :=
    Continuous.matrix_det (continuous_fst.comp (contDiff_toMatJet d).continuous)
  exact isOpen_ne_fun hc continuous_const

variable {d}

/-- Positive definite jets lie in `jetDomain d`. -/
theorem mem_jetDomain_of_pos {p : MetricJet2 d} (hp : ∀ v, v ≠ 0 → 0 < p.1 v v) :
    p ∈ jetDomain d :=
  ChartScalar.det_coefficientGram_ne_zero' (b := fun _ => p.1) (w := 0) hp

/-- The matrix jet of `coefficientGram P` is `toMatJet` of the `2`-jet of `P`. -/
theorem jet2_coefficientGram_eq {P : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {z : EuclideanSpace ℝ (Fin d)} (hP : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ P y)
    (hP2 : DifferentiableAt ℝ (fderiv ℝ P) z) :
    jet2 (coefficientGram P) z = toMatJet d (jet2 P z) := by
  have h1 : ∀ y, DifferentiableAt ℝ P y →
      fderiv ℝ (coefficientGram P) y = gramL1 d (fderiv ℝ P y) :=
    fun y hy => ((gramL0 d).hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hev : (fun y => fderiv ℝ (coefficientGram P) y) =ᶠ[𝓝 z]
      fun y => gramL1 d (fderiv ℝ P y) :=
    hP.mono fun y hy => h1 y hy
  refine Prod.ext rfl (Prod.ext (h1 z hP.self_of_nhds) ?_)
  change fderiv ℝ (fun y => fderiv ℝ (coefficientGram P) y) z = _
  rw [hev.fderiv_eq]
  exact ((gramL1 d).hasFDerivAt.comp z hP2.hasFDerivAt).fderiv

variable (d)

/-- The scalar curvature as a function of a `2`-jet of bilinear forms. -/
def scalarJetFormula (p : MetricJet2 d) : ℝ :=
  ChartScalar.scalarJet (EuclideanSpace ℝ (Fin d)) (toMatJet d p)

theorem contDiffOn_scalarJetFormula : ContDiffOn ℝ ∞ (scalarJetFormula d) (jetDomain d) :=
  fun p hp => ((ChartScalar.contDiffAt_scalarJet hp).comp p
    (contDiff_toMatJet d).contDiffAt).contDiffWithinAt

/-- The dual basis of `chartModelBasis` on `ℝ^d`, as continuous linear functionals. -/
def basisDual (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((chartModelBasis (EuclideanSpace ℝ (Fin d))).coord i)

/-- The Ricci tensor as a function of a `2`-jet of bilinear forms: the bilinear form whose
matrix in `chartModelBasis` is the pinned `jetRicci`. -/
def ricciJetFormula (p : MetricJet2 d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i, ∑ k, jetRicci (chartModelBasis (EuclideanSpace ℝ (Fin d))) (toMatJet d p) i k •
    (basisDual d i).smulRight (basisDual d k)

theorem contDiffOn_ricciJetFormula : ContDiffOn ℝ ∞ (ricciJetFormula d) (jetDomain d) := by
  intro p hp
  unfold ricciJetFormula
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
    ((contDiffAt_jetRicci _ hp i k).comp p (contDiff_toMatJet d).contDiffAt).smul
      contDiffAt_const).contDiffWithinAt

variable {d}

theorem ricciJetFormula_apply (p : MetricJet2 d) (v w : EuclideanSpace ℝ (Fin d)) :
    ricciJetFormula d p v w =
      ∑ i, ∑ k, jetRicci (chartModelBasis (EuclideanSpace ℝ (Fin d))) (toMatJet d p) i k *
        ((chartModelBasis (EuclideanSpace ℝ (Fin d))).repr v i *
          (chartModelBasis (EuclideanSpace ℝ (Fin d))).repr w k) := by
  simp [ricciJetFormula, basisDual]

/-- A bilinear form on `ℝ^d` in the coordinates of `chartModelBasis`. -/
theorem bilin_apply_eq_sum_repr
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    B v w = ∑ i, ∑ k, (chartModelBasis (EuclideanSpace ℝ (Fin d))).repr v i *
      (chartModelBasis (EuclideanSpace ℝ (Fin d))).repr w k *
        B (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) k) := by
  set b := chartModelBasis (EuclideanSpace ℝ (Fin d))
  have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have hw : w = ∑ k, b.repr w k • b k := (b.sum_repr w).symm
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Jet

/-! ## Statement 1: the scalar curvature as a function of the coordinate jet -/

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (Taylor replacement).** A map `Φ : ℝ^d → M` that is `C^∞` at `z` (pointwise, in
Mathlib's sense) with injective differential at `z` can be replaced by a map `Ψ` that is
smooth with injective differential on an open neighbourhood `U` of `z`, with `Ψ z = Φ z` and
the same `2`-jet at `z` of the pulled back metric coefficients.

True: take a chart `φ` of `M` at `Φ z`, let `f = φ ∘ Φ` (which is `C³` near `z`), let `T` be
the Taylor polynomial of order `3` of `f` at `z`, and put `Ψ = φ⁻¹ ∘ T` near `z`. `T` is
smooth with `D^k T(z) = D^k f(z)` for `k ≤ 3`; in the chart,
`Φ^* h (w) = H(f w)(Df(w) ·, Df(w) ·)` with `H` the smooth chart coefficients of `h`, so by the
chain rule the value, first and second derivative of `Φ^* h` at `z` depend only on
`f z, Df z, D²f z, D³f z`, and agree for `Ψ`. `DT(z) = Df(z)` is injective, and injective
linear maps form an open set, so `DT` is injective near `z`. Refutation check: no dimension
hypothesis is needed; `h` enters only through the jet. -/
def ChartTaylorReplacementStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (d : ℕ)
    (Φ : EuclideanSpace ℝ (Fin d) → M) (z : EuclideanSpace ℝ (Fin d)),
    ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Φ z → Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z) →
    ∃ (Ψ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U ∧ z ∈ U ∧ ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Ψ U ∧
      (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ y)) ∧ Ψ z = Φ z ∧
      jet2 (pullbackMetricCoefficients h Ψ) z = jet2 (pullbackMetricCoefficients h Φ) z

/-- **Sibling (the scalar jet formula on a neighbourhood).** The conclusion of
`ChartScalarJetFormulaStatement E`, for `Φ` smooth with injective differential on an open set
`U` and every `z ∈ U` (instead of `C^∞` and immersive at the single point `z`). This is the
form in which the consumer `chartScalarUniformlySmoothLocal_of_jetFormula` uses the formula. -/
def ChartScalarJetFormulaOnStatement : Prop :=
  ∀ d : ℕ, d = Module.finrank ℝ E → ∃ (F : MetricJet2 d → ℝ) (S : Set (MetricJet2 d)),
    IsOpen S ∧ ContDiffOn ℝ ∞ F S ∧ (∀ p : MetricJet2 d, (∀ v, v ≠ 0 → 0 < p.1 v v) → p ∈ S) ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (Φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d))), IsOpen U →
      ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U →
      (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y)) → ∀ z ∈ U,
      metricScalarAt h (Φ z) = F (pullbackMetricCoefficients h Φ z,
        fderiv ℝ (pullbackMetricCoefficients h Φ) z,
        fderiv ℝ (fderiv ℝ (pullbackMetricCoefficients h Φ)) z)

/-- **The scalar jet formula on a neighbourhood**, proved, with `F = scalarJetFormula d` (the
trace `G^{ij} R_{ij}` of the pinned jet Ricci expression) and `S = jetDomain d`. -/
theorem chartScalarJetFormulaOn : ChartScalarJetFormulaOnStatement.{u} E := by
  intro d hd
  refine ⟨scalarJetFormula d, jetDomain d, isOpen_jetDomain d, contDiffOn_scalarJetFormula d,
    fun p hp => mem_jetDomain_of_pos hp, ?_⟩
  intro M _ _ _ _ h Φ U hU hΦ hinj z hzU
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hP := contDiffOn_pullback_metric_coefficients h hU hΦ
  have hPz := hP.contDiffAt (hU.mem_nhds hzU)
  have hdiff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (pullbackMetricCoefficients h Φ) y :=
    Filter.eventually_of_mem (hU.mem_nhds hzU) fun y hy =>
      (hP.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (pullbackMetricCoefficients h Φ)) z :=
    (hPz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [ChartScalar.metricScalarAt_eq_scalarJet h hU hΦ hinj hdim hzU,
    jet2_coefficientGram_eq hdiff hdiff2]
  rfl

/-- **The scalar curvature is a smooth function of the coordinate `2`-jet**
(`ChartScalarJetFormulaStatement E`), over the Taylor replacement child: replace `Φ` by the
map `Ψ` of the child and apply `chartScalarJetFormulaOn`. -/
theorem chartScalarJetFormula_of_taylor (hT : ChartTaylorReplacementStatement.{u} E) :
    ChartScalarJetFormulaStatement.{u} E := by
  intro d hd
  obtain ⟨F, S, hS, hFS, hpos, hformula⟩ := chartScalarJetFormulaOn.{u} E d hd
  refine ⟨F, S, hS, hFS, hpos, ?_⟩
  intro M _ _ _ _ _ h Φ z hΦ hinj
  obtain ⟨Ψ, U, hU, hzU, hΨ, hΨinj, hΨz, hjet⟩ := hT M h d Φ z hΦ hinj
  rw [← hΨz, hformula M h Ψ U hU hΨ hΨinj z hzU]
  exact congrArg F hjet


open EventuallyUniformlySmoothOnVec in
/-- **Scalar curvature through the charts, on relatively compact subsets**, proved: the proof
of `chartScalarUniformlySmoothLocal_of_jetFormula` with the neighbourhood formula
`chartScalarJetFormulaOn` in place of `ChartScalarJetFormulaStatement E` (the charts are smooth
on the open `U` and immersive on `K ⊇ U'`). -/
theorem chartScalarUniformlySmoothLocal : ChartScalarUniformlySmoothLocalStatement.{u} E := by
  intro M _ _ _ _ _ g s η d Φ U U' K hd hU hη hU' hK hU'K hKU hΦ hG hell
  obtain ⟨F, S, hS, hFS, hposS, hformula⟩ := chartScalarJetFormulaOn.{u} E d hd
  have hWo : IsOpen (Ioo (-η) η ×ˢ U) := isOpen_Ioo.prod hU
  have hW'o : IsOpen (Ioo (-η) η ×ˢ U') := isOpen_Ioo.prod hU'
  have hW'W : Ioo (-η) η ×ˢ U' ⊆ Ioo (-η) η ×ˢ U := prod_mono subset_rfl (hU'K.trans hKU)
  have hΩo : IsOpen (Ioo (-η) η ×ˢ (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))))) := isOpen_Ioo.prod (hU.prod isOpen_univ)
  -- the coefficient family `P i (σ, z) = Φᵢ^* gᵢ(sᵢ + σ)` at `z`
  let P : ℕ → ℝ × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i q => pullbackMetricCoefficients (g i (s i + q.1)) (Φ i) q.2
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  have hc : ∀ a c : Fin d, EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U)
      (fun i => chartMetricFamily (g i) (s i) (Φ i) ∘
        fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1, q.2, b a, b c)) := by
    intro a c
    have hι : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1, q.2, b a, b c) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    refine comp hWo hΩo hG (const hWo hι.contDiffOn)
      (Eventually.of_forall fun _ q hq => ⟨hq.1, hq.2, mem_univ _⟩) fun Q hQ hQW => ?_
    refine ⟨_, hQ.image hι.continuous, ?_, Eventually.of_forall fun _ x hx =>
      mem_image_of_mem _ hx⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hQW hq).1, (hQW hq).2, mem_univ _⟩
  have hsum := sum hWo Finset.univ fun a _ => sum hWo Finset.univ fun c _ =>
    clm_comp hWo (ContinuousLinearMap.toSpanSingleton ℝ
      ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) (hc a c)
  have hP : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) P := by
    convert hsum using 1
    funext i q
    simp only [Finset.sum_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    exact bilin_eq_sum_basisFun (P i q)
  -- the spatial jet `J i (σ, z) = (P, ∂_z P, ∂_z² P)`
  let D1 := fun i q => (fderiv ℝ (P i) q).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hD1 : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) D1 := partialSnd hWo hP
  let D2 := fun i q => (fderiv ℝ (D1 i) q).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hD2 : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) D2 := partialSnd hWo hD1
  let J : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → MetricJet2 d := fun i q => (P i q, D1 i q, D2 i q)
  have hJ : EventuallyUniformlySmoothOnVec (Ioo (-η) η ×ˢ U) J :=
    prodMk hWo hP (prodMk hWo hD1 hD2)
  -- eventually `Φᵢ` is an immersion on `K`
  obtain ⟨lam0, hlam0, hev0⟩ := hell ({0} ×ˢ K) (isCompact_singleton.prod hK) (by
    rintro ⟨σ, z⟩ ⟨hσ, hz⟩
    rw [mem_singleton_iff] at hσ
    subst hσ
    exact ⟨⟨neg_lt_zero.mpr hη, hη⟩, hKU hz⟩)
  have himm : ∀ᶠ i in atTop, ∀ z ∈ K,
      Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z) := by
    filter_upwards [hev0] with i hi z hz
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hi (0, z) ⟨rfl, hz⟩ v
    simp only [chartMetricFamily, hv, map_zero] at h1
    by_contra hv0
    exact (not_le.mpr (mul_pos hlam0 (pow_pos (norm_pos_iff.mpr hv0) 2))) h1
  have hmap : ∀ᶠ i in atTop, MapsTo (J i) (Ioo (-η) η ×ˢ U') S := by
    filter_upwards [himm] with i hi q hq
    exact hposS _ fun v hv =>
      pullbackMetricCoefficients_pos (g i (s i + q.1)) (hi q.2 (hU'K hq.2)) hv
  have hrange : ∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U' → ∃ Kj, IsCompact Kj ∧ Kj ⊆ S ∧
      ∀ᶠ i in atTop, ∀ x ∈ Q, J i x ∈ Kj := by
    intro Q hQ hQW
    obtain ⟨C, hC⟩ := hJ.2 Q hQ (hQW.trans hW'W) 0
    have : ProperSpace (MetricJet2 d) := properSpace_metricJet2 d
    obtain ⟨lam, hlam, hev⟩ := hell Q hQ (hQW.trans hW'W)
    have hcl : IsClosed {p : MetricJet2 d | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const
        ((continuous_fst.clm_apply continuous_const).clm_apply continuous_const)
    refine ⟨Metric.closedBall 0 C ∩ {p | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v},
      (isCompact_closedBall 0 C).inter_right hcl, fun p hp => hposS p fun v hv =>
        lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv) 2)) (hp.2 v), ?_⟩
    filter_upwards [hC, hev] with i hCi hevi x hx
    have hx0 := hCi x hx
    rw [norm_iteratedFDeriv_zero] at hx0
    exact ⟨mem_closedBall_zero_iff.mpr hx0, fun v => hevi x hx v⟩
  have hcomp := comp hW'o hS (const hS hFS) (hJ.mono hW'W) hmap hrange
  -- the scalar curvature is `F ∘ J i` on the window over `U'`
  refine congr hW'o hcomp ?_
  filter_upwards [hΦ, himm, hP.1, hD1.1] with i hΦi himmi hPi hD1i q hq
  have hqW := hW'W hq
  have hzU : q.2 ∈ U := hqW.2
  have hdiff : ∀ q' ∈ Ioo (-η) η ×ˢ U, DifferentiableAt ℝ (P i) q' := fun q' hq' =>
    (hPi.contDiffAt (hWo.mem_nhds hq')).differentiableAt (by simp)
  have h1 : fderiv ℝ (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i)) q.2 = D1 i q :=
    fderiv_slice (P := P i) (σ := q.1) (z := q.2) (hdiff q hqW)
  have hnear : ∀ᶠ z' in 𝓝 q.2, (q.1, z') ∈ Ioo (-η) η ×ˢ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hWo.mem_nhds hqW)
  have hev1 : fderiv ℝ (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i)) =ᶠ[𝓝 q.2]
      fun z' => D1 i (q.1, z') := by
    filter_upwards [hnear] with z' hz'
    exact fderiv_slice (P := P i) (σ := q.1) (z := z') (hdiff _ hz')
  have h2 : fderiv ℝ (fderiv ℝ (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i))) q.2 =
      D2 i q := by
    rw [hev1.fderiv_eq]
    exact fderiv_slice (P := D1 i) (σ := q.1) (z := q.2)
      ((hD1i.contDiffAt (hWo.mem_nhds hqW)).differentiableAt (by simp))
  change metricScalarAt (g i (s i + q.1)) (Φ i q.2) = F (J i q)
  rw [hformula (M i) (g i (s i + q.1)) (Φ i) U' hU' (hΦi.mono (hU'K.trans hKU))
    (fun y hy => himmi y (hU'K hy)) q.2 hq.2, h1, h2]


/-! ## The coordinate Ricci tensor and the coordinate Ricci flow equation -/

section Ricci

open DifferentialGeometry.Geometry.Connection (chartLeviCivitaGoodSet
  chartLeviCivitaGoodSet_eq_extChartAt_source ricciTensor_chartBasisVec_alpha_eq)

variable {E}

/-- **The Ricci tensor in a local parametrization.** If `ψ : ℝ^d → M` is smooth with injective
differential on an open set `U` and `d = dim M`, then at `y₀ ∈ U`,
`Ric_g(dψ v, dψ w) = ricciJetFormula (j²_{y₀} ψ^* g) v w`. -/
theorem ricciTensor_pull_eq_ricciJetFormula {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → M}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hψ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y))
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ U) (v w : EuclideanSpace ℝ (Fin d)) :
    ricciTensor g (ψ y₀) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ v) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ w) =
      ricciJetFormula d (jet2 (pullbackMetricCoefficients g ψ) y₀) v w := by
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU⟩
  let Ψ : W → M := fun x => ψ x
  have hΨ : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    hψ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (u : EuclideanSpace ℝ (Fin d)) :
      mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ x u = mfderiv (𝓡 d) 𝓘(ℝ, E) ψ x u := by
    have hψx : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ (x : EuclideanSpace ℝ (Fin d)) :=
      ((hψ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡 d) (𝓡 d) (Subtype.val : W → EuclideanSpace ℝ (Fin d)) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hψx hval
    change mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ Subtype.val) x u = _
    rw [h]
    change mfderiv (𝓡 d) 𝓘(ℝ, E) ψ x (mfderiv (𝓡 d) (𝓡 d) Subtype.val x u) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 d) W x u]
  have hloc : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x u u' huu => hinj x x.2 ((hdΨ x u).symm.trans (huu.trans (hdΨ x u')))) hdim
  let h := DifferentialGeometry.localPullMetric g Ψ hloc
  let p : W := ⟨y₀, hy₀⟩
  have h1 : ricciTensor h p v w = ricciTensor g (ψ y₀) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ v)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ w) := by
    rw [ricciTensor_localPull g Ψ hloc p v w, hdΨ, hdΨ]
  have hpe : extChartAt (𝓡 d) p p = y₀ := rfl
  have hgram (z : W) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      chartGramMatrix h p z l m = pullbackMetricCoefficients g ψ (z : EuclideanSpace ℝ (Fin d))
        (chartModelBasis _ l) (chartModelBasis _ m) := by
    rw [chartGramMatrix_apply, ChartScalar.chartBasisVecFiber_opens_model' W p z l,
      ChartScalar.chartBasisVecFiber_opens_model' W p z m]
    refine (DifferentialGeometry.localPullMetric_inner g Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hev : chartGramPi h p =ᶠ[𝓝 y₀] coefficientGram (pullbackMetricCoefficients g ψ) := by
    have ht := extChartAt_target_mem_nhds (I := 𝓡 d) p
    rw [hpe] at ht
    filter_upwards [ht] with y hy
    funext l m
    rw [chartGramPi_apply, DifferentialGeometry.Geometry.Operator.chartGramOnE_def, hgram,
      ChartScalar.extChartAt_opens_model_symm' W p hy, coefficientGram_apply]
  have hP := contDiffOn_pullback_metric_coefficients g hU hψ
  have hdiff : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ (pullbackMetricCoefficients g ψ) y :=
    Filter.eventually_of_mem (hU.mem_nhds hy₀) fun y hy =>
      (hP.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (pullbackMetricCoefficients g ψ)) y₀ :=
    ((hP.contDiffAt (hU.mem_nhds hy₀)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)
  have hgood : p ∈ chartLeviCivitaGoodSet (I := 𝓡 d) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := 𝓡 d) p]
    exact mem_extChartAt_source p
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ricciTensor h p
  have hentry : ∀ i k, B (chartModelBasis _ i) (chartModelBasis _ k) =
      jetRicci (chartModelBasis (EuclideanSpace ℝ (Fin d)))
        (toMatJet d (jet2 (pullbackMetricCoefficients g ψ) y₀)) i k := by
    intro i k
    have h2 := ricciTensor_chartBasisVec_alpha_eq h p i k hgood
    rw [ChartScalar.chartBasisVecFiber_opens_model' W p p i,
      ChartScalar.chartBasisVecFiber_opens_model' W p p k,
      ChartScalar.ricci_eq_jet' h p (mem_extChartAt_target p) i k, hpe,
      jet2_congr_of_eventuallyEq hev, jet2_coefficientGram_eq hdiff hdiff2] at h2
    exact h2
  rw [← h1]
  change B v w = _
  rw [bilin_apply_eq_sum_repr B v w, ricciJetFormula_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hentry]
  ring

/-- **The Ricci flow equation in a local parametrization.** Along a Ricci flow, at an interior
time `s + σ` and a point `z` of an open set on which `Φ` is smooth and immersive
(`d = dim M`), `∂_σ (Φ^* g(s + σ))_z = -2 ricciJetFormula (j²_z Φ^* g(s + σ))`. -/
theorem hasDerivAt_chartMetricTensorFamily {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (s : ℝ) {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → M} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y))
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E)
    {σ : ℝ} (hσ : J ∈ 𝓝 (s + σ)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    HasDerivAt (fun τ => chartMetricTensorFamily g s Φ (τ, z))
      ((-2 : ℝ) • ricciJetFormula d
        (jet2 (fun z' => chartMetricTensorFamily g s Φ (σ, z')) z)) σ := by
  have hslice : (fun z' => chartMetricTensorFamily g s Φ (σ, z')) =
      pullbackMetricCoefficients (g (s + σ)) Φ := rfl
  have key : ∀ v w, HasDerivAt (fun τ => chartMetricTensorFamily g s Φ (τ, z) v w)
      ((-2 : ℝ) * ricciJetFormula d
        (jet2 (fun z' => chartMetricTensorFamily g s Φ (σ, z')) z) v w) σ := by
    intro v w
    have h1 := ((hg.equation (s + σ) (mem_of_mem_nhds hσ) (Φ z)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z v) (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z w)).hasDerivAt hσ).comp_const_add
        s σ
    rw [ricciTensor_pull_eq_ricciJetFormula (g (s + σ)) hU hΦ hinj hdim hz v w, ← hslice] at h1
    exact h1
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hfun : (fun τ => chartMetricTensorFamily g s Φ (τ, z)) = fun τ => ∑ a, ∑ c,
      chartMetricTensorFamily g s Φ (τ, z) (b a) (b c) •
        (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    funext fun τ => bilin_eq_sum_basisFun _
  rw [hfun, bilin_eq_sum_basisFun ((-2 : ℝ) • ricciJetFormula d
    (jet2 (fun z' => chartMetricTensorFamily g s Φ (σ, z')) z))]
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun c _ => ?_
  refine ((key (b a) (b c)).smul_const _).congr_deriv ?_
  simp [b]

end Ricci

/-! ## Statement 2: Hamilton's lemma for the chart metric tensor family -/

/-- **Child (calculus: time derivatives from the coordinate flow equation).** Let `G i` be
smooth families of bilinear forms on an open `W ⊆ ℝ × ℝ^d`, uniformly elliptic on `W`, with
`∂_σ G i = R (j²_z G i)` on `W` for a fixed `R` smooth on an open set `S` of `2`-jets
containing the positive definite ones. If every spatial derivative `∂_z^k G i` is eventually
bounded on every compact `Q ⊆ W`, so is every joint derivative.

True: on `W`, `∂_σ^j G = R_j(∂_z^{≤ 2j} G)` for smooth `R_j` (induction, the chain rule and
`∂_σ ∂_z = ∂_z ∂_σ`), so `∂_σ^j ∂_z^α G (q)` is a universal polynomial in `∂_z^{≤ 2j + |α|} G (q)`
and the derivatives of `R` at `j²_z G (q)`. On a compact `Q` the jets `j²_z G i (q)` stay
eventually in the compact set `{‖p‖ ≤ C, p.1 ≥ λ}` of positive definite jets, inside `S`,
where the derivatives of `R` are bounded; the joint `iteratedFDeriv` is bounded by the
partial derivatives (finite dimension). Source: the reduction of time derivatives to spatial
ones in Hamilton, Amer. J. Math. 117 (1995), proof of Lemma 2.4. -/
def CoordinateFlowJointBoundStatement : Prop :=
  ∀ (d : ℕ) (R : MetricJet2 d →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (S : Set (MetricJet2 d)), IsOpen S → ContDiffOn ℝ ∞ R S →
    (∀ p : MetricJet2 d, (∀ v, v ≠ 0 → 0 < p.1 v v) → p ∈ S) →
    ∀ (G : ℕ → ℝ × EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (W : Set (ℝ × EuclideanSpace ℝ (Fin d))), IsOpen W →
    (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (G i) W) →
    (∀ᶠ i in atTop, ∀ q ∈ W, HasDerivAt (fun τ => G i (τ, q.2))
      (R (jet2 (fun z => G i (q.1, z)) q.2)) q.1) →
    (∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ q ∈ W, ∀ v, lam * ‖v‖ ^ 2 ≤ G i q v v) →
    (∀ Q, IsCompact Q → Q ⊆ W → ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ k (fun z => G i (q.1, z)) q.2‖ ≤ C) →
    EventuallyUniformlySmoothOnVec W G

/-- **Child (Hamilton's spatial estimate).** Same setting and hypotheses as
`HamiltonChartMetricTensorStatement`. Conclusion: every *spatial* derivative
`∂_z^k g_{ab}(σ, z)` of the chart metric tensor family is eventually bounded on every compact
subset of `(-ρ², ρ²) × U`.

Source: Hamilton, A compactness property for solutions of the Ricci flow, Amer. J. Math. 117
(1995), Lemma 2.4; Chow et al., The Ricci flow: techniques and applications I, Ch. 3,
Lemma 3.11. True: a compact `Q` has times in some `[-ρ² + δ, ρ² - δ]` and points in a compact
`K ⊆ U`. At `σ = 0` the `z`-derivatives of `g_{ab}(0, ·)` are eventually bounded on `K` by the
`C^p` convergence to the smooth `G∞` on `closure U × B̄ × B̄`. The metrics `g(σ)` are
uniformly equivalent to the Euclidean metric on `K` and the window
(`chartMetric_eventually_lower` and the `|Rm| ≤ A` bound), so the coordinate components of
`∇^j Rm` are bounded by `curvDerivNorm j` at `Φᵢ z`. Along `{z} × [0, σ]`,
`∂_σ ∂^α g_{ab} = -2 ∂^α R_{ab}`, and `∂^α R_{ab}` is the coordinate component of `∇^α Ric`
plus a polynomial in `∇^{<|α|} Rm`, `g^{ab}` and `∂^{≤ |α|} g`, linear in `∂^{|α|} g`;
Grönwall from `σ = 0` bounds `∂^α g` by induction on `|α|`. Refutation check: the curvature
derivative hypotheses cover `z ∈ K`, `σ ∈ [-ρ² + δ, ρ²]` for every compact `K ⊆ U` and
`δ > 0`, which contains every segment `{z} × [0, σ]` used. -/
def HamiltonChartSpatialStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2))) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    (∀ᶠ i in atTop, InjOn (Φ i) (closure U)) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, DifferentialGeometry.CheegerGromovCompactness.MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (Tensor0SBundle.normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤
        A) →
    (∀ K ⊆ U, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ∀ σ ∈ Icc (-ρ ^ 2 + δ) (ρ ^ 2), curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) →
    ∀ Q, IsCompact Q → Q ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U → ∀ k : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ q ∈ Q,
        ‖iteratedFDeriv ℝ k (fun z => chartMetricTensorFamily (g i) (s i) (Φ i) (q.1, z)) q.2‖
          ≤ C

/-- **Hamilton's coordinate lemma for the chart metric tensor family**, over the spatial
Hamilton estimate and the calculus child. The coordinate Ricci flow equation
`∂_σ g_{ab} = -2 Ric_{ab}(j²_z g)` (`hasDerivAt_chartMetricTensorFamily`), the joint
smoothness (`chartMetricTensorFamily_contDiffAt`) and the uniform ellipticity
(`chartMetric_eventually_lower`) are proved. -/
theorem hamiltonChartMetricTensor_of_children (hsp : HamiltonChartSpatialStatement.{u} E)
    (hjoint : CoordinateFlowJointBoundStatement) :
    HamiltonChartMetricTensorStatement.{u} E := by
  intro M _ _ _ _ _ g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hinj hG hGpos hconv
    hcurv hcd P hP hPsub m
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hW : IsOpen (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) := isOpen_Ioo.prod hUo
  obtain ⟨lam, hlam, hlow⟩ := chartMetric_eventually_lower E M g s ρ d Φ U V Ginf hUc hUV
    hflow hG hGpos (hconv 0) hcurv
  have hspat := hsp M g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hinj hG hGpos hconv
    hcurv hcd
  have hwin : ∀ i, ∀ q ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U,
      Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ∈ 𝓝 (s i + q.1) := fun i q hq =>
    Icc_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2])
  refine (hjoint d (fun p => (-2 : ℝ) • ricciJetFormula d p) (jetDomain d) (isOpen_jetDomain d)
    ((contDiffOn_ricciJetFormula d).const_smul (-2 : ℝ)) (fun p hp => mem_jetDomain_of_pos hp)
    (fun i => chartMetricTensorFamily (g i) (s i) (Φ i)) _ hW ?_ ?_ ⟨lam, hlam, ?_⟩
    hspat).2 P hP hPsub m
  · filter_upwards [hflow, hsm] with i hfi hsmi q hq
    have hmem : (s i + q.1, Φ i q.2) ∈
        Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ×ˢ (univ : Set (M i)) :=
      ⟨mem_of_mem_nhds (hwin i q hq), mem_univ _⟩
    have hg := (hfi.metric_local_extension.contMDiffOn _ hmem).contMDiffAt
      (prod_mem_nhds (hwin i q hq) univ_mem)
    exact (chartMetricTensorFamily_contDiffAt (g i) (s i) (Φ i) q hg
      (hsmi q.2 (subset_closure hq.2))).contDiffWithinAt
  · filter_upwards [hflow, hsm, hlow] with i hfi hsmi hlowi q hq
    have hUon : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U := fun z hz =>
      (hsmi z (subset_closure hz)).contMDiffWithinAt
    have hinjU : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) y) := by
      intro y hy
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := hlowi y (subset_closure hy) (s i)
        ⟨by linarith [sq_nonneg ρ], by linarith [sq_nonneg ρ]⟩ v
      rw [hv] at h1
      simp only [map_zero] at h1
      by_contra hv0
      exact (not_le.mpr (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv0) 2))) h1
    exact hasDerivAt_chartMetricTensorFamily hfi (s i) hUo hUon hinjU hdim (hwin i q hq) hq.2
  · filter_upwards [hlow] with i hi q hq v
    exact hi q.2 (subset_closure hq.2) (s i + q.1) (mem_of_mem_nhds (hwin i q hq)) v

end RicciFlow.Analysis.Heat.ChartCurvature
