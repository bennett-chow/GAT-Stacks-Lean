/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.SNCAmbientScalarOperatorIdentification
import RicciFlow.Analysis.Sobolev.ScalarRelativeL2Evolution

/-! Actual canonical scalar heat conjugacy across an SNC divisor.
The named native evolutions use the same geometric restriction equivalences.
-/
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Bundle Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
open DifferentialGeometry.ComplexDifferential.FiniteSNCChartCover
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
namespace DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat
universe u v w

section ActualEvolution
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type w} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [I.Boundaryless] [T2Space X]
  [SigmaCompactSpace X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Literal full-domain realization of the existing canonical L² evolution. -/
def heat (g : SmoothRiemannianMetric I X) (t : NNReal) :
    Lp ℝ 2 (riemannianVolumeMeasure I X g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I X g) :=
  (scalarRelativeL2Domain g univ).subtypeL.comp
    ((scalarRelativeL2Evolution g univ t).comp
      (scalarRelativeL2Domain g univ).orthogonalProjectionOnto)

/-- Literal full-domain realization of the existing positive-rate approximants. -/
def heatApprox (g : SmoothRiemannianMetric I X) (r : ℝ) (hr : 0 < r) (t : NNReal) :
    Lp ℝ 2 (riemannianVolumeMeasure I X g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I X g) :=
  (scalarRelativeL2Domain g univ).subtypeL.comp
    ((scalarRelativeL2BoundedEvolution g univ r hr t).comp
      (scalarRelativeL2Domain g univ).orthogonalProjectionOnto)

/-- Literal full-domain realization of the existing native H¹ evolution. -/
def h1Heat (g : SmoothRiemannianMetric I X) (t : NNReal) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 :=
  (scalarRelativeFormDomain g univ).subtypeL.comp
    ((scalarRelativeEvolution g univ t).comp
      (scalarRelativeFormDomain g univ).orthogonalProjectionOnto)

/-- Faithful domain identifications and actual canonical trajectory/energy laws. -/
def HeatLaws (g : SmoothRiemannianMetric I X) : Prop :=
  (scalarRelativeL2Domain g univ = ⊤) ∧
  (scalarRelativeFormDomain g univ = ⊤) ∧
  (∀ f : Lp ℝ 2 (riemannianVolumeMeasure I X g), heat g 0 f = f) ∧
  (∀ f : Lp ℝ 2 (riemannianVolumeMeasure I X g),
    Continuous (fun t : NNReal => heat g t f)) ∧
  (∀ f : Lp ℝ 2 (riemannianVolumeMeasure I X g), f ≠ 0 →
    ∀ᶠ t : NNReal in 𝓝 0, heat g t f ≠ 0) ∧
  (∀ (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) (T : NNReal),
    TendstoUniformlyOn
      (fun (r : Set.Ioi (0 : ℝ)) (t : NNReal) => heatApprox g r r.property t f)
      (fun t : NNReal => heat g t f) atTop (Set.Iic T)) ∧
  (∀ (a : TensorH1Compl g 0 0) (t : NNReal),
    scalarH1ToL2 g (h1Heat g t a) = heat g t (scalarH1ToL2 g a)) ∧
  (∀ (a : TensorH1Compl g 0 0) (s t : NNReal), s ≤ t →
    scalarMinimalEnergy g (h1Heat g t a) (h1Heat g t a) ≤
      scalarMinimalEnergy g (h1Heat g s a) (h1Heat g s a))

private def l2Equiv (g : SmoothRiemannianMetric I X) :
    scalarRelativeL2Domain g univ ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I X g) :=
  LinearIsometryEquiv.ofTop _ _ (scalarRelativeL2Domain_univ g)

private theorem l2_projection (g : SmoothRiemannianMetric I X)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    (scalarRelativeL2Domain g univ).orthogonalProjectionOnto f = (l2Equiv g).symm f := by
  simpa only [l2Equiv, LinearIsometryEquiv.ofTop_symm_apply_coe] using
    (scalarRelativeL2Domain g univ).orthogonalProjectionOnto_mem_subspace_eq_self
      ((l2Equiv g).symm f)

private theorem heatApprox_eq_exp (g : SmoothRiemannianMetric I X)
    (r : ℝ) (hr : 0 < r) (t : NNReal) :
    heatApprox g r hr t = NormedSpace.exp ((-(t : ℝ)) •
      (r • (ContinuousLinearMap.id ℝ (Lp ℝ 2 (riemannianVolumeMeasure I X g)) -
        r • scalarResolvent g r hr))) := by
  let e := (l2Equiv g).toContinuousLinearEquiv
  let : NormedAlgebra ℚ (scalarRelativeL2Domain g univ →L[ℝ]
      scalarRelativeL2Domain g univ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Lp ℝ 2 (riemannianVolumeMeasure I X g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I X g)) := .restrictScalars ℚ ℝ _
  have hR : e.conjContinuousAlgEquiv (scalarRelativeImageResolvent g univ r hr) =
      scalarResolvent g r hr := by
    apply ContinuousLinearMap.ext
    intro f
    change scalarRelativeResolvent g univ r hr ((l2Equiv g).symm f) =
      scalarResolvent g r hr f
    simp only [scalarRelativeResolvent_univ, l2Equiv,
      LinearIsometryEquiv.ofTop_symm_apply_coe]
  have he : heatApprox g r hr t =
      e.conjContinuousAlgEquiv (scalarRelativeL2BoundedEvolution g univ r hr t) := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [heatApprox, ContinuousLinearMap.comp_apply, l2_projection]
    rfl
  rw [he, scalarRelativeL2BoundedEvolution,
    NormedSpace.map_exp _ e.conjContinuousAlgEquiv.continuous]
  change NormedSpace.exp (e.conjContinuousAlgEquiv ((-(t : ℝ)) •
    (r • (1 - r • scalarRelativeImageResolvent g univ r hr)))) = _
  rw [map_smul, map_smul, map_sub, map_one, map_smul, hR]
  rfl


private theorem l2_projection_coe (g : SmoothRiemannianMetric I X)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    ((scalarRelativeL2Domain g univ).orthogonalProjectionOnto f :
      Lp ℝ 2 (riemannianVolumeMeasure I X g)) = f := by
  rw [l2_projection]
  rfl

private theorem h1_projection_coe (g : SmoothRiemannianMetric I X)
    (a : TensorH1Compl g 0 0) :
    ((scalarRelativeFormDomain g univ).orthogonalProjectionOnto a : TensorH1Compl g 0 0) = a := by
  have h := (scalarRelativeFormDomain g univ).orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨a, by simp⟩ : scalarRelativeFormDomain g univ)
  exact congrArg Subtype.val h

/-- The actual full-domain canonical evolution starts from its prescribed datum. -/
@[simp] theorem heat_zero (g : SmoothRiemannianMetric I X)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) : heat g 0 f = f := by
  simp only [heat, ContinuousLinearMap.comp_apply, scalarRelativeL2Evolution_zero,
    ContinuousLinearMap.id_apply]
  exact l2_projection_coe g f

/-- The actual full-domain orbit is strongly continuous. -/
theorem continuous_heat (g : SmoothRiemannianMetric I X)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    Continuous (fun t : NNReal => heat g t f) :=
  (scalarRelativeL2Domain g univ).subtypeL.continuous.comp
    (continuous_scalarRelativeL2Evolution g univ
      ((scalarRelativeL2Domain g univ).orthogonalProjectionOnto f))

/-- Every positive rate converges uniformly on a bounded time interval, for the actual datum. -/
theorem tendstoUniformlyOn_heatApprox (g : SmoothRiemannianMetric I X)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) (T : NNReal) :
    TendstoUniformlyOn
      (fun (r : Set.Ioi (0 : ℝ)) (t : NNReal) => heatApprox g r r.property t f)
      (fun t : NNReal => heat g t f) atTop (Set.Iic T) := by
  exact (scalarRelativeL2Domain g univ).subtypeₗᵢ.isometry.uniformContinuous.comp_tendstoUniformlyOn
    (tendstoUniformlyOn_scalarRelativeL2BoundedEvolution g univ
      ((scalarRelativeL2Domain g univ).orthogonalProjectionOnto f) T)

/-- The named H¹ and L² evolutions commute with the original scalar realization. -/
theorem scalar_h1Heat (g : SmoothRiemannianMetric I X)
    (a : TensorH1Compl g 0 0) (t : NNReal) :
    scalarH1ToL2 g (h1Heat g t a) = heat g t (scalarH1ToL2 g a) := by
  have hJ : scalarRelativeToL2 g univ
      ((scalarRelativeFormDomain g univ).orthogonalProjectionOnto a) =
      (scalarRelativeL2Domain g univ).orthogonalProjectionOnto (scalarH1ToL2 g a) := by
    apply Subtype.ext
    change scalarH1ToL2 g
      ((scalarRelativeFormDomain g univ).orthogonalProjectionOnto a) = _
    rw [h1_projection_coe, l2_projection_coe]
  have h := scalarRelativeL2Evolution_apply_scalarRelativeToL2 g univ t
    ((scalarRelativeFormDomain g univ).orthogonalProjectionOnto a)
  rw [hJ] at h
  exact (congrArg Subtype.val h).symm

/-- The original native physical Dirichlet energy decreases along the same H¹ orbit. -/
theorem energy_h1Heat_le (g : SmoothRiemannianMetric I X)
    (a : TensorH1Compl g 0 0) (s t : NNReal) (hst : s ≤ t) :
    scalarMinimalEnergy g (h1Heat g t a) (h1Heat g t a) ≤
      scalarMinimalEnergy g (h1Heat g s a) (h1Heat g s a) :=
  (scalarRelativeEvolution_mass_energy_norm_le g univ
    ((scalarRelativeFormDomain g univ).orthogonalProjectionOnto a) s t hst).2.1

/-- The full native trajectory laws retain the actual full-rate approximation family. -/
theorem heatLaws (g : SmoothRiemannianMetric I X) : HeatLaws g := by
  refine ⟨scalarRelativeL2Domain_univ g, scalarRelativeFormDomain_univ g,
    heat_zero g, continuous_heat g, ?_, tendstoUniformlyOn_heatApprox g,
    scalar_h1Heat g, energy_h1Heat_le g⟩
  intro f hf
  apply (continuous_heat g f).continuousAt.eventually_ne
  simpa only [heat_zero] using hf

section Transport
variable (g : SmoothRiemannianMetric I X) (U : TopologicalSpace.Opens X)
  [SigmaCompactSpace U]
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
variable (R2 : Lp ℝ 2 (riemannianVolumeMeasure I X g) ≃ₗᵢ[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))

private theorem heatApprox_transport
    (hres : ∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)),
      R2 (scalarResolvent g r hr f) = scalarResolvent (g.restrictOpen U) r hr (R2 f))
    (r : ℝ) (hr : 0 < r) (t : NNReal) (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    R2 (heatApprox g r hr t f) = heatApprox (g.restrictOpen U) r hr t (R2 f) := by
  let e := R2.toContinuousLinearEquiv
  let : NormedAlgebra ℚ (Lp ℝ 2 (riemannianVolumeMeasure I X g) →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I X g)) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) := .restrictScalars ℚ ℝ _
  have hR : e.conjContinuousAlgEquiv (scalarResolvent g r hr) =
      scalarResolvent (g.restrictOpen U) r hr := by
    apply ContinuousLinearMap.ext
    intro y
    change R2 (scalarResolvent g r hr (R2.symm y)) = _
    rw [hres, R2.apply_symm_apply]
  have he := NormedSpace.map_exp e.conjContinuousAlgEquiv
    e.conjContinuousAlgEquiv.continuous ((-(t : ℝ)) •
      (r • (1 - r • scalarResolvent g r hr)))
  rw [map_smul, map_smul, map_sub, map_one, map_smul, hR] at he
  have he' := congrArg (fun A => A (R2 f)) he
  simpa only [e, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearMap.one_def, heatApprox_eq_exp] using he'

private theorem heat_transport
    (hres : ∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)),
      R2 (scalarResolvent g r hr f) = scalarResolvent (g.restrictOpen U) r hr (R2 f))
    (t : NNReal) (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    R2 (heat g t f) = heat (g.restrictOpen U) t (R2 f) := by
  have h1 := R2.continuous.continuousAt.tendsto.comp
    ((tendstoUniformlyOn_heatApprox g f t).tendsto_at
      (show t ∈ Set.Iic t from Set.mem_Iic.mpr (le_refl t)))
  have h2 := (tendstoUniformlyOn_heatApprox (g.restrictOpen U) (R2 f) t).tendsto_at
    (show t ∈ Set.Iic t from Set.mem_Iic.mpr (le_refl t))
  apply tendsto_nhds_unique h1
  convert h2 using 1
  funext r
  exact heatApprox_transport g U R2 hres r r.property t f
end Transport

end ActualEvolution

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]

/-- The same original native restriction pair conjugates actual full-rate heat. -/
def HeatContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  let gU := g.restrictOpen U
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g
  let μU := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U gU
  HeatLaws g ∧ HeatLaws gU ∧
  ∃ (R1 : TensorH1Compl g 0 0 ≃ₗᵢ[ℝ] TensorH1Compl gU 0 0)
    (R2 : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μU),
    (∀ a, R1.symm a = scalarOpenH1Isometry g U a) ∧
    (∀ f, R2.symm f = scalarOpenL2Isometry g U f) ∧
    (∀ a, scalarH1ToL2 gU (R1 a) = R2 (scalarH1ToL2 g a)) ∧
    (∀ a b, scalarMinimalEnergy gU (R1 a) (R1 b) = scalarMinimalEnergy g a b) ∧
    (∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 μ),
      R2 (scalarResolvent g r hr f) = scalarResolvent gU r hr (R2 f)) ∧
    (∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 μ),
      R1 (scalarVariationalSolution g r hr f) =
        scalarVariationalSolution gU r hr (R2 f)) ∧
    (∀ (r : ℝ) (hr : 0 < r) (t : NNReal) (f : Lp ℝ 2 μ),
      R2 (heatApprox g r hr t f) = heatApprox gU r hr t (R2 f)) ∧
    (∀ (t : NNReal) (f : Lp ℝ 2 μ), R2 (heat g t f) = heat gU t (R2 f)) ∧
    (∀ (t : NNReal) (a : TensorH1Compl g 0 0),
      R1 (h1Heat g t a) = h1Heat gU t (R1 a)) ∧
    (∀ (t : NNReal) (a : TensorH1Compl g 0 0),
      scalarMinimalEnergy gU (h1Heat gU t (R1 a)) (h1Heat gU t (R1 a)) =
        scalarMinimalEnergy g (h1Heat g t a) (h1Heat g t a)) ∧
    (∀ (t : NNReal) (f : Lp ℝ 2 μ) (F : M → ℝ),
      (heat g t f : M → ℝ) =ᵐ[μ] F →
      (heat gU t (R2 f) : U → ℝ) =ᵐ[μU] (fun x => F x.val))

/-- Only original Hermitian/SNC geometry and an arbitrary smooth ambient metric are inputs. -/
def FullProp (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) : Prop :=
  IsHermitian h → (∀ x : M, Nonempty (LocalSNCChartAt σ x)) →
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M, HeatContract h σ g

/-- Entire original complex/real/topological/bundle context, explicitly quantified once. -/
def NativeContract : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
    (V : M → Type v) [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousConstSMul ℝ (V x)]
    [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]
    (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)), FullProp h σ


omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The original SNC geometry conjugates the named canonical heat with the same restriction pair. -/
theorem heatContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (hh : IsHermitian h) (σ : HolSection (E := Model (n + 2)) (V := V))
    (hσ : ∀ x : M, Nonempty (LocalSNCChartAt σ x))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : HeatContract h σ g := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  obtain ⟨_, R1, R2, hR1, hR2, hraw, hsquare, henergy, _, _, _, huniq⟩ :=
    SNCAmbientScalarH1Removability.removability h hh σ hσ g
  obtain ⟨S1, S2, hS1, hS2, _, _, _, hres, hsol⟩ :=
    SNCAmbientScalarOperatorIdentification.operatorContract h hh σ hσ g
  obtain ⟨hS1eq, hS2eq⟩ := huniq S1 S2 hS1 hS2
  subst S1
  subst S2
  have hh1 (t : NNReal) (a : TensorH1Compl g 0 0) :
      R1 (h1Heat g t a) = h1Heat (g.restrictOpen U) t (R1 a) := by
    apply scalarH1ToL2_injective (g.restrictOpen U)
    rw [hsquare, scalar_h1Heat, scalar_h1Heat, hsquare]
    exact heat_transport g U R2 hres t (scalarH1ToL2 g a)
  refine ⟨heatLaws g, heatLaws (g.restrictOpen U), R1, R2, hR1, hR2,
    hsquare, henergy, hres, hsol, heatApprox_transport g U R2 hres,
    heat_transport g U R2 hres, hh1, ?_, ?_⟩
  · intro t a
    rw [← hh1]
    exact henergy _ _
  · intro t f F hF
    rw [← heat_transport g U R2 hres]
    exact hraw _ F hF

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The entire original geometric heat family follows without an assumed evolution. -/
theorem fullProp (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) : FullProp h σ := by
  intro hh hσ g
  exact heatContract h hh σ hσ g

/-- The complete context-quantified native canonical heat contract. -/
theorem nativeContract : NativeContract.{u,v} := by
  intro n M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ h σ
  exact fullProp h σ

end DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat
