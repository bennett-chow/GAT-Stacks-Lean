/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1CutoffLocalization
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed
import Mathlib.LinearAlgebra.LinearPMap

/-!
# The faithful native vector H¹ inclusion and its covariant graph

Compact Green tests prove injectivity of the actual H¹-to-L² map. Its covariant
graph has the native range domain and is the closure of the actual compact core.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The native vector H¹ space is zero when the model dimension is zero. -/
theorem vectorH1_eq_zero_of_finrank_zero (g : SmoothRiemannianMetric I M)
    (hd : Module.finrank ℝ E = 0) (a : TensorH1Compl g 1 0) : a = 0 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hd
  let : ∀ x : M, Subsingleton (TangentSpace I x) := fun _ => by
    change Subsingleton E
    infer_instance
  apply congrFun ((denseRange_compactTangentTensorH1 g).equalizer
    continuous_id continuous_const _) a
  funext U
  have hu : U = 0 := Subtype.ext (ContMDiffSection.ext fun _ => Subsingleton.elim _ _)
  simp only [Function.comp_def, id_eq, hu, map_zero]

omit [I.Boundaryless] in
/-- The actual vector L² space is zero when the model dimension is zero. -/
theorem vectorL2_eq_zero_of_finrank_zero (g : SmoothRiemannianMetric I M)
    (hd : Module.finrank ℝ E = 0) (u : TensorL2 1 0 g) : u = 0 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hd
  let : ∀ x : M, Subsingleton (TangentSpace I x) := fun _ => by
    change Subsingleton E
    infer_instance
  apply congrFun ((denseRange_compactTangentTensorL2 g).equalizer
    continuous_id continuous_const _) u
  funext U
  have hu : U = 0 := Subtype.ext (ContMDiffSection.ext fun _ => Subsingleton.elim _ _)
  simp only [Function.comp_def, id_eq, hu, map_zero, UniformSpace.Completion.coe_zero]

/-- The fixed compact Green test, with its literal zero-dimensional branch. -/
def vectorH1GreenTest (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 1 0) :
    SmoothCcTensor g 1 0 :=
  if h : Module.finrank ℝ E = 0 then T else
    letI : NeZero (Module.finrank ℝ E) := ⟨h⟩
    T - rawTensorConnLapSmooth g 1 0 T

private lemma green_core (g : SmoothRiemannianMetric I M)
    [NeZero (Module.finrank ℝ E)] (T V : SmoothCcTensor g 1 0) :
    ⟪smoothToTensorH1Compl g 1 0 ⟨T⟩, smoothToTensorH1Compl g 1 0 ⟨V⟩⟫_ℝ =
      ⟪((T - rawTensorConnLapSmooth g 1 0 T : SmoothCcTensor g 1 0) : TensorL2 1 0 g),
        (V : TensorL2 1 0 g)⟫_ℝ := by
  rw [smoothToTensorH1Compl_apply, smoothToTensorH1Compl_apply,
    UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def, tensorH1Inner_def]
  change tensorL2Inner g 1 0 T.toFun V.toFun +
    (∫ x, tensorCovDerivPointwiseInner g 1 0 T V x
      ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) = _
  rw [← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner,
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs,
    UniformSpace.Completion.coe_sub, inner_sub_left,
    UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  ring

/-- Compact Green tests represent native H¹ pairings against every completed vector. -/
theorem vectorH1_inner_greenTest (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 1 0) (a : TensorH1Compl g 1 0) :
    ⟪smoothToTensorH1Compl g 1 0 ⟨T⟩, a⟫_ℝ =
      ⟪(vectorH1GreenTest g T : TensorL2 1 0 g), TensorH1ComplToTensorL2 g 1 0 a⟫_ℝ := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [vectorH1_eq_zero_of_finrank_zero g hd a, map_zero, inner_zero_right, inner_zero_right]
  let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (TensorH1ComplToTensorL2 g 1 0).continuous)) ?_
  intro V
  have hv : V = (⟨V.toCcTensor⟩ : SmoothCcTensorH1 g 1 0) := by cases V; rfl
  change ⟪smoothToTensorH1Compl g 1 0 ⟨T⟩, smoothToTensorH1Compl g 1 0 V⟫_ℝ =
    ⟪(vectorH1GreenTest g T : TensorL2 1 0 g),
      TensorH1ComplToTensorL2 g 1 0 (smoothToTensorH1Compl g 1 0 V)⟫_ℝ
  rw [hv, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  simp only [vectorH1GreenTest, dite_eq_right hd]
  exact green_core g T V.toCcTensor

/-- The actual native vector H¹ inclusion into true vector L² is faithful. -/
theorem vectorH1ToTensorL2_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (TensorH1ComplToTensorL2 g 1 0) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply ext_inner_left ℝ
  intro b
  have hz : (fun b : TensorH1Compl g 1 0 => ⟪b, a⟫_ℝ) = fun _ => 0 := by
    apply (denseRange_compactTangentTensorH1 g).equalizer
      (continuous_id.inner continuous_const) continuous_const
    funext U
    change ⟪smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩, a⟫_ℝ = 0
    rw [vectorH1_inner_greenTest, ha, inner_zero_right]
  simpa only [inner_zero_right] using congrFun hz b

/-- The native vector H¹ inclusion has dense actual vector L² range. -/
theorem denseRange_vectorH1ToTensorL2 (g : SmoothRiemannianMetric I M) :
    DenseRange (TensorH1ComplToTensorL2 g 1 0) := by
  apply (denseRange_compactTangentTensorL2 g).mono
  rintro u ⟨U,rfl⟩
  exact ⟨smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 1 0 _⟩

private def joint (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 1 0 →L[ℝ] TensorL2 1 0 g × TensorL2 1 1 g :=
  (TensorH1ComplToTensorL2 g 1 0).prod (tensorCovGradL2Compl g 1 0)

private lemma joint_antilipschitz (g : SmoothRiemannianMetric I M) :
    AntilipschitzWith 2 (joint g) := by
  apply (joint g).antilipschitz_of_bound
  intro a
  change ‖a‖ ≤ (2 : ℝ) * ‖(TensorH1ComplToTensorL2 g 1 0 a, tensorCovGradL2Compl g 1 0 a)‖
  rw [Prod.norm_def]
  have h := vectorH1_norm_sq_eq_mass_add_covGrad g a
  have hx := norm_nonneg (TensorH1ComplToTensorL2 g 1 0 a)
  have hy := norm_nonneg (tensorCovGradL2Compl g 1 0 a)
  have hm₁ := le_max_left ‖TensorH1ComplToTensorL2 g 1 0 a‖ ‖tensorCovGradL2Compl g 1 0 a‖
  have hm₂ := le_max_right ‖TensorH1ComplToTensorL2 g 1 0 a‖ ‖tensorCovGradL2Compl g 1 0 a‖
  have hs : ‖a‖ ≤ ‖TensorH1ComplToTensorL2 g 1 0 a‖ + ‖tensorCovGradL2Compl g 1 0 a‖ := by
    nlinarith [norm_nonneg a, mul_nonneg hx hy]
  linarith

private lemma joint_closed (g : SmoothRiemannianMetric I M) :
    IsClosed (Set.range (joint g)) :=
  (joint_antilipschitz g).isClosed_range (joint g).uniformContinuous

/-- Convergence of both actual graph coordinates recovers the entire native H¹ sequence. -/
theorem vectorH1_recover_of_graph_tendsto (g : SmoothRiemannianMetric I M)
    (a : ℕ → TensorH1Compl g 1 0) (u : TensorL2 1 0 g) (v : TensorL2 1 1 g)
    (hu : Tendsto (fun n => TensorH1ComplToTensorL2 g 1 0 (a n)) atTop (𝓝 u))
    (hv : Tendsto (fun n => tensorCovGradL2Compl g 1 0 (a n)) atTop (𝓝 v)) :
    ∃! b : TensorH1Compl g 1 0,
      TensorH1ComplToTensorL2 g 1 0 b = u ∧ tensorCovGradL2Compl g 1 0 b = v ∧
      Tendsto a atTop (𝓝 b) := by
  have ht : Tendsto (fun n => joint g (a n)) atTop (𝓝 (u,v)) := hu.prodMk_nhds hv
  obtain ⟨b,hb⟩ := (joint_closed g).mem_of_tendsto ht (Eventually.of_forall fun n => ⟨a n,rfl⟩)
  have hb₁ : TensorH1ComplToTensorL2 g 1 0 b = u := congrArg Prod.fst hb
  have hb₂ : tensorCovGradL2Compl g 1 0 b = v := congrArg Prod.snd hb
  refine ⟨b, ⟨hb₁,hb₂,?hlim⟩, ?unique⟩
  case hlim =>
    apply ((joint_antilipschitz g).isEmbedding (joint g).continuous).tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, hb] using ht
  case unique =>
    intro c hc
    exact vectorH1ToTensorL2_injective g (hc.1.trans hb₁.symm)

/-- The minimal vector covariant domain is the actual linear range of the native H¹ inclusion. -/
def vectorCovariantDomain (g : SmoothRiemannianMetric I M) : Submodule ℝ (TensorL2 1 0 g) :=
  LinearMap.range (TensorH1ComplToTensorL2 g 1 0).toLinearMap

/-- The actual closed covariant derivative on the native minimal vector domain. -/
def vectorCovariantDerivative (g : SmoothRiemannianMetric I M) :
    TensorL2 1 0 g →ₗ.[ℝ] TensorL2 1 1 g where
  domain := vectorCovariantDomain g
  toFun := (tensorCovGradL2Compl g 1 0).toLinearMap.comp
    (LinearEquiv.ofInjective (TensorH1ComplToTensorL2 g 1 0).toLinearMap
      (vectorH1ToTensorL2_injective g)).symm.toLinearMap

/-- The derivative has exactly the native inclusion range as domain. -/
theorem vectorCovariantDerivative_domain (g : SmoothRiemannianMetric I M) :
    (vectorCovariantDerivative g).domain =
      LinearMap.range (TensorH1ComplToTensorL2 g 1 0).toLinearMap := rfl

/-- Its value on every native H¹ image is the actual completed covariant gradient. -/
theorem vectorCovariantDerivative_apply (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 1 0)
    (h : TensorH1ComplToTensorL2 g 1 0 a ∈ (vectorCovariantDerivative g).domain) :
    vectorCovariantDerivative g ⟨TensorH1ComplToTensorL2 g 1 0 a,h⟩ =
      tensorCovGradL2Compl g 1 0 a := by
  let e := LinearEquiv.ofInjective (TensorH1ComplToTensorL2 g 1 0).toLinearMap
    (vectorH1ToTensorL2_injective g)
  change tensorCovGradL2Compl g 1 0 (e.symm (e a)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The covariant graph domain is dense in actual vector L². -/
theorem dense_vectorCovariantDomain (g : SmoothRiemannianMetric I M) :
    Dense ((vectorCovariantDerivative g).domain : Set (TensorL2 1 0 g)) :=
  denseRange_vectorH1ToTensorL2 g

/-- The covariant graph is exactly the pair of native mass and derivative maps. -/
theorem vectorCovariantDerivative_graph (g : SmoothRiemannianMetric I M) :
    ((vectorCovariantDerivative g).graph : Set (TensorL2 1 0 g × TensorL2 1 1 g)) =
      Set.range (fun a : TensorH1Compl g 1 0 =>
        (TensorH1ComplToTensorL2 g 1 0 a,tensorCovGradL2Compl g 1 0 a)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := (vectorCovariantDerivative g).mem_graph_iff'.mp hz
    obtain ⟨a,ha⟩ := x.property
    refine ⟨a,Prod.ext ha ?_⟩
    have hx : x = ⟨TensorH1ComplToTensorL2 g 1 0 a, ⟨a,rfl⟩⟩ := Subtype.ext ha.symm
    rw [hx]
    exact (vectorCovariantDerivative_apply g a _).symm
  · rintro ⟨a,rfl⟩
    apply (vectorCovariantDerivative g).mem_graph_iff'.mpr
    exact ⟨⟨TensorH1ComplToTensorL2 g 1 0 a,⟨a,rfl⟩⟩,
      Prod.ext rfl (vectorCovariantDerivative_apply g a _)⟩

/-- The actual minimal covariant graph is closed in the product of the two true L² spaces. -/
theorem isClosed_vectorCovariantDerivative_graph (g : SmoothRiemannianMetric I M) :
    IsClosed ((vectorCovariantDerivative g).graph :
      Set (TensorL2 1 0 g × TensorL2 1 1 g)) := by
  rw [vectorCovariantDerivative_graph]
  exact joint_closed g

/-- Every native H¹ element has a produced actual compact tangent core graph sequence. -/
theorem vectorH1_exists_core_graph_sequence (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 1 0) :
    ∃ U : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      Tendsto (fun n => smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (U n)⟩)
        atTop (𝓝 a) ∧
      Tendsto (fun n => (compactTangentTensorEquiv g (U n) : TensorL2 1 0 g))
        atTop (𝓝 (TensorH1ComplToTensorL2 g 1 0 a)) ∧
      Tendsto (fun n => (covGrad g 1 0 (compactTangentTensorEquiv g (U n)) : TensorL2 1 1 g))
        atTop (𝓝 (tensorCovGradL2Compl g 1 0 a)) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp ((denseRange_compactTangentTensorH1 g) a)
  choose U hU using hv
  have hUt : Tendsto
      (fun n => smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (U n)⟩)
      atTop (𝓝 a) := by
    convert ht using 1
    funext n
    exact hU n
  refine ⟨U,hUt,?_,?_⟩
  · simpa only [Function.comp_def, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
      using ((TensorH1ComplToTensorL2 g 1 0).continuous.tendsto a).comp hUt
  · simpa only [Function.comp_def, tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe]
      using ((tensorCovGradL2Compl g 1 0).continuous.tendsto a).comp hUt

/-- Literal actual compact tangent graph values are a core for the minimal covariant graph. -/
theorem closure_vectorCovariant_coreGraph (g : SmoothRiemannianMetric I M) :
    closure (Set.range (fun U : compactlySupportedSmoothTangentSections (I := I) (M := M) =>
      ((compactTangentTensorEquiv g U : TensorL2 1 0 g),
        (covGrad g 1 0 (compactTangentTensorEquiv g U) : TensorL2 1 1 g)))) =
      ((vectorCovariantDerivative g).graph : Set (TensorL2 1 0 g × TensorL2 1 1 g)) := by
  apply le_antisymm
  · apply closure_minimal _ (isClosed_vectorCovariantDerivative_graph g)
    rintro z ⟨U,rfl⟩
    rw [vectorCovariantDerivative_graph]
    refine ⟨smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩,?_⟩
    exact Prod.ext (TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 1 0 _)
      (tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe g 1 0 _)
  · intro z hz
    rw [vectorCovariantDerivative_graph] at hz
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨U,_,hu,hv⟩ := vectorH1_exists_core_graph_sequence g a
    exact isClosed_closure.mem_of_tendsto (hu.prodMk_nhds hv)
      (Eventually.of_forall fun n => subset_closure ⟨U n,rfl⟩)

/-- The exact graph norm recovers a unique native H¹ element from each domain element. -/
theorem vectorCovariantDerivative_unique_lift (g : SmoothRiemannianMetric I M)
    (z : (vectorCovariantDerivative g).domain) :
    ∃! a : TensorH1Compl g 1 0,
      TensorH1ComplToTensorL2 g 1 0 a = (z : TensorL2 1 0 g) ∧
      tensorCovGradL2Compl g 1 0 a = vectorCovariantDerivative g z ∧
      ‖a‖ ^ 2 = ‖(z : TensorL2 1 0 g)‖ ^ 2 + ‖vectorCovariantDerivative g z‖ ^ 2 := by
  obtain ⟨a,ha⟩ := z.property
  have hz : z = ⟨TensorH1ComplToTensorL2 g 1 0 a,⟨a,rfl⟩⟩ := Subtype.ext ha.symm
  have hd : tensorCovGradL2Compl g 1 0 a = vectorCovariantDerivative g z := by
    rw [hz]
    exact (vectorCovariantDerivative_apply g a _).symm
  refine ⟨a,⟨ha,hd,?_⟩,?_⟩
  · rw [← ha,← hd]
    exact vectorH1_norm_sq_eq_mass_add_covGrad g a
  · intro b hb
    exact vectorH1ToTensorL2_injective g (hb.1.trans ha.symm)

/-- Native domain and all native H¹ values uniquely determine the covariant derivative. -/
theorem vectorCovariantDerivative_unique (g : SmoothRiemannianMetric I M)
    (D : TensorL2 1 0 g →ₗ.[ℝ] TensorL2 1 1 g)
    (hD : D.domain = LinearMap.range (TensorH1ComplToTensorL2 g 1 0).toLinearMap)
    (hval : ∀ a : TensorH1Compl g 1 0,
      ∃ h : TensorH1ComplToTensorL2 g 1 0 a ∈ D.domain,
        D ⟨TensorH1ComplToTensorL2 g 1 0 a,h⟩ = tensorCovGradL2Compl g 1 0 a) :
    D = vectorCovariantDerivative g := by
  apply LinearPMap.ext hD
  intro x hx hy
  obtain ⟨a,ha⟩ : ∃ a, TensorH1ComplToTensorL2 g 1 0 a = x := by
    simpa only [hD,LinearMap.mem_range,ContinuousLinearMap.coe_coe] using hx
  subst x
  obtain ⟨h,hv⟩ := hval a
  exact hv.trans (vectorCovariantDerivative_apply g a hy).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
