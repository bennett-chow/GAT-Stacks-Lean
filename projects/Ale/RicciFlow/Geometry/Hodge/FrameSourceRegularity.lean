/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameDirectionalRegularity
import RicciFlow.Geometry.Hodge.FrameCoefficientMultipliers
import RicciFlow.Geometry.Hodge.FrameScalarVariational

/-!
# Sobolev regularity of the actual first-order Hodge source

Actual coefficient-product d and delta, the bracket/divergence remainder, the
ordinary-versus-prime correction, and the resulting scalar resolvent source
preserve the expected one-derivative loss. Their definitions are the genuine
completed operators already used in the weak equation.

The proof reconstructs actual completed ordinary derivatives from smooth
coframe products using the dense smooth core. Both zeroth-order errors and
their actual Hilbert adjoints are finite smooth multipliers. Private submodules
only record closure under the finite linear operations; every public conclusion
uses the actual measured coefficients and the pinned chart Sobolev predicate.
No regularity of the unknown or its source beyond the stated input order is
assumed. Constants uniform under collapse are a separate problem.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Analysis.Laplacian Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem chart_mem_congr (g : SmoothRiemannianMetric I M) {m : ℕ} {f h : M → ℝ}
    (hf : Measurable f) (hh : Measurable h) (he : f =ᵐ[riemannianVolumeMeasure I M g] h) :
    MemWkpChart (I := I) m 2 f ↔ MemWkpChart (I := I) m 2 h :=
  MemWkpChart_congr_chartPushed_ae (by norm_num) (fun a =>
    chartPushed_aeEq_of_ae_eq_riemannianMeasure g a hf hh he)

private def scalarSobolev (g : SmoothRiemannianMetric I M) (m : ℕ) :
    Submodule ℝ (Lp ℝ 2 (riemannianVolumeMeasure I M g)) where
  carrier := {f | MemWkpChart (I := I) m 2 (f : M → ℝ)}
  zero_mem' := by
    apply (chart_mem_congr g (Lp.stronglyMeasurable _).measurable measurable_const
      (Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g))).mpr
    exact MemWkpChart_zero_fun (by norm_num)
  add_mem' {f h} hf hh := by
    apply (chart_mem_congr g (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable h).measurable)
      (Lp.coeFn_add f h)).mpr
    exact MemWkpChart_add (by norm_num) hf hh
  smul_mem' c f hf := by
    apply (chart_mem_congr g (Lp.stronglyMeasurable _).measurable
      (measurable_const.smul (Lp.stronglyMeasurable f).measurable)
      (Lp.coeFn_smul c f)).mpr
    exact MemWkpChart_const_smul (by norm_num) c hf


variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

private def formSobolev (k m : ℕ) : Submodule ℝ (FormL2 g k) where
  carrier := {u | ∀ v : Fin k → ι, coefficientValueLp g X hframe horth k v u ∈ scalarSobolev g m}
  zero_mem' := by intro v; rw [map_zero]; exact (scalarSobolev g m).zero_mem
  add_mem' {u z} hu hz := by
    intro v; rw [map_add]; exact (scalarSobolev g m).add_mem (hu v) (hz v)
  smul_mem' c u hu := by
    intro v; rw [map_smul]; exact (scalarSobolev g m).smul_mem c (hu v)

private theorem scalar_inverse_mem {m : ℕ} (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : f ∈ scalarSobolev g m) :
    zeroFormL2ToLp g ((zeroFormL2LpEquiv g).symm f) ∈ scalarSobolev g m := by
  change (zeroFormL2LpEquiv g) ((zeroFormL2LpEquiv g).symm f) ∈ _
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hf

private theorem multiplier_mem {k m : ℕ} (α : DifferentialForm I M k) (f : FormL2 g 0)
    (hf : zeroFormL2ToLp g f ∈ scalarSobolev g m) :
    scalarMultiplyL2 g α f ∈ formSobolev g X hframe horth k m := by
  intro v
  exact coefficientValueLp_scalarMultiplyL2_memWkpChart g X hframe horth α v f hf

private theorem adjoint_mem {k m : ℕ} (α : DifferentialForm I M k) (u : FormL2 g k)
    (hu : u ∈ formSobolev g X hframe horth k m) :
    zeroFormL2ToLp g ((scalarMultiplyL2 g α).adjoint u) ∈ scalarSobolev g m :=
  scalarMultiplyL2_adjoint_memWkpChart g X hframe horth α u hu

/-- Actual coefficient-product exterior differentiation lowers Sobolev order by one. -/
theorem exteriorDerivativeCoefficientProductL2_memWkpChart [NeZero (Module.finrank ℝ E)]
    {k l m : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) (β : DifferentialForm I M l)
    (hu : MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth k v (FrameH1.value g X k u) : M → ℝ)) :
    ∀ w : Fin (l + 1) → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth (l + 1) w
        (exteriorDerivativeCoefficientProductL2 g X hframe horth k v β u) : M → ℝ) := by
  change exteriorDerivativeCoefficientProductL2 g X hframe horth k v β u ∈
    formSobolev g X hframe horth (l + 1) m
  simp only [exteriorDerivativeCoefficientProductL2, _root_.add_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply]
  apply (formSobolev g X hframe horth (l + 1) m).add_mem
  · apply multiplier_mem g X hframe horth
    apply scalar_inverse_mem g
    exact hu.le_succ
  · apply Submodule.sum_mem
    intro i _
    apply multiplier_mem g X hframe horth
    apply scalar_inverse_mem g
    exact coefficientDerivativeLp_memWkpChart g X hframe horth u i v hu

/-- Actual coefficient-product codifferentiation lowers Sobolev order by one. -/
theorem codifferentialCoefficientProductL2_memWkpChart [NeZero (Module.finrank ℝ E)]
    {k l m : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) (β : DifferentialForm I M (l + 1))
    (hu : MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth k v (FrameH1.value g X k u) : M → ℝ)) :
    ∀ w : Fin l → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth l w
        (codifferentialCoefficientProductL2 g X hframe horth k v β u) : M → ℝ) := by
  change codifferentialCoefficientProductL2 g X hframe horth k v β u ∈
    formSobolev g X hframe horth l m
  simp only [codifferentialCoefficientProductL2, _root_.sub_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply]
  apply (formSobolev g X hframe horth l m).sub_mem
  · apply multiplier_mem g X hframe horth
    apply scalar_inverse_mem g
    exact hu.le_succ
  · apply Submodule.sum_mem
    intro i _
    apply multiplier_mem g X hframe horth
    apply scalar_inverse_mem g
    exact coefficientDerivativeLp_memWkpChart g X hframe horth u i v hu


omit [I.Boundaryless] in
private theorem zero_coefficient (u : FormL2 g 0) :
    coefficientValueLp g X hframe horth 0 Fin.elim0 u = zeroFormL2ToLp g u := by
  refine (toFormL2_denseRange g 0).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [coefficientValueLp_smooth, zeroFormL2ToLp_smooth]
  congr 1
  apply zeroFormLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  ext x
  change α x (fun i => X (Fin.elim0 i) x) = α x 0
  congr 1
  funext i
  exact Fin.elim0 i

include X hframe horth in
omit [Fintype ι] in
private theorem zero_multiplier_mem [Finite ι] {m : ℕ} (α : DifferentialForm I M 0) (f : FormL2 g 0)
    (hf : zeroFormL2ToLp g f ∈ scalarSobolev g m) :
    zeroFormL2ToLp g (scalarMultiplyL2 g α f) ∈ scalarSobolev g m := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [← zero_coefficient g X hframe horth]
  exact multiplier_mem g X hframe horth α f hf Fin.elim0

/-- The actual bracket/divergence source has one fewer Sobolev order. -/
theorem firstOrderRemainderL2_memWkpChart [NeZero (Module.finrank ℝ E)]
    {k m : ℕ} (u : FrameH1 g X (k + 1))
    (hu : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ))
    (v : Fin k → ι) (j : ι) : MemWkpChart (I := I) m 2
      (zeroFormL2ToLp g (firstOrderRemainderL2 g X k v j u) : M → ℝ) := by
  change zeroFormL2ToLp g (firstOrderRemainderL2 g X k v j u) ∈ scalarSobolev g m
  simp only [firstOrderRemainderL2, _root_.sum_apply, _root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, _root_.map_sum, map_add, map_sub]
  apply Submodule.sum_mem
  intro i _
  apply (scalarSobolev g m).sub_mem
  · apply (scalarSobolev g m).add_mem
    · apply scalar_inverse_mem g
      exact coefficientVectorDerivativeLp_memWkpChart g X hframe horth _ u _ (hu _)
    · apply zero_multiplier_mem g X hframe horth
      apply scalar_inverse_mem g
      exact coefficientDerivativeLp_memWkpChart g X hframe horth u _ _ (hu _)
  · apply zero_multiplier_mem g X hframe horth
    apply scalar_inverse_mem g
    exact coefficientDerivativeLp_memWkpChart g X hframe horth u _ _ (hu _)

/-- The actual scalar prime Hodge remainder has one fewer Sobolev order. -/
theorem primeScalarRemainderL2_memWkpChart [NeZero (Module.finrank ℝ E)]
    {k m : ℕ} (u : FrameH1 g X (k + 1))
    (hu : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ))
    (v : Fin (k + 1) → ι) : MemWkpChart (I := I) m 2
      (zeroFormL2ToLp g (primeScalarRemainderL2 g X k v u) : M → ℝ) := by
  change zeroFormL2ToLp g (primeScalarRemainderL2 g X k v u) ∈ scalarSobolev g m
  simp only [primeScalarRemainderL2, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, map_smul, _root_.map_sum]
  apply (scalarSobolev g m).smul_mem
  apply Submodule.sum_mem
  intro w _
  apply Submodule.sum_mem
  intro j _
  apply zero_multiplier_mem g X hframe horth
  exact firstOrderRemainderL2_memWkpChart g X hframe horth u hu w j

private theorem exterior_error_eq (k : ℕ) :
    coframeExteriorErrorL2 g X hframe horth k = (k.factorial : ℝ)⁻¹ •
      ∑ v : Fin k → ι,
        (scalarMultiplyL2 g (exteriorDerivative (coefficientRepresenter g X k v))).comp
        (scalarMultiplyL2 g (coefficientRepresenter g X k v)).adjoint := by
  unfold coframeExteriorErrorL2
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  ext u
  apply (zeroFormL2ToLp g).injective
  rw [coefficientRepresenter_adjoint_eq_coefficientValue g X hframe horth]
  change zeroFormL2ToLp g (Real.sqrt (k.factorial : ℝ) •
    coefficientL2Isometry g X hframe horth k u v) = _
  rw [map_smul]
  rfl

omit [I.Boundaryless] in
private theorem codifferential_error_eq (k : ℕ) :
    coframeCodifferentialErrorL2 g X hframe horth k = ((k + 1).factorial : ℝ)⁻¹ •
      ∑ v : Fin (k + 1) → ι,
        (scalarMultiplyL2 g (codifferential g (coefficientRepresenter g X (k + 1) v))).comp
          (scalarMultiplyL2 g (coefficientRepresenter g X (k + 1) v)).adjoint := by
  unfold coframeCodifferentialErrorL2
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  ext u
  apply (zeroFormL2ToLp g).injective
  rw [coefficientRepresenter_adjoint_eq_coefficientValue g X hframe horth]
  change zeroFormL2ToLp g (Real.sqrt ((k + 1).factorial : ℝ) •
    coefficientL2Isometry g X hframe horth (k + 1) u v) = _
  rw [map_smul]
  rfl

private theorem error_sum_mem {k l m : ℕ} (β : (Fin k → ι) → DifferentialForm I M l)
    (u : FormL2 g k) (hu : u ∈ formSobolev g X hframe horth k m) :
    ((k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      (scalarMultiplyL2 g (β v)).comp
        (scalarMultiplyL2 g (coefficientRepresenter g X k v)).adjoint) u ∈
      formSobolev g X hframe horth l m := by
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro v _
  exact multiplier_mem g X hframe horth _ _ (adjoint_mem g X hframe horth _ u hu)

private theorem error_sum_adjoint_mem {k l m : ℕ}
    (β : (Fin k → ι) → DifferentialForm I M l)
    (u : FormL2 g l) (hu : u ∈ formSobolev g X hframe horth l m) :
    ((k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      (scalarMultiplyL2 g (β v)).comp
        (scalarMultiplyL2 g (coefficientRepresenter g X k v)).adjoint).adjoint u ∈
      formSobolev g X hframe horth k m := by
  simp only [map_smul, _root_.map_sum, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro v _
  exact multiplier_mem g X hframe horth _ _ (adjoint_mem g X hframe horth _ u hu)


variable (D : CovariantDerivative I E (TangentSpace I))
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

private theorem d_eq_coframe_products {k : ℕ} (u : FrameH1 g X k) :
    FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u) =
      (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
        exteriorDerivativeCoefficientProductL2 g X hframe horth k v
          (coefficientRepresenter g X k v) u := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_eq ((FormH1.d g k).continuous.comp
      (frameH1EquivFormH1 g D X hframe horth hD ht hT k).continuous)
      ((continuous_const : Continuous (fun _ : FrameH1 g X k => (k.factorial : ℝ)⁻¹)).smul
        (continuous_finsetSum Finset.univ (fun v _ =>
        (exteriorDerivativeCoefficientProductL2 g X hframe horth k v
          (coefficientRepresenter g X k v)).continuous)))) u
  rintro _ ⟨α, rfl⟩
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1]
  simp only [exteriorDerivativeCoefficientProductL2_smooth]
  rw [← _root_.map_sum, ← map_smul]
  congr 1
  have h := congrArg (exteriorDerivativeLinearMap (IM := I) k)
    (sum_coefficients_coframe g X hframe horth α)
  simp only [map_smul, _root_.map_sum] at h
  exact h.symm

private theorem delta_eq_coframe_products {k : ℕ} (u : FrameH1 g X (k + 1)) :
    FormH1.delta g (k + 1) (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) u) =
      ((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
        codifferentialCoefficientProductL2 g X hframe horth (k + 1) v
          (coefficientRepresenter g X (k + 1) v) u := by
  refine (toFrameH1_denseRange g X (k + 1)).induction ?_
    (isClosed_eq ((FormH1.delta g (k + 1)).continuous.comp
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1)).continuous)
      ((continuous_const : Continuous
        (fun _ : FrameH1 g X (k + 1) => ((k + 1).factorial : ℝ)⁻¹)).smul
        (continuous_finsetSum Finset.univ (fun v _ =>
        (codifferentialCoefficientProductL2 g X hframe horth (k + 1) v
          (coefficientRepresenter g X (k + 1) v)).continuous)))) u
  rintro _ ⟨α, rfl⟩
  rw [frameH1EquivFormH1_apply_smooth, FormH1.delta_toFormH1]
  simp only [codifferentialCoefficientProductL2_smooth]
  rw [← _root_.map_sum, ← map_smul]
  congr 1
  have h := congrArg (codifferentialLinear g k) (sum_coefficients_coframe g X hframe horth α)
  simp only [map_smul, _root_.map_sum] at h
  exact h.symm

private theorem d_mem [NeZero (Module.finrank ℝ E)] {k m : ℕ}
    (u : FrameH1 g X k)
    (hu : ∀ v : Fin k → ι, MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth k v (FrameH1.value g X k u) : M → ℝ)) :
    FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u) ∈
      formSobolev g X hframe horth (k + 1) m := by
  rw [d_eq_coframe_products]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro v _
  exact exteriorDerivativeCoefficientProductL2_memWkpChart g X hframe horth u v _ (hu v)

private theorem delta_mem [NeZero (Module.finrank ℝ E)] {k m : ℕ}
    (u : FrameH1 g X (k + 1))
    (hu : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ)) :
    FormH1.delta g (k + 1)
        (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) u) ∈
      formSobolev g X hframe horth k m := by
  rw [delta_eq_coframe_products]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro v _
  exact codifferentialCoefficientProductL2_memWkpChart g X hframe horth u v _ (hu v)

/-- The actual ordinary-versus-prime Hodge correction loses only one Sobolev derivative. -/
theorem ordinaryPrimeCorrectionL2_memWkpChart [NeZero (Module.finrank ℝ E)]
    {k m : ℕ} (u : FrameH1 g X (k + 1))
    (hu : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ)) :
    ∀ w : Fin (k + 1) → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth (k + 1) w
        (ordinaryPrimeCorrectionL2 g X hframe horth D hD ht hT k u) : M → ℝ) := by
  have hvalue : FrameH1.value g X (k + 1) u ∈
      formSobolev g X hframe horth (k + 1) m := fun v => (hu v).le_succ
  change ordinaryPrimeCorrectionL2 g X hframe horth D hD ht hT k u ∈
    formSobolev g X hframe horth (k + 1) m
  simp only [ordinaryPrimeCorrectionL2, _root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · apply Submodule.add_mem
      · simp only [coframeExteriorErrorCodifferentialL2, _root_.smul_apply, _root_.sum_apply]
        apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro v _
        exact codifferentialCoefficientProductL2_memWkpChart g X hframe horth u v _ (hu v)
      · simp only [coframeCodifferentialErrorExteriorL2, _root_.smul_apply, _root_.sum_apply]
        apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro v _
        exact exteriorDerivativeCoefficientProductL2_memWkpChart g X hframe horth u v _ (hu v)
    · rw [exterior_error_eq]
      apply error_sum_adjoint_mem g X hframe horth
      apply Submodule.sub_mem
      · exact d_mem g X hframe horth D hD ht hT u hu
      · exact error_sum_mem g X hframe horth _ _ hvalue
  · rw [codifferential_error_eq]
    apply error_sum_adjoint_mem g X hframe horth
    apply Submodule.sub_mem
    · exact delta_mem g X hframe horth D hD ht hT u hu
    · exact error_sum_mem g X hframe horth _ _ hvalue

/-- The actual scalar resolvent source inherits order m from forcing and order m+1 coefficients. -/
theorem hodgeScalarResolventSource_memWkpChart [NeZero (Module.finrank ℝ E)]
    {k m : ℕ} (F : FormL2 g (k + 1)) (u : FrameH1 g X (k + 1))
    (hF : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth (k + 1) v F : M → ℝ))
    (hu : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) (m + 1) 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ))
    (v : Fin (k + 1) → ι) : MemWkpChart (I := I) m 2
      (hodgeScalarResolventSource g X hframe horth D hD ht hT v F u : M → ℝ) := by
  change zeroFormL2ToLp g
    (((zeroFormL2LpEquiv g).symm (H1ComplToLp g (coefficientH1 g X hframe horth (k + 1) v u)) -
      primeScalarRemainderL2 g X k v u -
      (scalarMultiplyL2 g (coefficientRepresenter g X (k + 1) v)).adjoint
        (ordinaryPrimeCorrectionL2 g X hframe horth D hD ht hT k u)) +
      (scalarMultiplyL2 g (coefficientRepresenter g X (k + 1) v)).adjoint F) ∈ scalarSobolev g m
  simp only [map_add, map_sub]
  apply Submodule.add_mem
  · apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · apply scalar_inverse_mem g
        rw [coefficientH1_value]
        exact (hu v).le_succ
      · exact primeScalarRemainderL2_memWkpChart g X hframe horth u hu v
    · apply adjoint_mem g X hframe horth
      exact ordinaryPrimeCorrectionL2_memWkpChart g X hframe horth D hD ht hT u hu
  · exact adjoint_mem g X hframe horth _ F hF
end DifferentialGeometry.Geometry.Hodge.Frame
