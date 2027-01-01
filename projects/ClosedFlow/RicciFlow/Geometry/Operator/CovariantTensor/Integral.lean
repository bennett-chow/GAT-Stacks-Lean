/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bundle.Integral
import RicciFlow.Geometry.Metric.TensorCoordinates
import RicciFlow.Geometry.Operator.CovariantTensor.Product
import RicciFlow.Geometry.Operator.Gradient.ParametricRegularity
import RicciFlow.Analysis.Integration.ManifoldDerivative
/-! # Covariant differentiation of actual tensor integrals

A jointly smooth tensor family over a compact sample space has a smooth actual
fiber integral. The canonical first and second Levi-Civita derivatives and the
rough Laplacian commute with this fixed measure. Every exchanged scalar integral
is proved integrable. The second derivative differentiates every slot, including
the first derivative slot. No tensor evolution or kernel existence is assumed.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.TensorLieDeriv
namespace RicciFlow.Geometry.Operator
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
/-- The canonical tensor norm supplies the continuous extended norm for fiber integration. -/
private local instance tensorFiberENorm (q : ℕ) (x : M) : ContinuousENorm (Tensor0SSpace q I x) :=
  @SeminormedAddGroup.toContinuousENorm _
    (@SeminormedAddCommGroup.toSeminormedAddGroup _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ (tensor0SSpaceNormedAddCommGroup q x)))
variable {s : ℕ} (A : N → Tensor0SField (I := I) (M := M) ∞ s)
  (hA : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
    (fun p : N × M => (⟨p.2, A p.1 p.2⟩ :
      TotalSpace (Tensor0SModel s ℝ E) (fun x => Tensor0SSpace s I x))))
include hA
omit [T2Space M] [IsManifold J ∞ N] in
/-- Evaluating a jointly smooth tensor family on smooth slots preserves joint smoothness. -/
theorem contMDiff_tensorFamily_eval
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiff (J.prod I) 𝓘(ℝ) ∞
      (fun p : N × M => A p.1 p.2 (fun i => V i p.2)) := by
  intro p
  exact TensorMultilinear.contMDiffWithinAt_section_apply_base s Prod.snd
    contMDiffAt_snd (fun q : N × M => A q.1 q.2) (hA p)
    (fun i q => V i q.2) (fun i => (V i).contMDiff.contMDiffAt.comp p contMDiffAt_snd)

variable [I.Boundaryless] [CompactSpace N] [T2Space N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

/-- The smooth tensor field obtained by Bochner integration in each actual fiber. -/
def tensorFieldIntegral (μ : Measure N) [IsFiniteMeasure μ] :
    Tensor0SField (I := I) (M := M) ∞ s :=
  ⟨fun x => ∫ y, A y x ∂μ, by
    rw [← contMDiffOn_univ]
    apply @RicciFlow.Bundle.contMDiffOn_integral_section
      E H M F G N (Tensor0SModel s ℝ E) _ _ _ I _ _ _ _ _ J _ _ _ _ _ _
      (fun x : M => Tensor0SSpace s I x)
      (fun x => tensor0SSpaceNormedAddCommGroup s x)
      (fun x => tensor0SSpaceNormedSpace s x)
      (tensor0SBundleTopology s) (tensor0SBundleFiber s)
      (tensor0SBundle_vector s) (tensor0SBundle_smooth ∞ s)
      _ _ _ _ _ _ _ univ isOpen_univ μ _ (fun x y => A y x)
    simpa only [univ_prod_univ, Function.comp_def, id_eq] using
      (hA.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn⟩

omit [T2Space M] [IsManifold J ∞ N] [I.Boundaryless] [T2Space N] [SecondCountableTopology N] in
/-- Each actual tensor fiber slice is integrable for a compact finite sample. -/
theorem tensorFamily_integrable (μ : Measure N) [IsFiniteMeasure μ] (x : M) :
    Integrable (fun y => A y x) μ := by
  apply @RicciFlow.Bundle.integrable_fiber_slice M M N (Tensor0SModel s ℝ E)
    _ _ _ _ _ _ _ (fun x : M => Tensor0SSpace s I x)
    (fun x => tensor0SSpaceNormedAddCommGroup s x)
    (tensor0SBundleTopology s) (tensor0SBundleFiber s)
    univ μ _ id (fun z y => A y z) _ x (mem_univ x)
  simpa only [univ_prod_univ, Function.comp_def, id_eq] using
    (hA.comp (contMDiff_snd.prodMk contMDiff_fst)).continuous.continuousOn

omit [T2Space M] in
/-- Evaluation on any tuple of tangent vectors commutes with the actual tensor integral. -/
theorem tensorFieldIntegral_apply (μ : Measure N) [IsFiniteMeasure μ]
    (x : M) (slots : Fin s → TangentSpace I x) :
    tensorFieldIntegral A hA μ x slots = ∫ y, A y x slots ∂μ := by
  let L : Tensor0SSpace s I x →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => TangentSpace I x) ℝ slots).comp
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).toContinuousLinearMap
  exact (L.integral_comp_comm (tensorFamily_integrable A hA μ x)).symm
omit hA [I.Boundaryless] [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem nabla_smooth_eval
    (heval : ∀ V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
      ContMDiff (J.prod I) 𝓘(ℝ) ∞ (fun p : N × M => A p.1 p.2 (fun i => V i p.2)))
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiff (J.prod I) 𝓘(ℝ) ∞
      (fun p : N × M => metricNabla0S g (A p.1) p.2
        (Fin.cons (X p.2) (fun i => V i p.2))) := by
  classical
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
    { contMDiff := metricCov_smooth g isOpen_univ }
  let W (i : Fin s) := Function.update V i (covSection (LeviCivita g) hcov X (V i))
  have hf := heval V
  have hd : ContMDiff (J.prod I) 𝓘(ℝ) ∞
      (fun p : N × M => mvfderiv I
        (fun z => A p.1 z (fun i => V i z)) p.2 (X p.2)) := by
    intro p
    exact RicciFlow.Geometry.Metric.Parameter.contMDiffAt_partial_mvfderiv_apply
      (IP := J) (f := fun y z => A y z (fun i => V i z)) (p := p)
      (hf p) X.contMDiff.contMDiffAt
  have hc (i : Fin s) := heval (W i)
  have he : (fun p : N × M => metricNabla0S g (A p.1) p.2
        (Fin.cons (X p.2) (fun i => V i p.2))) =
      (fun p : N × M => mvfderiv I (fun z => A p.1 z (fun i => V i z)) p.2 (X p.2) -
        ∑ i, A p.1 p.2 (fun j => W i j p.2)) := by
    funext p
    rw [(metricNabla0S_realizes g (A p.1)).eval_smooth_slots X V p.2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext j
    by_cases hj : j = i
    · subst j
      simp only [W, Function.update_self, covSection_apply]
    · simp only [W, Function.update_of_ne hj]
  rw [he]
  exact hd.sub (contMDiff_finsetSum fun i _ => hc i)


omit [I.Boundaryless] [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] in
/-- The canonical metric derivative evaluated on smooth slots is jointly smooth. -/
theorem contMDiff_metricNabla_eval
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiff (J.prod I) 𝓘(ℝ) ∞
      (fun p : N × M => metricNabla0S g (A p.1) p.2
        (Fin.cons (X p.2) (fun i => V i p.2))) :=
  nabla_smooth_eval A (contMDiff_tensorFamily_eval A hA) g X V

omit hA [I.Boundaryless] [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem nabla_smooth_slots
    (heval : ∀ V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
      ContMDiff (J.prod I) 𝓘(ℝ) ∞ (fun p : N × M => A p.1 p.2 (fun i => V i p.2)))
    (g : SmoothRiemannianMetric I M)
    (V : Fin (s + 1) → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiff (J.prod I) 𝓘(ℝ) ∞
      (fun p : N × M => metricNabla0S g (A p.1) p.2 (fun i => V i p.2)) := by
  have h := nabla_smooth_eval A heval g (V 0) (fun i => V i.succ)
  convert h using 1
  ext p
  congr 1
  ext i
  cases i using Fin.cases <;> rfl

omit hA in
private theorem nabla_integral_eval
    (T : Tensor0SField (I := I) (M := M) ∞ s)
    (heval : ∀ V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
      ContMDiff (J.prod I) 𝓘(ℝ) ∞ (fun p : N × M => A p.1 p.2 (fun i => V i p.2)))
    (μ : Measure N) [IsFiniteMeasure μ]
    (hT : ∀ x slots, T x slots = ∫ y, A y x slots ∂μ)
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    metricNabla0S g T x (Fin.cons (X x) (fun i => V i x)) =
      ∫ y, metricNabla0S g (A y) x (Fin.cons (X x) (fun i => V i x)) ∂μ := by
  classical
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
    { contMDiff := metricCov_smooth g isOpen_univ }
  let W (i : Fin s) := Function.update V i (covSection (LeviCivita g) hcov X (V i))
  have hf := heval V
  have hd : ContMDiff (J.prod I) 𝓘(ℝ) ∞
      (fun p : N × M => mvfderiv I
        (fun z => A p.1 z (fun i => V i z)) p.2 (X p.2)) := by
    intro p
    exact RicciFlow.Geometry.Metric.Parameter.contMDiffAt_partial_mvfderiv_apply
      (IP := J) (f := fun y z => A y z (fun i => V i z)) (p := p)
      (hf p) X.contMDiff.contMDiffAt
  have hdi : Integrable (fun y => mvfderiv I
      (fun z => A y z (fun i => V i z)) x (X x)) μ :=
    (hd.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hci (i : Fin s) : Integrable (fun y => A y x
      (Function.update (fun j => V j x) i ((LeviCivita g (V i) x) (X x)))) μ := by
    have hc0 := (heval (W i)).continuous.comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : N => x)))
    have hc := hc0.integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    have he : (fun y => A y x (Function.update (fun j => V j x) i
        ((LeviCivita g (V i) x) (X x)))) = (fun y => A y x (fun j => W i j x)) := by
      funext y
      congr 1
      ext j
      by_cases hj : j = i
      · subst j
        simp only [W, Function.update_self, covSection_apply]
      · simp only [W, Function.update_of_ne hj]
    rw [he]
    exact hc
  rw [(metricNabla0S_realizes g T).eval_smooth_slots X V x]
  simp_rw [hT]
  have hD := MeasureTheory.SmoothIntegral.mfderiv_integral_of_contMDiff μ
    (fun z y => A y z (fun i => V i z))
    ((hf.comp (contMDiff_snd.prodMk contMDiff_fst)).of_le (by norm_num)) x (X x)
  change mvfderiv I (fun z => ∫ y, A y z (fun i => V i z) ∂μ) x (X x) =
    ∫ y, mvfderiv I (fun z => A y z (fun i => V i z)) x (X x) ∂μ at hD
  rw [hD, ← integral_finsetSum Finset.univ (fun i _ => hci i), ← integral_sub hdi
    (integrable_finsetSum Finset.univ (fun i _ => hci i))]
  apply integral_congr_ae
  filter_upwards with y
  exact ((metricNabla0S_realizes g (A y)).eval_smooth_slots X V x).symm

omit hA in
private theorem nabla_integral
    (T : Tensor0SField (I := I) (M := M) ∞ s)
    (heval : ∀ V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
      ContMDiff (J.prod I) 𝓘(ℝ) ∞ (fun p : N × M => A p.1 p.2 (fun i => V i p.2)))
    (μ : Measure N) [IsFiniteMeasure μ]
    (hT : ∀ x slots, T x slots = ∫ y, A y x slots ∂μ)
    (g : SmoothRiemannianMetric I M) (x : M) (slots : Fin (s + 1) → TangentSpace I x) :
    metricNabla0S g T x slots = ∫ y, metricNabla0S g (A y) x slots ∂μ := by
  classical
  choose W hW using fun i => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots i)
  have he := nabla_integral_eval A T heval μ hT g (W 0) (fun i => W i.succ) x
  have hs : Fin.cons (slots 0) (fun i => slots i.succ) = slots := by
    ext i
    cases i using Fin.cases <;> rfl
  simpa only [hW, hs] using he

/-- The actual first covariant derivative commutes with the fixed sample integral. -/
theorem metricNabla_tensorFieldIntegral
    (μ : Measure N) [IsFiniteMeasure μ] (g : SmoothRiemannianMetric I M)
    (x : M) (slots : Fin (s + 1) → TangentSpace I x) :
    metricNabla0S g (tensorFieldIntegral A hA μ) x slots =
      ∫ y, metricNabla0S g (A y) x slots ∂μ :=
  nabla_integral A (tensorFieldIntegral A hA μ) (contMDiff_tensorFamily_eval A hA)
    μ (tensorFieldIntegral_apply A hA μ) g x slots

/-- The actual second covariant derivative commutes with the fixed sample integral. -/
theorem metricNabla2_tensorFieldIntegral
    (μ : Measure N) [IsFiniteMeasure μ] (g : SmoothRiemannianMetric I M)
    (x : M) (slots : Fin (s + 2) → TangentSpace I x) :
    metricNabla0S g (metricNabla0S g (tensorFieldIntegral A hA μ)) x slots =
      ∫ y, metricNabla0S g (metricNabla0S g (A y)) x slots ∂μ := by
  apply nabla_integral (J := J) (fun y => metricNabla0S g (A y))
    (metricNabla0S g (tensorFieldIntegral A hA μ)) _ μ
    (metricNabla_tensorFieldIntegral A hA μ g) g x slots
  intro V
  have h := contMDiff_metricNabla_eval A hA g (V 0) (fun i => V i.succ)
  convert h using 1
  ext p
  congr 1
  ext i
  cases i using Fin.cases <;> rfl

omit [I.Boundaryless] in
/-- Each scalar evaluation of the genuine second covariant derivative is integrable. -/
theorem metricNabla2_tensorFamily_eval_integrable
    (μ : Measure N) [IsFiniteMeasure μ] (g : SmoothRiemannianMetric I M)
    (x : M) (slots : Fin (s + 2) → TangentSpace I x) :
    Integrable (fun y => metricNabla0S g (metricNabla0S g (A y)) x slots) μ := by
  classical
  choose V hV using fun i => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots i)
  have h := nabla_smooth_slots (J := J) (fun y => metricNabla0S g (A y))
    (nabla_smooth_slots A (contMDiff_tensorFamily_eval A hA) g) g V
  have hc := h.continuous.comp
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : N => x)))
  have hi := hc.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  simpa only [Function.comp_def, id_eq, hV] using hi

/-- The actual rough Levi-Civita Laplacian commutes with the fixed sample integral. -/
theorem roughLap_tensorFieldIntegral
    (μ : Measure N) [IsFiniteMeasure μ] (g : SmoothRiemannianMetric I M)
    (x : M) (slots : Fin s → TangentSpace I x) :
    roughLap0SField g (tensorFieldIntegral A hA μ) x slots =
      ∫ y, roughLap0SField g (A y) x slots ∂μ := by
  classical
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have ht (C : Tensor0SField (I := I) (M := M) ∞ s) :
      roughLap0SField g C x slots =
        ∑ i, metricNabla0S g (metricNabla0S g C) x
          (Fin.cons (B i) (Fin.cons (B i) slots)) := by
    rw [roughLap0SField_apply, roughLap0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis g B _
        (metricInverseInBasis_of_orthonormal g B hB)]
    unfold metricTrace0S2InBasis
    simp only [identityInvMetric,
      DifferentialGeometry.Tensor0SBundle.diagonalInvMetric, ite_mul, one_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  simp_rw [ht, metricNabla2_tensorFieldIntegral]
  exact (integral_finsetSum Finset.univ (fun i _ =>
    metricNabla2_tensorFamily_eval_integrable A hA μ g x _)).symm
omit [I.Boundaryless] in
/-- Each scalar evaluation of the genuine rough Laplacian is integrable over compact samples. -/
theorem roughLap_tensorFamily_eval_integrable
    (μ : Measure N) [IsFiniteMeasure μ] (g : SmoothRiemannianMetric I M)
    (x : M) (slots : Fin s → TangentSpace I x) :
    Integrable (fun y => roughLap0SField g (A y) x slots) μ := by
  classical
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have ht (C : Tensor0SField (I := I) (M := M) ∞ s) :
      roughLap0SField g C x slots =
        ∑ i, metricNabla0S g (metricNabla0S g C) x
          (Fin.cons (B i) (Fin.cons (B i) slots)) := by
    rw [roughLap0SField_apply, roughLap0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis g B _
        (metricInverseInBasis_of_orthonormal g B hB)]
    unfold metricTrace0S2InBasis
    simp only [identityInvMetric,
      DifferentialGeometry.Tensor0SBundle.diagonalInvMetric, ite_mul, one_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  simp_rw [ht]
  exact integrable_finsetSum Finset.univ fun i _ =>
    metricNabla2_tensorFamily_eval_integrable A hA μ g x _

end RicciFlow.Geometry.Operator
