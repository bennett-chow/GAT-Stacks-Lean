/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCoreDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Native vector H¹ transport between controlled physical metrics

The same compact tangent fields extend to canonical native completion maps.
Vector H¹ bounds use both metric comparison and the actual Levi-Civita difference.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle

section Fiber
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma hom_apply_bound (D : MetricFiberData V) (A : V →ₗ[ℝ] V) (x : V) :
    D.inner (A x) (A x) ≤ (MetricFiberData.hom D D).inner A A * D.inner x x := by
  classical
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  let b := stdOrthonormalBasis ℝ V
  have hn : ‖A x‖ ≤ ∑ i, ‖inner ℝ (b i) x‖ * ‖A (b i)‖ := by
    calc
      ‖A x‖ = ‖∑ i, inner ℝ (b i) x • A (b i)‖ := by
        have hx := congrArg A (b.sum_repr' x)
        simp only [map_sum, map_smul] at hx
        rw [hx]
      _ ≤ ∑ i, ‖inner ℝ (b i) x • A (b i)‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖inner ℝ (b i) x‖) (fun i => ‖A (b i)‖)
  rw [b.sum_sq_norm_inner_right] at hs
  have he : (MetricFiberData.hom D D).inner A A = ∑ i, ‖A (b i)‖ ^ 2 := by
    rw [MetricFiberData.hom_inner, MetricFiberData.metric_adjoint_eq_adjoint,
      MetricFiberData.trace_adjoint_comp_eq_sum_inner]
    simp only [real_inner_self_eq_norm_sq, b]
  rw [he, ← D.toCore_inner, ← D.toCore_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr hn
  nlinarith only [hs, hsq]

private lemma metric_basis (D : MetricFiberData V) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      (∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ A : V →ₗ[ℝ] V, (MetricFiberData.hom D D).inner A A =
        ∑ i, D.inner (A (b i)) (A (b i)) := by
  classical
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  let b := stdOrthonormalBasis ℝ V
  refine ⟨b.toBasis, ?_, ?_⟩
  · intro i j
    rw [← D.toCore_inner]
    exact b.inner_eq_ite i j
  · intro A
    rw [MetricFiberData.hom_inner, MetricFiberData.metric_adjoint_eq_adjoint,
      MetricFiberData.trace_adjoint_comp_eq_sum_inner]
    rfl

private lemma metric_sub_bound (D : MetricFiberData V) (u v : V) :
    D.inner u u ≤ 2 * (D.inner v v + D.inner (u - v) (u - v)) := by
  have hp := D.inner_nonneg (u - (2 : ℝ) • v)
  have hc := D.inner_comm u v
  simp only [MetricFiberData.inner, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at *
  nlinarith

private lemma hom_comparison (D H : MetricFiberData V) (C K : ℝ) (hC : 0 ≤ C)
    (hDH : ∀ v, H.inner v v ≤ C * D.inner v v)
    (hHD : ∀ v, D.inner v v ≤ C * H.inner v v)
    (A B : V →ₗ[ℝ] V) (X : V)
    (hdiff : ∀ v, D.inner (B v - A v) (B v - A v) ≤
      K ^ 2 * D.inner X X * D.inner v v) :
    (MetricFiberData.hom H H).inner B B ≤
      2 * (Module.finrank ℝ V : ℝ) * C ^ 2 *
        ((MetricFiberData.hom D D).inner A A + K ^ 2 * D.inner X X) := by
  classical
  obtain ⟨b, hb, hsum⟩ := metric_basis H
  rw [hsum]
  let F := (MetricFiberData.hom D D).inner A A + K ^ 2 * D.inner X X
  have hF : 0 ≤ F := add_nonneg ((MetricFiberData.hom D D).inner_nonneg A)
    (mul_nonneg (sq_nonneg K) (D.inner_nonneg X))
  have hterm (i : Fin (Module.finrank ℝ V)) :
      H.inner (B (b i)) (B (b i)) ≤ 2 * C ^ 2 * F := by
    have hv : D.inner (b i) (b i) ≤ C := by simpa only [hb, ite_true, mul_one] using hHD (b i)
    have ha := hom_apply_bound D A (b i)
    have hd := hdiff (b i)
    have htri := metric_sub_bound D (B (b i)) (A (b i))
    have hlow : D.inner (B (b i)) (B (b i)) ≤ 2 * F * D.inner (b i) (b i) := by
      dsimp [F]
      nlinarith only [ha, hd, htri]
    calc
      _ ≤ C * D.inner (B (b i)) (B (b i)) := hDH _
      _ ≤ C * (2 * F * D.inner (b i) (b i)) := mul_le_mul_of_nonneg_left hlow hC
      _ ≤ C * (2 * F * C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (by positivity)) hC
      _ = _ := by ring
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ V), 2 * C ^ 2 * F := Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp [F]; ring

end Fiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform bounds on the actual Levi-Civita difference in both physical metrics. -/
def VectorConnectionBound (g h : SmoothRiemannianMetric I M) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (x : M) (v w : TangentSpace I x),
    let A := CovariantDerivative.difference (LeviCivita h) (LeviCivita g) x v w
    g.inner x A A ≤ K ^ 2 * g.inner x v v * g.inner x w w ∧
    h.inner x A A ≤ K ^ 2 * h.inner x v v * h.inner x w w

private abbrev mass (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :=
  g.inner x (U.val x) (V.val x)

private abbrev energy (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :=
  (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun U.val x).toLinearMap ((LeviCivita g).toFun V.val x).toLinearMap

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma energy_nonneg (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :
    0 ≤ energy g U U x := (MetricFiberData.hom _ _).inner_nonneg _

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma derivative_difference (g h : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M)
    (w : TangentSpace I x) :
    CovariantDerivative.difference (LeviCivita h) (LeviCivita g) x (U.val x) w =
      (LeviCivita h).toFun U.val x w - (LeviCivita g).toFun U.val x w := by
  unfold CovariantDerivative.difference
  rw [IsCovariantDerivativeOn.difference_apply _ _ (by trivial)
    (U.val.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt]
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma energy_comparison (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :
    energy h U U x ≤ 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 *
      (energy g U U x + K ^ 2 * mass g U U x) := by
  apply hom_comparison (tangentMetricData g x).metric (tangentMetricData h x).metric
    C K (by linarith [hb.1])
  · intro v
    exact (hb.2 x (mem_univ x) v).2
  · intro v
    exact ((metricUniformEquivalentOn_symm hb).2 x (mem_univ x) v).2
  · intro w
    simp only [TangentMetricData.inner_eq]
    simpa only [derivative_difference, ContinuousLinearMap.coe_coe] using (hA.2 x (U.val x) w).1

omit [I.Boundaryless] in
private lemma metric_volume_le {g h : SmoothRiemannianMetric I M} {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    riemannianVolumeMeasure I M h ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • riemannianVolumeMeasure I M g :=
  volumeMeasure_le g h (lt_of_lt_of_le zero_lt_one hb.1) (fun x v => (hb.2 x (mem_univ x) v).2)

/-- The compact rank-(1,0) tensor is unchanged when its measuring metric changes. -/
def vectorL2MetricCore (g h : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 0) :
    SmoothCcTensor h 1 0 := ⟨S.toSection, S.hasCompactSupport⟩

/-- The same compact tensor is retained in the native first Sobolev core. -/
def vectorH1MetricCore (g h : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 1 0) :
    SmoothCcTensorH1 h 1 0 := ⟨vectorL2MetricCore g h S.toCcTensor⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma core_tangent (g h : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorL2MetricCore g h (compactTangentTensorEquiv g U) = compactTangentTensorEquiv h U := rfl

omit [I.Boundaryless] in
private lemma core_l2_norm (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖compactTangentTensorEquiv g U‖ ^ 2 = ∫ x, mass g U U x ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq]
  have he := inner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  simpa only [UniformSpace.Completion.inner_coe, compactTangentTensorEquiv_apply, mass,
    Submodule.coe_subtype] using he

private lemma core_h1_norm (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖(⟨compactTangentTensorEquiv g U⟩ : SmoothCcTensorH1 g 1 0)‖ ^ 2 =
      (∫ x, mass g U U x ∂riemannianVolumeMeasure I M g) +
        ∫ x, energy g U U x ∂riemannianVolumeMeasure I M g := by
  have he := inner_vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  simpa only [smoothToTensorH1Compl_apply, UniformSpace.Completion.inner_coe,
    real_inner_self_eq_norm_sq, vectorCoreToTensorH1, compactTangentTensorEquiv_apply,
    mass, energy, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk] using he

omit [I.Boundaryless] in
private lemma integrable_mass (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (mass g U V) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V

private lemma integrable_energy (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (energy g U V) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V

omit [I.Boundaryless] in
private lemma core_l2_bound (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (S : SmoothCcTensor g 1 0) :
    ‖vectorL2MetricCore g h S‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖S‖ ^ 2 := by
  obtain ⟨U, rfl⟩ := (compactTangentTensorEquiv g).surjective S
  rw [core_tangent, core_l2_norm, core_l2_norm]
  let V := Real.sqrt (C ^ Module.finrank ℝ E)
  have hhg : Integrable (mass h U U) (riemannianVolumeMeasure I M g) :=
    ((integrable_mass h U U).smul_measure ENNReal.ofReal_ne_top).mono_measure
      (metric_volume_le (metricUniformEquivalentOn_symm hb))
  have hvol := integral_mono_measure (metric_volume_le hb)
    (ae_of_all _ (fun x => metric_inner_self_nonneg h x _))
    (hhg.smul_measure ENNReal.ofReal_ne_top)
  have hsp : (∫ x, mass h U U x ∂riemannianVolumeMeasure I M g) ≤
      C * ∫ x, mass g U U x ∂riemannianVolumeMeasure I M g := by
    rw [← integral_const_mul]
    exact integral_mono hhg ((integrable_mass g U U).const_mul C)
      (fun x => (hb.2 x (mem_univ x) (U.val x)).2)
  have he := hvol.trans (by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      smul_eq_mul] using mul_le_mul_of_nonneg_left hsp (Real.sqrt_nonneg (C ^ Module.finrank ℝ E)))
  simpa only [mul_assoc] using he

private lemma core_h1_bound (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (S : SmoothCcTensorH1 g 1 0) :
    ‖vectorH1MetricCore g h S‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) *
        (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + K ^ 2)) * ‖S‖ ^ 2 := by
  obtain ⟨U, hU⟩ := (compactTangentTensorEquiv g).surjective S.toCcTensor
  have hS : S = ⟨compactTangentTensorEquiv g U⟩ := by
    apply SmoothCcTensorH1.ext
    exact hU.symm
  rw [hS]
  change ‖(⟨compactTangentTensorEquiv h U⟩ : SmoothCcTensorH1 h 1 0)‖ ^ 2 ≤ _
  rw [core_h1_norm, core_h1_norm]
  let F := 2 * (Module.finrank ℝ E : ℝ) * C ^ 2
  let Q := C + F * (1 + K ^ 2)
  have hC : 0 ≤ C := by linarith [hb.1]
  have hF : 0 ≤ F := by positivity
  have hmi := integrable_mass g U U
  have hei := integrable_energy g U U
  have hmh := integrable_mass h U U
  have heh := integrable_energy h U U
  have hcross := ((hmh.add heh).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (metric_volume_le (metricUniformEquivalentOn_symm hb))
  have hvol := integral_mono_measure (metric_volume_le hb)
    (ae_of_all _ (fun x => add_nonneg (metric_inner_self_nonneg h x _) (energy_nonneg h U x)))
    (hcross.smul_measure ENNReal.ofReal_ne_top)
  have hsp : (∫ x, mass h U U x + energy h U U x ∂riemannianVolumeMeasure I M g) ≤
      Q * ∫ x, mass g U U x + energy g U U x ∂riemannianVolumeMeasure I M g := by
    rw [← integral_const_mul]
    apply integral_mono hcross ((hmi.add hei).const_mul Q)
    intro x
    have hm0 := metric_inner_self_nonneg g x (U.val x)
    have he0 := energy_nonneg g U x
    have hm := (hb.2 x (mem_univ x) (U.val x)).2
    have he := energy_comparison g h hb hA U x
    have hsum : mass g U U x + K ^ 2 * energy g U U x ≥ 0 :=
      add_nonneg hm0 (mul_nonneg (sq_nonneg K) he0)
    have hnon := mul_nonneg hF hsum
    have hce := mul_nonneg hC he0
    dsimp [Q, F, mass] at *
    nlinarith only [hm, he, hnon, hce]
  have he := hvol.trans (by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      smul_eq_mul] using mul_le_mul_of_nonneg_left hsp (Real.sqrt_nonneg (C ^ Module.finrank ℝ E)))
  rw [integral_add hmh heh, integral_add hmi hei] at he
  simpa only [Q, F, mul_assoc] using he

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma connection_difference_neg (g h : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    CovariantDerivative.difference (LeviCivita g) (LeviCivita h) x v w =
      -CovariantDerivative.difference (LeviCivita h) (LeviCivita g) x v w := by
  obtain ⟨U, hU⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x v
  rw [← hU]
  unfold CovariantDerivative.difference
  rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) U.mdifferentiableAt,
    IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) U.mdifferentiableAt]
  simp only [sub_apply]
  abel

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Reversing the two connections preserves the same physical bound. -/
theorem VectorConnectionBound.symm {g h : SmoothRiemannianMetric I M} {K : ℝ}
    (hA : VectorConnectionBound g h K) : VectorConnectionBound h g K := by
  refine ⟨hA.1, ?_⟩
  intro x v w
  dsimp
  rw [connection_difference_neg]
  simp only [map_neg, neg_apply, neg_neg]
  exact ⟨(hA.2 x v w).2, (hA.2 x v w).1⟩

private def coreL2Linear (g h : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 1 0 →ₗ[ℝ] SmoothCcTensor h 1 0 where
  toFun := vectorL2MetricCore g h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coreH1Linear (g h : SmoothRiemannianMetric I M) :
    SmoothCcTensorH1 g 1 0 →ₗ[ℝ] SmoothCcTensorH1 h 1 0 where
  toFun := vectorH1MetricCore g h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coreL2Continuous (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 h :=
  ((UniformSpace.Completion.toComplL : SmoothCcTensor h 1 0 →L[ℝ] TensorL2 1 0 h).toLinearMap.comp
    (coreL2Linear g h)).mkContinuous
    (Real.sqrt (Real.sqrt (C ^ Module.finrank ℝ E) * C)) (by
      intro S
      change ‖(vectorL2MetricCore g h S : TensorL2 1 0 h)‖ ≤ _
      rw [UniformSpace.Completion.norm_coe]
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hb.1]))]
      exact core_l2_bound g h hb S)

private def coreH1Continuous (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K) :
    SmoothCcTensorH1 g 1 0 →L[ℝ] TensorH1Compl h 1 0 :=
  ((smoothToTensorH1Compl h 1 0).toLinearMap.comp (coreH1Linear g h)).mkContinuous
    (Real.sqrt (Real.sqrt (C ^ Module.finrank ℝ E) *
      (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + K ^ 2)))) (by
      intro S
      change ‖smoothToTensorH1Compl h 1 0 (vectorH1MetricCore g h S)‖ ≤ _
      rw [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      have hC : 0 ≤ C := by linarith [hb.1]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact core_h1_bound g h hb hA S)

private def l2Map (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 h := (coreL2Continuous g h hb).fromCompletion

private def h1Map (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K) :
    TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl h 1 0 := (coreH1Continuous g h hb hA).fromCompletion

omit [I.Boundaryless] in
private lemma l2Map_core (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (S : SmoothCcTensor g 1 0) :
    l2Map g h hb (S : TensorL2 1 0 g) = (vectorL2MetricCore g h S : TensorL2 1 0 h) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ S

private lemma h1Map_core (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (S : SmoothCcTensorH1 g 1 0) :
    h1Map g h hb hA (smoothToTensorH1Compl g 1 0 S) =
      smoothToTensorH1Compl h 1 0 (vectorH1MetricCore g h S) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ S

omit [I.Boundaryless] in
private lemma l2Map_inverse (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (a : TensorL2 1 0 g) :
    l2Map h g (metricUniformEquivalentOn_symm hb) (l2Map g h hb a) = a := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq ((l2Map h g _).continuous.comp (l2Map g h hb).continuous) continuous_id) ?_
  intro S
  rw [l2Map_core, l2Map_core]
  rfl

private lemma h1Map_inverse (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (a : TensorH1Compl g 1 0) :
    h1Map h g (metricUniformEquivalentOn_symm hb) hA.symm (h1Map g h hb hA a) = a := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq ((h1Map h g _ _).continuous.comp (h1Map g h hb hA).continuous) continuous_id) ?_
  intro S
  rw [← smoothToTensorH1Compl_apply, h1Map_core, h1Map_core]
  rfl

/-- Canonical transport of native vector L² completions, determined by the same tangent core. -/
def vectorL2MetricEquiv (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    TensorL2 1 0 g ≃L[ℝ] TensorL2 1 0 h where
  toLinearMap := (l2Map g h hb).toLinearMap
  invFun := l2Map h g (metricUniformEquivalentOn_symm hb)
  left_inv := l2Map_inverse g h hb
  right_inv := l2Map_inverse h g (metricUniformEquivalentOn_symm hb)
  continuous_toFun := (l2Map g h hb).continuous
  continuous_invFun := (l2Map h g (metricUniformEquivalentOn_symm hb)).continuous

/-- Canonical native vector H¹ transport with genuine Levi-Civita difference control. -/
def vectorH1MetricEquiv (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K) :
    TensorH1Compl g 1 0 ≃L[ℝ] TensorH1Compl h 1 0 where
  toLinearMap := (h1Map g h hb hA).toLinearMap
  invFun := h1Map h g (metricUniformEquivalentOn_symm hb) hA.symm
  left_inv := h1Map_inverse g h hb hA
  right_inv := h1Map_inverse h g (metricUniformEquivalentOn_symm hb) hA.symm
  continuous_toFun := (h1Map g h hb hA).continuous
  continuous_invFun := (h1Map h g (metricUniformEquivalentOn_symm hb) hA.symm).continuous

omit [I.Boundaryless] in
/-- The L² equivalence retains the identical compact tensor section. -/
theorem vectorL2MetricEquiv_core (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (S : SmoothCcTensor g 1 0) :
    vectorL2MetricEquiv g h hb (S : TensorL2 1 0 g) =
      (vectorL2MetricCore g h S : TensorL2 1 0 h) := l2Map_core g h hb S

/-- The H¹ equivalence retains the identical compact tensor section. -/
theorem vectorH1MetricEquiv_core (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (S : SmoothCcTensorH1 g 1 0) :
    vectorH1MetricEquiv g h hb hA (smoothToTensorH1Compl g 1 0 S) =
      smoothToTensorH1Compl h 1 0 (vectorH1MetricCore g h S) := h1Map_core g h hb hA S

omit [I.Boundaryless] in
/-- Compatibility with the existing canonical compact tangent L² lift. -/
theorem vectorL2MetricEquiv_tangent (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorL2MetricEquiv g h hb (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
      (compactTangentTensorEquiv h U : TensorL2 1 0 h) := vectorL2MetricEquiv_core g h hb _

/-- Compatibility with the existing canonical compact tangent H¹ lift. -/
theorem vectorH1MetricEquiv_tangent (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorH1MetricEquiv g h hb hA (smoothToTensorH1Compl g 1 0
      (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support U)) =
      smoothToTensorH1Compl h 1 0
        (vectorCoreToTensorH1 h (compactlySupportedSmoothTangentSections I M).subtype
          compactlySupportedSmoothTangentSections_support U) := vectorH1MetricEquiv_core g h hb hA _

omit [I.Boundaryless] in
private lemma l2_norm_bound (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (a : TensorL2 1 0 g) :
    ‖vectorL2MetricEquiv g h hb a‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_le ((vectorL2MetricEquiv g h hb).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))) ?_
  intro S
  rw [vectorL2MetricEquiv_core]
  simp only [UniformSpace.Completion.norm_coe]
  exact core_l2_bound g h hb S

private lemma h1_norm_bound (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (a : TensorH1Compl g 1 0) :
    ‖vectorH1MetricEquiv g h hb hA a‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) *
        (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + K ^ 2)) * ‖a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_le ((vectorH1MetricEquiv g h hb hA).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))) ?_
  intro S
  rw [← smoothToTensorH1Compl_apply, vectorH1MetricEquiv_core]
  simp only [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
  exact core_h1_bound g h hb hA S

omit [I.Boundaryless] in
/-- Both vector L² squared norms satisfy the actual metric-volume bound. -/
theorem vectorL2MetricEquiv_norm_sq_le (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    (∀ a, ‖vectorL2MetricEquiv g h hb a‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖a‖ ^ 2) ∧
    (∀ b, ‖(vectorL2MetricEquiv g h hb).symm b‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖b‖ ^ 2) :=
  ⟨l2_norm_bound g h hb, l2_norm_bound h g (metricUniformEquivalentOn_symm hb)⟩

/-- Both vector H¹ squared norms satisfy the explicit dimension-dependent bound. -/
theorem vectorH1MetricEquiv_norm_sq_le (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K) :
    let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
      (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + K ^ 2))
    (∀ a, ‖vectorH1MetricEquiv g h hb hA a‖ ^ 2 ≤ Q * ‖a‖ ^ 2) ∧
    (∀ b, ‖(vectorH1MetricEquiv g h hb hA).symm b‖ ^ 2 ≤ Q * ‖b‖ ^ 2) :=
  ⟨h1_norm_bound g h hb hA, h1_norm_bound h g (metricUniformEquivalentOn_symm hb) hA.symm⟩

omit [I.Boundaryless] in
/-- The L² map is uniquely determined by actual compact tangent fields. -/
theorem vectorL2MetricEquiv_unique (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (A : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 h)
    (hA : ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
      A (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
        (compactTangentTensorEquiv h U : TensorL2 1 0 h)) :
    A = (vectorL2MetricEquiv g h hb).toContinuousLinearMap := by
  ext a
  exact congrFun ((denseRange_compactTangentTensorL2 g).equalizer A.continuous
    (vectorL2MetricEquiv g h hb).continuous (funext fun U => (hA U).trans
      (vectorL2MetricEquiv_tangent g h hb U).symm)) a

/-- The H¹ map is uniquely determined by actual compact tangent fields. -/
theorem vectorH1MetricEquiv_unique (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (A : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl h 1 0)
    (hU : ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
      A (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
        (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support U)) =
      smoothToTensorH1Compl h 1 0 (vectorCoreToTensorH1 h
        (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support U)) :
    A = (vectorH1MetricEquiv g h hb hA).toContinuousLinearMap := by
  ext a
  exact congrFun ((denseRange_compactTangentTensorH1 g).equalizer A.continuous
    (vectorH1MetricEquiv g h hb hA).continuous (funext fun U => (hU U).trans
      (vectorH1MetricEquiv_tangent g h hb hA U).symm)) a

/-- The existing H¹-to-L² maps commute with canonical metric transport. -/
theorem vectorH1MetricEquiv_toL2 (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K) :
    (TensorH1ComplToTensorL2 h 1 0).comp (vectorH1MetricEquiv g h hb hA).toContinuousLinearMap =
      (vectorL2MetricEquiv g h hb).toContinuousLinearMap.comp (TensorH1ComplToTensorL2 g 1 0) := by
  ext a
  apply congrFun ((denseRange_compactTangentTensorH1 g).equalizer
    ((TensorH1ComplToTensorL2 h 1 0).continuous.comp (vectorH1MetricEquiv g h hb hA).continuous)
    ((vectorL2MetricEquiv g h hb).continuous.comp (TensorH1ComplToTensorL2 g 1 0).continuous) _) a
  funext U
  simp only [Function.comp_def, vectorH1MetricEquiv_tangent]
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  exact (vectorL2MetricEquiv_tangent g h hb U).symm

omit [I.Boundaryless] in
/-- Comparison constants and their proofs do not affect canonical transport. -/
theorem vectorL2MetricEquiv_independent (g h : SmoothRiemannianMetric I M) {C C' : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (hb' : MetricUniformEquivalentOn (univ : Set M) g h C') :
    vectorL2MetricEquiv g h hb = vectorL2MetricEquiv g h hb' := by
  have he := vectorL2MetricEquiv_unique g h hb'
    (vectorL2MetricEquiv g h hb).toContinuousLinearMap (vectorL2MetricEquiv_tangent g h hb)
  ext a
  exact congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 h => F a) he

omit [I.Boundaryless] in
/-- Same-metric transport is the identity for every valid supplied bound. -/
theorem vectorL2MetricEquiv_self (g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g g C) :
    vectorL2MetricEquiv g g hb = ContinuousLinearEquiv.refl ℝ (TensorL2 1 0 g) := by
  have he := vectorL2MetricEquiv_unique g g hb (ContinuousLinearMap.id ℝ _) (fun _ => rfl)
  ext a
  exact (congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g => F a) he).symm

omit [I.Boundaryless] in
/-- Reversing the metrics gives the inverse canonical equivalence. -/
theorem vectorL2MetricEquiv_symm (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    vectorL2MetricEquiv h g (metricUniformEquivalentOn_symm hb) =
      (vectorL2MetricEquiv g h hb).symm := by
  ext a
  rfl

omit [I.Boundaryless] in
/-- Direct and two-step transports agree for independently supplied bounds. -/
theorem vectorL2MetricEquiv_trans (g h k : SmoothRiemannianMetric I M) {C₁ C₂ C₃ : ℝ}
    (h₁ : MetricUniformEquivalentOn (univ : Set M) g h C₁)
    (h₂ : MetricUniformEquivalentOn (univ : Set M) h k C₂)
    (h₃ : MetricUniformEquivalentOn (univ : Set M) g k C₃) :
    vectorL2MetricEquiv g k h₃ =
      (vectorL2MetricEquiv g h h₁).trans (vectorL2MetricEquiv h k h₂) := by
  have he := vectorL2MetricEquiv_unique g k h₃
    ((vectorL2MetricEquiv h k h₂).toContinuousLinearMap.comp
      (vectorL2MetricEquiv g h h₁).toContinuousLinearMap) (by
        intro U
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          vectorL2MetricEquiv_tangent])
  ext a
  exact (congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 k => F a) he).symm

/-- Comparison constants and their proofs do not affect canonical transport. -/
theorem vectorH1MetricEquiv_independent (g h : SmoothRiemannianMetric I M) {C C' K K' : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (hb' : MetricUniformEquivalentOn (univ : Set M) g h C')
    (hA : VectorConnectionBound g h K) (hA' : VectorConnectionBound g h K') :
    vectorH1MetricEquiv g h hb hA = vectorH1MetricEquiv g h hb' hA' := by
  have he := vectorH1MetricEquiv_unique g h hb' hA'
    (vectorH1MetricEquiv g h hb hA).toContinuousLinearMap (vectorH1MetricEquiv_tangent g h hb hA)
  ext a
  exact congrArg (fun F : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl h 1 0 => F a) he

/-- Same-metric transport is the identity for every valid supplied bound. -/
theorem vectorH1MetricEquiv_self (g : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g g C) (hA : VectorConnectionBound g g K) :
    vectorH1MetricEquiv g g hb hA = ContinuousLinearEquiv.refl ℝ (TensorH1Compl g 1 0) := by
  have he := vectorH1MetricEquiv_unique g g hb hA (ContinuousLinearMap.id ℝ _) (fun _ => rfl)
  ext a
  exact (congrArg (fun F : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 => F a) he).symm

/-- Reversing the metrics gives the inverse canonical equivalence. -/
theorem vectorH1MetricEquiv_symm (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K) :
    vectorH1MetricEquiv h g (metricUniformEquivalentOn_symm hb) hA.symm =
      (vectorH1MetricEquiv g h hb hA).symm := by
  ext a
  rfl

/-- Direct and two-step transports agree for independently supplied bounds. -/
theorem vectorH1MetricEquiv_trans (g h k : SmoothRiemannianMetric I M) {C₁ C₂ C₃ K₁ K₂ K₃ : ℝ}
    (h₁ : MetricUniformEquivalentOn (univ : Set M) g h C₁)
    (h₂ : MetricUniformEquivalentOn (univ : Set M) h k C₂)
    (h₃ : MetricUniformEquivalentOn (univ : Set M) g k C₃)
    (hA₁ : VectorConnectionBound g h K₁) (hA₂ : VectorConnectionBound h k K₂)
    (hA₃ : VectorConnectionBound g k K₃) :
    vectorH1MetricEquiv g k h₃ hA₃ =
      (vectorH1MetricEquiv g h h₁ hA₁).trans (vectorH1MetricEquiv h k h₂ hA₂) := by
  have he := vectorH1MetricEquiv_unique g k h₃ hA₃
    ((vectorH1MetricEquiv h k h₂ hA₂).toContinuousLinearMap.comp
      (vectorH1MetricEquiv g h h₁ hA₁).toContinuousLinearMap) (by
        intro U
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          vectorH1MetricEquiv_tangent])
  ext a
  exact (congrArg (fun F : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl k 1 0 => F a) he).symm

omit [I.Boundaryless] in
/-- Every genuine convergent compact tangent sequence retains its fields under L² transport. -/
theorem vectorL2MetricEquiv_tendsto_core (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (U : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M)) (a : TensorL2 1 0 g)
    (ha : Tendsto (fun n => (compactTangentTensorEquiv g (U n) : TensorL2 1 0 g)) atTop (𝓝 a)) :
    Tendsto (fun n => (compactTangentTensorEquiv h (U n) : TensorL2 1 0 h)) atTop
      (𝓝 (vectorL2MetricEquiv g h hb a)) := by
  simpa only [Function.comp_def, vectorL2MetricEquiv_tangent] using
    (vectorL2MetricEquiv g h hb).continuous.continuousAt.tendsto.comp ha

/-- Every genuine convergent compact tangent sequence retains its fields under H¹ transport. -/
theorem vectorH1MetricEquiv_tendsto_core (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (U : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (a : TensorH1Compl g 1 0)
    (ha : Tendsto (fun n => smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support (U n))) atTop (𝓝 a)) :
    Tendsto (fun n => smoothToTensorH1Compl h 1 0 (vectorCoreToTensorH1 h
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support (U n))) atTop
      (𝓝 (vectorH1MetricEquiv g h hb hA a)) := by
  simpa only [Function.comp_def, vectorH1MetricEquiv_tangent] using
    (vectorH1MetricEquiv g h hb hA).continuous.continuousAt.tendsto.comp ha

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
