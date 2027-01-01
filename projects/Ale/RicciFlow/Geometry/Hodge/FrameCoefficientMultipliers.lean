/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoefficientDerivatives
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction
import RicciFlow.Geometry.Hodge.ScalarMultiplyL2
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMul
/-!
# Actual measured coefficients of form multipliers and their adjoints

Multiplication by a fixed smooth form and its Hilbert adjoint are finite smooth
coefficient multipliers on the actual measured L2 values. The adjoint carries
exactly the reciprocal degree factorial. A metric coframe representer extracts
one actual unnormalized coefficient, with no factorial left over.

These identities apply to every completed L2 input, not just smooth forms. They
provide the concrete zeroth-order part of the scalar Hodge source regularity
argument, without replacing alternating coefficient arrays by arbitrary arrays.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Analysis.Laplacian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem smoothMulLp_zeroForm (g : SmoothRiemannianMetric I M)
    (f h : C^∞⟮I, M; ℝ⟯) :
    smoothMulLp g f (zeroFormLpLinear g (zeroFormLinearEquiv.symm h)) =
      zeroFormLpLinear g (zeroFormLinearEquiv.symm (f*h)) := by
  apply Lp.ext
  have hae (q : C^∞⟮I, M; ℝ⟯) :
      (zeroFormLpLinear g (zeroFormLinearEquiv.symm q) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure I M g] q := by
    rw [← zeroFormL2ToLp_smooth]
    simpa only [LinearEquiv.apply_symm_apply] using
      zeroFormL2ToLp_smooth_ae g (zeroFormLinearEquiv.symm q)
  filter_upwards [smoothMulLp_apply_coeFn g f
    (zeroFormLpLinear g (zeroFormLinearEquiv.symm h)), hae h, hae (f*h)] with x hm hh hfh
  rw [hm, hh, hfh]
  rfl

variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- Actual measured coefficients of a completed smooth-form multiplier. -/
theorem coefficientValueLp_scalarMultiplyL2 {k : ℕ} (α : DifferentialForm I M k)
    (v : Fin k → ι) (f : FormL2 g 0) :
    coefficientValueLp g X hframe horth k v (scalarMultiplyL2 g α f) =
      smoothMulLp g (formCoefficient X α v) (zeroFormL2ToLp g f) := by
  refine (toFormL2_denseRange g 0).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨γ, rfl⟩
  obtain ⟨h, rfl⟩ := zeroFormLinearEquiv.symm.surjective γ
  rw [scalarMultiplyL2_smooth, coefficientValueLp_smooth,
    zeroFormL2ToLp_smooth, smoothMulLp_zeroForm, formCoefficient_scalarMultiply, mul_comm h]

/-- The actual Hilbert adjoint is normalized finite contraction of measured coefficients. -/
theorem scalarMultiplyL2_adjoint_eq_coefficients {k : ℕ} (α : DifferentialForm I M k)
    (u : FormL2 g k) :
    zeroFormL2ToLp g ((scalarMultiplyL2 g α).adjoint u) =
      (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
        smoothMulLp g (formCoefficient X α v) (coefficientValueLp g X hframe horth k v u) := by
  refine (toFormL2_denseRange g k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨β, rfl⟩
  simp only [scalarMultiplyL2_adjoint_smooth, zeroFormL2ToLp_smooth,
    coefficientValueLp_smooth, smoothMulLp_zeroForm]
  rw [← _root_.map_sum, ← map_smul, ← _root_.map_sum, ← map_smul]
  congr 2
  ext x
  rw [show ((k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      formCoefficient X α v * formCoefficient X β v) x =
      (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι,
        formCoefficient X α v x * formCoefficient X β v x from by
    change (k.factorial : ℝ)⁻¹ *
      ((∑ v : Fin k → ι, formCoefficient X α v * formCoefficient X β v) x) = _
    congr 1
    exact _root_.map_sum (ContMDiffMap.evalRingHom x) _ Finset.univ]
  exact normalizedMetric_inner_eq_coefficients g X hframe horth α β x

/-- A coframe multiplier adjoint extracts its actual unnormalized L2 coefficient. -/
theorem coefficientRepresenter_adjoint_eq_coefficientValue {k : ℕ}
    (v : Fin k → ι) (u : FormL2 g k) :
    zeroFormL2ToLp g ((scalarMultiplyL2 g (coefficientRepresenter g X k v)).adjoint u) =
      coefficientValueLp g X hframe horth k v u := by
  refine (toFormL2_denseRange g k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨β, rfl⟩
  rw [scalarMultiplyL2_adjoint_smooth, zeroFormL2ToLp_smooth, coefficientValueLp_smooth]
  congr 2
  ext x
  exact normalizedMetric_inner_coefficientRepresenter g X hframe horth k v x (β x)
open Analysis.Sobolev.Chart

/-- Smooth-form contraction preserves actual coefficientwise chart Sobolev regularity. -/
theorem scalarMultiplyL2_adjoint_memWkpChart [I.Boundaryless]
    {k m : ℕ} (α : DifferentialForm I M k) (u : FormL2 g k)
    (hu : ∀ v : Fin k → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth k v u : M → ℝ)) :
    MemWkpChart (I := I) m 2
      (zeroFormL2ToLp g ((scalarMultiplyL2 g α).adjoint u) : M → ℝ) := by
  let c (v : Fin k → ι) := coefficientValueLp g X hframe horth k v u
  let a (v : Fin k → ι) := formCoefficient X α v
  let z (v : Fin k → ι) := smoothMulLp g (a v) (c v)
  have he : (zeroFormL2ToLp g ((scalarMultiplyL2 g α).adjoint u) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure I M g]
      (fun x => (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι, a v x * c v x) := by
    rw [scalarMultiplyL2_adjoint_eq_coefficients g X hframe horth]
    have hm := ae_all_iff.mpr (fun v => smoothMulLp_apply_coeFn g (a v) (c v))
    filter_upwards [Lp.coeFn_smul (k.factorial : ℝ)⁻¹ (∑ v, z v),
      Lp.coeFn_finsetSum Finset.univ z, hm] with x hs hsum hm
    change ((k.factorial : ℝ)⁻¹ • ∑ v, z v : Lp ℝ 2 _) x = _
    rw [hs]
    change (k.factorial : ℝ)⁻¹ * (∑ v, z v) x = _
    rw [hsum]
    congr 1
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => hm v
  have hright : MemWkpChart (I := I) m 2
      (fun x => (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι, a v x * c v x) := by
    apply MemWkpChart_const_smul (by norm_num)
    have hm : (∑ v : Fin k → ι, fun x => a v x * c v x) ∈
        wkpChartSubmodule (I := I) (M := M) m 2 (by norm_num) := by
      apply Submodule.sum_mem
      intro v _
      exact MemWkpChart_smooth_mul (by norm_num) (a v) (hu v)
    change MemWkpChart (I := I) m 2 (∑ v : Fin k → ι, fun x => a v x * c v x) at hm
    simpa only [Finset.sum_fn] using hm
  apply (MemWkpChart_congr_chartPushed_ae (by norm_num) (fun b =>
    chartPushed_aeEq_of_ae_eq_riemannianMeasure g b
      (Lp.stronglyMeasurable _).measurable ?_ he)).mpr hright
  exact measurable_const.mul (Finset.measurable_sum _ fun v _ =>
    (a v).contMDiff.continuous.measurable.mul (Lp.stronglyMeasurable (c v)).measurable)

/-- Multiplication by a fixed smooth form preserves the scalar input's chart Sobolev order. -/
theorem coefficientValueLp_scalarMultiplyL2_memWkpChart [I.Boundaryless]
    {k m : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) (f : FormL2 g 0)
    (hf : MemWkpChart (I := I) m 2 (zeroFormL2ToLp g f : M → ℝ)) :
    MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth k v (scalarMultiplyL2 g α f) : M → ℝ) := by
  rw [coefficientValueLp_scalarMultiplyL2 g X hframe horth]
  have he := smoothMulLp_apply_coeFn g (formCoefficient X α v) (zeroFormL2ToLp g f)
  apply (MemWkpChart_congr_chartPushed_ae (by norm_num) (fun b =>
    chartPushed_aeEq_of_ae_eq_riemannianMeasure g b
      (Lp.stronglyMeasurable _).measurable
      ((formCoefficient X α v).contMDiff.continuous.measurable.mul
        (Lp.stronglyMeasurable _).measurable) he)).mpr
  exact MemWkpChart_smooth_mul (by norm_num) (formCoefficient X α v) hf

end DifferentialGeometry.Geometry.Hodge.Frame
