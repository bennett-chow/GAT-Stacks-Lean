/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDefectLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletBianchi
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianLimit

/-! # Compact scalar tests for both mixed pairings -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The two adjoint tests have support inside the original support and
are chosen before the open set or the smooth local scalar is specified. -/
def nativeBianchiTestContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport χ →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let L := laplacian (LeviCivita g) g
    let R := fun u x => 2 * tensorPair g (ricciBilinear g) (hessFun g u) x
    ∃ a b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      tsupport (a : M → ℝ) ⊆ tsupport (χ : M → ℝ) ∧
      tsupport (b : M → ℝ) ⊆ tsupport (χ : M → ℝ) ∧
      ∀ O : Set M, IsOpen O → tsupport (χ : M → ℝ) ⊆ O →
      ∀ u : M → ℝ, (∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x) →
        Integrable (fun x => χ x * L u x) μ ∧ Integrable (fun x => χ x * R u x) μ ∧
        (∫ x, χ x * L u x ∂μ) = (∫ x, u x * a x ∂μ) ∧
        (∫ x, χ x * R u x ∂μ) = ∫ x, u x * b x ∂μ

open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Tensor.RicciIdentity
open private heat_contraction drift_action from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletBianchi
open private section_ibp smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
local notation "Met" => SmoothRiemannianMetric II M

omit [SigmaCompactSpace M] in
private lemma drift_support (g : Met) (χ : Sc) :
    tsupport (ricDriftVec g χ.contMDiff) ⊆ tsupport (χ : M → ℝ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply support_gradFun_subset g χ
  intro hz
  apply hx
  change gradG g χ x = 0 at hz
  have hh : gradG g ⟨χ, χ.contMDiff⟩ x = 0 := hz
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro Z
  simp only [ricDriftVec_apply, map_sub, map_smul, sub_apply, smul_apply,
    ricGradVec_apply, cotangentSharp_inner_eval, ricGradForm_apply, hh]
  simp only [Nat.reduceAdd, map_zero, zero_apply, one_div, smul_eq_mul, mul_zero, sub_self]
  exact ((g.symm x 0 Z).trans ((g.inner x Z).map_zero)).symm

omit [SigmaCompactSpace M] [T2Space M] in
private lemma lap_support (g : Met) (χ : Sc) :
    tsupport (ΔG g χ) ⊆ tsupport (χ : M → ℝ) :=
  (tsupport_divergence_g_subset g (gradG g χ)).trans
    (closure_minimal (support_gradFun_subset g χ) (isClosed_tsupport _))

private lemma lap_transfer (g : Met) (χ u : Sc) (hc : HasCompactSupport χ) :
    let μ := riemannianVolumeMeasure II M g
    Integrable (fun x => χ x * ΔG g u x) μ ∧ Integrable (fun x => u x * ΔG g χ x) μ ∧
      (∫ x, χ x * ΔG g u x ∂μ) = ∫ x, u x * ΔG g χ x ∂μ := by
  intro μ
  obtain ⟨_, hi, he⟩ := compact_scalar_green g (gradG g u) χ hc
  obtain ⟨hj, _, hf⟩ := section_ibp g (gradG g χ) (hasCompactSupport_grad_g g χ hc) u
  refine ⟨hi, hj, neg_injective (he.symm.trans (Eq.trans ?_ hf))⟩
  exact integral_congr_ae (ae_of_all _ fun x => g.symm x (gradFun g u x) (gradFun g χ x))

private lemma drift_transfer (g : Met) (χ u : Sc) (hc : HasCompactSupport χ) :
    let μ := riemannianVolumeMeasure II M g
    let D := fun v : Sc => divergenceG g (ricDriftVec g v.contMDiff)
    Integrable (fun x => χ x * D u x) μ ∧ Integrable (fun x => u x * D χ x) μ ∧
      (∫ x, χ x * D u x ∂μ) = ∫ x, u x * D χ x ∂μ := by
  intro μ D
  have hs : HasCompactSupport (ricDriftVec g χ.contMDiff) :=
    (show IsCompact (tsupport (χ : M → ℝ)) from hc).of_isClosed_subset
      (isClosed_tsupport _) (drift_support g χ)
  obtain ⟨_, hi, he⟩ := compact_scalar_green g (ricDriftVec g u.contMDiff) χ hc
  obtain ⟨hj, _, hf⟩ := section_ibp g (ricDriftVec g χ.contMDiff) hs u
  refine ⟨hi, hj, neg_injective (he.symm.trans (Eq.trans ?_ hf))⟩
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change g.inner x (ricDriftVec g u.contMDiff x) (gradG g χ x) =
    g.inner x (ricDriftVec g χ.contMDiff x) (gradG g u x)
  rw [← tangentSectionAction_eq_inner_grad_g g χ, ← tangentSectionAction_eq_inner_grad_g g u,
    drift_action, drift_action, ricciTensor_symm g x (gradFun g u x) (gradFun g χ x),
    g.symm x (gradFun g u x) (gradFun g χ x)]

private def weightedTest (g : Met) (χ : Sc) : Sc :=
  ⟨fun x => χ x * metricScalarAt g x, χ.contMDiff.mul (metricScalar_smooth g)⟩

private def bianchiAdjoint (g : Met) (χ : Sc) : Sc :=
  ⟨fun x => 2 * divergenceG g (ricDriftVec g χ.contMDiff) x + ΔG g (weightedTest g χ) x,
    (contMDiff_const.mul (divergence_g_contMDiff g _)).add (Δ_g_contMDiff g _)⟩

omit [SigmaCompactSpace M] in
private lemma adjoint_support (g : Met) (χ : Sc) :
    tsupport (bianchiAdjoint g χ : M → ℝ) ⊆ tsupport (χ : M → ℝ) := by
  have h₁ := (tsupport_divergence_g_subset g _).trans (drift_support g χ)
  have h₂ : tsupport (weightedTest g χ : M → ℝ) ⊆ tsupport (χ : M → ℝ) :=
    tsupport_mul_subset_left (g := metricScalarAt g)
  have h₃ := (lap_support g _).trans h₂
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  change 2 * divergenceG g (ricDriftVec g χ.contMDiff) x + ΔG g (weightedTest g χ) x = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hn (h₁ h)),
    image_eq_zero_of_notMem_tsupport (fun h => hn (h₃ h)), mul_zero, zero_add]

private lemma ricci_transfer (g : Met) (χ u : Sc) (hc : HasCompactSupport χ) :
    let μ := riemannianVolumeMeasure II M g
    let R := fun x => 2 * tensorPair g (ricciBilinear g) (hessFun g u) x
    Integrable (fun x => χ x * R x) μ ∧
      (∫ x, χ x * R x ∂μ) = ∫ x, u x * bianchiAdjoint g χ x ∂μ := by
  intro μ R
  have hw : HasCompactSupport (weightedTest g χ) :=
    (show HasCompactSupport (χ : M → ℝ) from hc).mul_right (f' := metricScalarAt g)
  obtain ⟨ha, hb, he⟩ := drift_transfer g χ u hc
  obtain ⟨hi, hj, hf⟩ := lap_transfer g (weightedTest g χ) u hw
  let D := fun v : Sc => divergenceG g (ricDriftVec g v.contMDiff)
  have hl : (fun x => χ x * R x) =
      fun x => 2 * (χ x * D u x) + weightedTest g χ x * ΔG g u x := by
    funext x
    change χ x * (2 * tensorPair g (ricciBilinear g) (hessFun g u) x) =
      2 * (χ x * divergenceG g (ricDriftVec g u.contMDiff) x) +
        χ x * metricScalarAt g x * ΔG g u x
    rw [ricDriftDiv, heat_contraction g u]
    change _ = 2 * (χ x * (tensorPair g (ricciBilinear g) (hessFun g u) x -
      1 / 2 * metricScalarAt g x * ΔG g u x)) + _
    ring
  have hr : (fun x => u x * bianchiAdjoint g χ x) =
      fun x => 2 * (u x * D χ x) + u x * ΔG g (weightedTest g χ) x := by
    funext x
    change u x * (2 * D χ x + ΔG g (weightedTest g χ) x) = _
    ring
  rw [hl, hr]
  refine ⟨(ha.const_mul 2).add hi, ?_⟩
  rw [integral_add (ha.const_mul 2) hi, integral_add (hb.const_mul 2) hj,
    integral_const_mul, integral_const_mul, he, hf]

/-- The contracted Bianchi identity makes the drift symmetric. The
remaining scalar-curvature multiplier stays inside the Laplacian
on the test side. All Green transfers occur on compact supports. -/
theorem native_bianchi_test (g : Met) : nativeBianchiTestContract g := by
  intro _ χ hc μ L R
  let a : Sc := ⟨ΔG g χ, Δ_g_contMDiff g χ⟩
  let b := bianchiAdjoint g χ
  have ha : tsupport (a : M → ℝ) ⊆ tsupport (χ : M → ℝ) := lap_support g χ
  have hb := adjoint_support g χ
  refine ⟨a, b, ha, hb, ?_⟩
  intro O ho hs u hu
  obtain ⟨w, hw⟩ := smooth_extension hc ho hs u hu
  have hl : (fun x => χ x * L u x) = fun x => χ x * ΔG g w x := by
    funext x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have h := laplacian_congr_of_eventuallyEq (LeviCivita g) g
        (w.contMDiff x) (hu x (hs hx)) (hw x hx)
      exact congrArg (χ x * ·) (h.symm.trans (laplacian_levi_eq g w.contMDiff x))
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hr : (fun x => χ x * R u x) = fun x => χ x * R w x := by
    funext x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · simp only [R, tensorPair, hessFun_congr g (hw x hx)]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have he (z : Sc) (hz : tsupport (z : M → ℝ) ⊆ tsupport (χ : M → ℝ)) :
      (fun x => u x * z x) = fun x => w x * z x := by
    funext x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · rw [(hw x hx).self_of_nhds]
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hz h)), mul_zero, mul_zero]
  rw [hl, hr, he a ha, he b hb]
  obtain ⟨hi, _, hl'⟩ := lap_transfer g χ w hc
  obtain ⟨hj, hr'⟩ := ricci_transfer g χ w hc
  exact ⟨hi, hj, hl', hr'⟩

end DifferentialGeometry.PDE.RicciFlow
end
