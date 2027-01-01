/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1WeakEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.WeakGradientIdentification

/-! Actual scalar and classical-gradient energies of locally smooth H1 representatives. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
  Geometry.Operator Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The locally smooth representative has genuine integrable gradient energy,
bounded by the canonical completed derivative energy. -/
theorem scalarH1_representative_gradient_energy [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    {w : M → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    (hw : ContMDiffOn I 𝓘(ℝ, ℝ) 1 w Ω)
    (hwu : w =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u) :
    IntegrableOn (normGradSqFun g w) Ω (riemannianVolumeMeasure I M g) ∧
      (∫ x in Ω, normGradSqFun g w x ∂riemannianVolumeMeasure I M g) ≤
        ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  obtain ⟨G, hG, hGn, hGE⟩ := tensorH1_exists_weak_gradient_energy_noncompact g u
  have hactual := hG.ae_eq_gradFun_on_open (Lp.memLp _) hGn hwu.symm hΩ hw
  have hGi : Integrable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    have hi := hGn.integrable_sq
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hi
  have heq : (fun x => g.inner x (G x) (G x)) =ᵐ[
      (riemannianVolumeMeasure I M g).restrict Ω] normGradSqFun g w := by
    filter_upwards [hactual] with x hx
    rw [hx]
    rfl
  refine ⟨hGi.integrableOn.congr heq, ?_⟩
  rw [← integral_congr_ae heq, hGE]
  exact setIntegral_le_integral hGi
    (Eventually.of_forall fun x => metric_inner_self_nonneg g x (G x))

/-- The actual scalar L2 energy of any representative is bounded on every set
by its canonical scalar L2 norm. -/
theorem scalarH1_representative_scalar_energy
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    {w : M → ℝ} (Ω : Set M)
    (hwu : w =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u) :
    Integrable (fun x => w x ^ 2) (riemannianVolumeMeasure I M g) ∧
      (∫ x in Ω, w x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        ‖tensorH1ScalarLpNoncompact g u‖ ^ 2 := by
  have hi := (Lp.memLp (tensorH1ScalarLpNoncompact g u)).integrable_sq
  have heq : (fun x => w x ^ 2) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (tensorH1ScalarLpNoncompact g u x) ^ 2) :=
    hwu.mono fun _ hx => congrArg (fun a : ℝ => a ^ 2) hx
  have hwi := hi.congr heq.symm
  refine ⟨hwi, (setIntegral_le_integral hwi
    (Eventually.of_forall fun x => sq_nonneg (w x))).trans_eq ?_⟩
  rw [integral_congr_ae heq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end RicciFlow.Analysis.Sobolev
