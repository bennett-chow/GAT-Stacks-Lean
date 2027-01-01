/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseFunctional
import OriginalTestedPrimitiveSources

/-! # Fixed spatial tests in the physical adjoint equation -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Freeze only the test. Its classical Laplacians need L² representatives
on the given interval, without any boundary values for those Laplacians. -/
def nativeReverseFixedTestContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ F : NativeSlabEvolution (c := c) S hT,
    let q := S.family.metric c
    let μ := riemannianVolumeMeasure I M q
    let g := fun t => S.family.metric (c - T + t)
    let j := scalarH1ToL2 q
    let L := Lp ℝ 2 μ
    ∀ k : L, ∃ p : ℝ → L →L[ℝ] ℝ, nativeConservedFunctional S hT F k p ∧
      ∀ (z : TensorH1Compl q 0 0) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
        (j z : M → ℝ) =ᵐ[μ] f → ∀ (s y : ℝ), 0 ≤ s → s ≤ y → y ≤ T →
        ∀ d : ℝ → L, (∀ᵐ t ∂volume.restrict (Ioo s y),
          (d t : M → ℝ) =ᵐ[μ] laplacian (LeviCivita (g t)) (g t) f) →
          IntervalIntegrable (fun t => p t (d t)) volume s y ∧
          p s (j z) - p y (j z) = ∫ t in s..y, p t (d t)

open private energy_transfer from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardClassical
open private metric_volume_le from RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport

/-- The fixed test has zero Sobolev trace. Its moving Laplacian
is paired in physical L² without imposing a trace on that Laplacian. -/
theorem native_reverse_fixed_test {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeReverseFixedTestContract S := by
  classical
  intro hS c T hT hKD F q μ g j L k
  obtain ⟨p, hp, a, ha, hd⟩ := native_reverse_functional S hS c T hT hKD F k
  refine ⟨p, hp, ?_⟩
  intro z f hf hz s y hs hsy hy d hD
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let e := scalarMetricFamilyEnergy q g hb
  let J := scalarL2MetricFamilyMass q g hb
  have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs, hsy.trans hy⟩
  have hy' : y ∈ Icc (0 : ℝ) T := ⟨hs.trans hsy, hy⟩
  have hμ : volume.restrict (uIoc s y) ≤ timeMeasure T :=
    Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs' hy')) le_rfl
  have he : volume.restrict (uIoc s y) = volume.restrict (Ioo s y) := by
    rw [uIoc_of_le hsy, restrict_Ioo_eq_restrict_Ioc]
  rw [← he] at hD
  have hrate : (fun t => a.deriv t z) =ᵐ[volume.restrict (uIoc s y)]
      fun t => -p t (d t) := by
    filter_upwards [ae_mono hμ hd, ae_mono hμ
      (ae_restrict_mem (μ := volume) measurableSet_Icc), hD] with t hd' ht hdt
    have hν := Measure.absolutelyContinuous_of_le_smul (metric_volume_le (hb t ht))
    have hg (b : TensorH1Compl q 0 0) : e ⟨t, ht⟩ z b = -J ⟨t, ht⟩ (j b) (d t) := by
      obtain ⟨v, hv, hc, hden, _⟩ := (exists_dense_scalarH1CountableCore q).2
      refine hden.induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro i
      let B := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q (v i) (hv i) (hc i)⟩
      have hcore : (j B : M → ℝ) =ᵐ[μ] v i := by
        unfold j B
        rw [scalarH1ToL2_smoothToTensorH1Compl]
        simpa only [SmoothCcTensor.scalar0_ofScalar] using
          (SmoothCcTensor.memLp_scalar0 q (SmoothCcTensor.ofScalar q (v i) (hv i) (hc i))
            2).coeFn_toLp
      refine (energy_transfer q (g t) (hb t ht) z f hf (hν.ae_eq hz) (v i) (hv i) (hc i)).trans ?_
      change _ = -J ⟨t, ht⟩ (j B) (d t)
      rw [(scalarL2MetricFamilyMass_pair q g hb ⟨t, ht⟩ (j B) (d t)).2]
      congr 1
      apply integral_congr_ae
      filter_upwards [hν.ae_eq hcore, hν.ae_eq hdt] with x hx hx'
      exact congrArg₂ (· * ·) hx.symm hx'.symm
    rw [hd'.2, projIcc_of_mem hT.le ht,
      (scalarMetricFamilyForms_symm q g hb ⟨t, ht⟩ (F.scalarH1 k (T - t)) z).2, hg,
      ← hd'.1, (hp.2.1 t ht (d t)).2,
      (scalarL2MetricFamilyMass_pair q g hb ⟨t, ht⟩ _ (d t)).2]
  have hi := a.intervalIntegrable_deriv hs' hy'
  have hai : IntervalIntegrable (fun t => a.deriv t z) volume s y :=
    intervalIntegrable_iff.mpr ((ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hi.def')
  refine ⟨?_, ?_⟩
  · have hn : IntervalIntegrable (fun t => - -p t (d t)) volume s y :=
      (hai.congr_ae hrate).neg
    simpa only [neg_neg] using hn
  rw [← ha s hs' z, ← ha y hy' z, ← neg_sub, ← sub_apply,
    a.toFun_sub_toFun hs' hy', ContinuousLinearMap.intervalIntegral_apply hi,
    intervalIntegral.integral_congr_ae_restrict hrate, intervalIntegral.integral_neg, neg_neg]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_reverse_fixed_test))

end DifferentialGeometry.PDE.RicciFlow
end
