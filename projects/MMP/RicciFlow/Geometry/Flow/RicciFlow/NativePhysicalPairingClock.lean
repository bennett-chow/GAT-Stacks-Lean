/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyTensor

/-! # The physical time of an integrated pairing -/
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

/-- Transfer the elapsed primitive with its actual starting value
to the physical time coordinate and a.e. equal density versions. -/
def nativePhysicalPairingClockContract : Prop :=
  ∀ (s b : ℝ) (Y Q y q : ℝ → ℝ), s < b →
    (∀ t ∈ Icc s b, Y t = y t ∧ Q t = q t) →
    IntegrableOn (fun t => Q (s + t)) (Ioo 0 (b - s)) →
    (∀ᵐ t ∂volume.restrict (Ioo 0 (b - s)),
      Y (s + t) = Y s + ∫ x in Ioo 0 t, Q (s + x)) →
    let C := fun t => y s + ∫ x in s..t, q x
    IntegrableOn q (Ioc s b) ∧ C s = y s ∧ AbsolutelyContinuousOnInterval C s b ∧
    (∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt C (q t) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioc s b), y t = C t)

open private action_clock from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalHermitian

/-- Translation is measure preserving. Rebuild the primitive with
the physical integrand so the same formula works on shorter slabs. -/
theorem native_physical_pairing_clock : nativePhysicalPairingClockContract := by
  intro s b Y Q y q hs he hi hy C
  have hm := action_clock s s b
  rw [sub_self, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm
  have hq : IntegrableOn q (Ioc s b) := by
    refine (hm.integrable_comp_of_integrable hi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change Q (s + (t - s)) = q t
    rw [add_sub_cancel]
    exact (he t (Ioc_subset_Icc_self ht)).2
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hq
  have h0 : s ∈ uIcc s b := by simp
  have hac : AbsolutelyContinuousOnInterval C s b :=
    ((LipschitzWith.const (y s)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hj.absolutelyContinuousOnInterval_intervalIntegral h0)
  refine ⟨hq, by simp [C], hac, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hj.ae_hasDerivAt_integral] with t ht ht'
    exact (ht (uIoc_subset_uIcc (by rwa [uIoc_of_le hs.le])) s h0).const_add _
  filter_upwards [hm.quasiMeasurePreserving.ae hy, ae_restrict_mem measurableSet_Ioc] with t ht h
  have heq : (∫ x in s..t, Q x) = ∫ x in s..t, q x := by
    apply intervalIntegral.integral_congr
    exact fun x hx => (he x (uIcc_subset_Icc (left_mem_Icc.mpr hs.le)
      (Ioc_subset_Icc_self h) hx)).2
  change Y (s + (t - s)) = Y s + ∫ x in Ioo 0 (t - s), Q (s + x) at ht
  rw [add_sub_cancel, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr h.1.le),
    intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel, heq,
    (he t (Ioc_subset_Icc_self h)).1, (he s (left_mem_Icc.mpr hs.le)).1] at ht
  exact ht

end DifferentialGeometry.PDE.RicciFlow
end
