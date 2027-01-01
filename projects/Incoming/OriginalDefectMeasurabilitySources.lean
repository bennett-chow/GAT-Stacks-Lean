/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDefectMeasurability
import OriginalProjectedControlSources

/-! # Integrable limit from measurable approximating pairings -/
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

/-- The level identities need only hold from zero to almost every
proper endpoint. No convergence of the values at the final time is imposed. -/
def nativeMeasuredPairingLimitContract : Prop :=
  ∀ (T : ℝ), 0 < T →
    let ν := volume.restrict (Ioo 0 T)
    ∀ (Y Q : ℕ → ℝ → ℝ) (y q : ℝ → ℝ) (y₀ : ℝ),
      (∀ j, ∀ᵐ b ∂ν, IntegrableOn (Q j) (Ioo 0 b) ∧
        Y j b - Y j 0 = ∫ t in Ioo 0 b, Q j t) →
      Tendsto (fun j => Y j 0) atTop (𝓝 y₀) →
      (AEStronglyMeasurable q ν → Integrable q ν) →
      nativePairingDefect ν (fun j b => Q j b - q b) →
      nativePairingDefect ν (fun j b => Y j b - y b) →
      let C := fun b => y₀ + ∫ t in Ioo 0 b, q t
      Integrable q ν ∧ (∀ j, Integrable (Q j) ν) ∧
      Tendsto (fun j => ∫ t, |Q j t - q t| ∂ν) atTop (𝓝 0) ∧
      C 0 = y₀ ∧ AbsolutelyContinuousOnInterval C 0 T ∧
      (∀ᵐ b ∂ν, HasDerivAt C (q b) b) ∧
      (∀ᵐ b ∂ν, Tendsto (fun j => Y j b) atTop (𝓝 (C b))) ∧ y =ᵐ[ν] C

open private good_clock from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardAveraging

/-- An integrable prefix ending later gives local integrability at each
interior time. Use the measured limit before applying the cost estimate. -/
theorem native_measured_pairing_limit : nativeMeasuredPairingLimitContract := by
  intro T hT ν Y Q y q y₀ hp h0 hi hQ hY C
  have hm (j) : AEStronglyMeasurable (Q j) ν := by
    have hl : LocallyIntegrableOn (Q j) (Ioo 0 T) volume := by
      intro t ht
      let U := {b : ℝ | IntegrableOn (Q j) (Ioo 0 b)}
      have hu : ∀ᵐ b ∂ν, b ∈ U := (hp j).mono fun _ h => h.1
      obtain ⟨b, hb, hh⟩ := good_clock hu ht.1.le ht.2 le_rfl
      exact ⟨Ioo 0 b, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 hb.1), hh⟩
    exact hl.aestronglyMeasurable
  have hq := native_defect_measurability ν Q q hm hQ
  have hqi := hi hq
  obtain ⟨hj, ht⟩ := (native_defect_limit ν _ hQ).1 (fun j => (hm j).sub hq)
  refine ⟨hqi, fun j => ?_, ht, native_pairing_primitive_limit T hT Y Q y q y₀ hp h0 hqi hQ hY⟩
  exact ((hj j).add hqi).congr (ae_of_all _ fun t => sub_add_cancel (Q j t) (q t))

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_measured_pairing_limit))

end DifferentialGeometry.PDE.RicciFlow
end
