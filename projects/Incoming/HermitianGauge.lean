/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the original Cartier charts.
-/
import HermitianVolume
import GaugeVolumeGerm

/-! # Rescale the volume on the original cover of Cartier frames -/

noncomputable section
open Manifold ComplexManifold CategoryTheory AlgebraicGeometry Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] {κ : Type*}

local notation "Iₙ" => Fin (Module.finrank ℂ F)
private local instance : MeasurableSpace V := borel V

variable {r : V → (Sℂ ⟶ X)} {U : κ → X.Opens} {d : κ → X.functionField}
    {H : κ → (Sℂ ⟶ X) → ℝ} {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {ℓ : ℕ} {C : ℝ} {μ : Measure V}

/-- A rescaling of the squared fiber norms changes the adapted volume by
the reciprocal positive root. Only the values on the frame domains enter. -/
theorem hermitian_gauge {H' : κ → (Sℂ ⟶ X) → ℝ} (hℓ : 0 < ℓ)
    (hr : Continuous (fun y => r y (IsLocalRing.closedPoint ℂ)))
    (hp : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < H j (r v))
    (b : V → ℝ) (hb : Continuous b)
    (hw : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      H' j (r v) = Real.exp (-(ℓ : ℝ) * b v / 2) * H j (r v))
    (hμ : HermitianVolume r Q E ℓ U d H C μ) :
    HermitianVolume r Q E ℓ U d H' C (gaugeVolume μ b) := by
  intro v
  obtain ⟨c, j, f, hj, hf, hD⟩ := hμ v
  refine ⟨c, j, f, hj, hf, volume_germ_change (gauge_volume_germ hD hb) ?_⟩
  let e := chartAt F v
  have hv : v ∈ e.source := mem_chart_source F v
  have ht : Tendsto e.symm (𝓝 (e v)) (𝓝 v) := by
    simpa only [e.left_inv hv] using (e.continuousAt_symm (e.map_source hv)).tendsto
  filter_upwards [ht.eventually (hr.continuousAt.eventually
    ((U j).isOpen.eventually_mem hj))] with z hz
  dsimp only [canonicalDensity]
  rw [hw j _ hz]
  exact (gauge_root (b _) _ _ _ hℓ (sq_nonneg _) (hp j _ hz)).symm

end MMPCheck
end
