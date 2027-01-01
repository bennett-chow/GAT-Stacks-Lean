/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeRadiusStatement
import RicciFlow.Bamler.Structure.BadCenterChargeSaturation
import RicciFlow.Bamler.Structure.BadCenterChargeVitali

/-! # Vanishing projected failures of the stopping test along the rows

For each integer potential cutoff `m`, the stopping parameters `σ, rmin` are
fixed first. On actual closed rows with splitting tolerance tending to zero,
the projected parameters of the points that fail the test "no strict
stopping failure below `rmin`" have outer measure tending to zero. The
inputs are the transformed endpoint at every positive stop and the charged
radius at every stop, both as named statements.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The pointwise stopping test: no strict failure at any radius below
`rmin`. -/
def noStrictStoppingFailure (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (σ rmin t : ℝ) (x : X.data.M) : Prop :=
  ∀ rb ∈ Ioo (0 : ℝ) rmin,
    twoCoordinateStoppingDefect X.data.S.base.metric X.kernel y t x σ rb ≤ 0

/-- Union over stopping cutoffs `1/(k+1)` and removal of the
regularization: if at every stop above `1/(k+1)` and every small enough
`β` a charged ball exists for the regularized charge `μ β`, the projected bad
image is bounded by the mass budget at `β = 0`. -/
theorem ClosedUnitRicciSource.volume_image_le_of_stop_charges
    (X : ClosedUnitRicciSource.{u} E)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (μ : ℝ → Measure (X.data.M × ℝ)) [∀ β, IsFiniteMeasure (μ β)]
    (Φ : X.data.M × ℝ → ℝ × (ℝ × ℝ)) (S : Set (X.data.M × ℝ))
    (Good : X.data.M × ℝ → ℝ → Prop) (Rmax K : ℝ≥0)
    (Mb : ℝ → ℝ) (hMb : ContinuousWithinAt Mb (Ioi 0) 0)
    {βstar : ℝ} (hβstar : 0 < βstar) (βk : ℕ → ℝ) (hβk : ∀ k, 0 < βk k)
    (hS : ∀ w ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ Good w ρ)
    (hcharge : ∀ k : ℕ, ∀ β ∈ Ioc (0 : ℝ) (min βstar (βk k)), ∀ w ∈ S, ∀ ρ : ℝ,
      Good w ρ → 1 / ((k : ℝ) + 1) ≤ ρ →
      ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ w.2 ≤ X.time ∧
        X.kernelStart ≤ w.2 - ((5 * R) ^ 2 : ℝ≥0) ∧
        0 < μ β (kernelParabolicBall X.isKernel w R) ∧
        (volume.prod (volume.prod volume)) (Φ '' kernelParabolicBall X.isKernel w (5 * R)) ≤
          (K : ℝ≥0∞) * μ β (kernelParabolicBall X.isKernel w R))
    (hmass : ∀ β ∈ Ioc (0 : ℝ) βstar, μ β univ ≤ ENNReal.ofReal (Mb β)) :
    (volume.prod (volume.prod volume)) (Φ '' S) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Mb 0) := by
  classical
  let ν : Measure (ℝ × (ℝ × ℝ)) := volume.prod (volume.prod volume)
  let Sk : ℕ → Set (X.data.M × ℝ) := fun k =>
    {w | w ∈ S ∧ ∃ ρ : ℝ, Good w ρ ∧ 1 / ((k : ℝ) + 1) ≤ ρ}
  have hmono : Monotone Sk := by
    intro k l hkl w hw
    obtain ⟨hwS, ρ, hG, hρ⟩ := hw
    refine ⟨hwS, ρ, hG, le_trans ?_ hρ⟩
    have hk : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkl
    exact one_div_le_one_div_of_le (by positivity) hk
  have htend : Tendsto (fun β => (K : ℝ≥0∞) * ENNReal.ofReal (Mb β)) (𝓝[>] (0 : ℝ))
      (𝓝 ((K : ℝ≥0∞) * ENNReal.ofReal (Mb 0))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hMb.tendsto) (Or.inr ENNReal.coe_ne_top)
  have hk (k : ℕ) : ν (Φ '' Sk k) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Mb 0) := by
    refine ge_of_tendsto htend ?_
    have hpos : 0 < min βstar (βk k) := lt_min hβstar (hβk k)
    filter_upwards [Ioo_mem_nhdsGT hpos] with β hβ
    have hβI : β ∈ Ioc (0 : ℝ) (min βstar (βk k)) := ⟨hβ.1, hβ.2.le⟩
    have hvit := X.volume_image_le_of_charged_centers hJ (μ β) Φ (Sk k) Rmax K (by
      intro w hw
      obtain ⟨hwS, ρ, hG, hρ⟩ := hw
      exact hcharge k β hβI w hwS ρ hG hρ)
    exact hvit.trans (mul_le_mul_right (hmass β ⟨hβ.1, hβ.2.le.trans (min_le_left _ _)⟩) _)
  obtain ⟨B, -, hBsub, hBle⟩ := exists_measurable_hull_of_monotone_image_bounds ν Φ Sk hmono _ hk
  have hcover : S ⊆ ⋃ k, Sk k := by
    intro w hw
    obtain ⟨ρ, hρ, hG⟩ := hS w hw
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
    exact mem_iUnion.mpr ⟨n, hw, ρ, hG, hn.le⟩
  exact (measure_mono ((image_mono hcover).trans hBsub)).trans hBle

end RicciFlow.Bamler.Structure
