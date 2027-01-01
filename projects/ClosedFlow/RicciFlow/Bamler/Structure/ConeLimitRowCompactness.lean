/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowAdapter
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousVaryingFull
import RicciFlow.VolumeDichotomy.AncientPoleLimit

/-! # The 𝔽-limit of closed source rows on expanding regular kernel slabs

Second step of the shared cone-limit engine. Closed unit sources with pole time
zero, regular kernel slabs and kernel starts tending to `-∞` give, as metric-flow
pairs `kernelSlabPair` (the original flow and the original kernel based at the
pole), a future-continuous `H_n`-concentrated limit pair over `(-∞, 0]` with a
singleton pole and one complete separable correspondence in which the
convergence on compact time intervals holds (Bamler III, Theorem 7.6, in the
corrected varying-interval form `exists_futureContinuous_limit_of_varying_intervals`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- Rows with pole time zero, regular kernel slabs and kernel starts tending to
`-∞` have an ancient `𝔽`-limit of their kernel-slab pairs. -/
theorem exists_kernelSlabPair_limit
    (X : ℕ → ClosedUnitRicciSource.{u} E) (h : ∀ i, (X i).HasRegularKernelSlab)
    (htime : ∀ i, (X i).time = 0)
    (hstart : Tendsto (fun i => (X i).kernelStart) atTop atBot) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ Iic (0 : ℝ),
          R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
        R.HasSingletonSlice 0 ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (varyingFamily
              (I := fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)
              (fun n => (X (φ n)).kernelSlabPair (h (φ n))) R o).flow) (Iic (0 : ℝ)),
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
          ConvergesWithinOnCompacts (varyingFamily
              (I := fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)
              (fun n => (X (φ n)).kernelSlabPair (h (φ n))) R) C ∅ := by
  let I : ℕ → Set ℝ := fun n => Icc (X n).kernelStart (X n).time
  have hsup : sSup (Iic (0 : ℝ)) = 0 := csSup_Iic
  have hmem (t : ℝ) : t ∈ Iic (0 : ℝ) ↔ ∀ᶠ n in atTop, t ∈ I n := by
    constructor
    · intro ht
      filter_upwards [hstart.eventually (eventually_le_atBot t)] with n hn
      exact ⟨hn, by rw [htime n]; exact ht⟩
    · intro ht
      obtain ⟨n, hn⟩ := ht.exists
      have h2 := hn.2
      rw [htime n] at h2
      exact h2
  have hIsup (n : ℕ) : I n ⊆ Iic (sSup (Iic (0 : ℝ))) := by
    rw [hsup]
    intro t ht
    have h2 := ht.2
    rw [htime n] at h2
    exact h2
  have hJ (n : ℕ) : Iic (0 : ℝ) ∩ {sSup (Iic (0 : ℝ))} ⊆ I n := by
    rintro t ⟨-, rfl⟩
    rw [hsup]
    exact ⟨(htime n) ▸ (h n).1.le, (htime n).ge⟩
  obtain ⟨φ, hφ, -, -, -, R, hR, hfc, hRb, -, -, C, hCc, hCs, -, hnorm, -⟩ :=
    exists_futureContinuous_limit_of_varying_intervals (I := I) (Iinf := Iic (0 : ℝ))
      (H := bamlerHn (Module.finrank ℝ E)) (V := 0) (b := fun _ => 1) (r := 1)
      (fun _ => ordConnected_Icc) ordConnected_Iic bddAbove_Iic hIsup hmem zero_lt_one
      (fun _ _ => zero_lt_one) (fun n => (X n).kernelSlabPair (h n))
      (fun n => (X n).kernelSlabPair_isFullyDefinedOn (h n))
      (fun n => (X n).kernelSlabPair_compactnessBounds (h n) (hJ n) zero_le_one
        (fun _ _ => le_rfl))
  have hT : sSup (Iic (0 : ℝ)) ∈ Iic (0 : ℝ) := by
    rw [hsup]
    exact mem_Iic.mpr (le_refl (0 : ℝ))
  have hp := RicciFlow.VolumeDichotomy.hasSingletonSlice_of_terminal_zero_variance R hT
    (hRb _ Subset.rfl)
  rw [hsup] at hp
  exact ⟨φ, hφ, R, hR, hfc, hRb, hp, C, hCc, hCs, hnorm⟩

end RicciFlow.Bamler.Structure
