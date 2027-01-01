/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.ENNRealLipschitzGlobalization

/-! # A locally distance-preserving homeomorphism of length spaces is an isometry -/
noncomputable section
open Set Filter Topology
open scoped ENNReal Topology

theorem IsLengthSpace.edist_map_le_of_locally {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (hX : IsLengthSpace X)
    (f : X → Y) (hf : Continuous f)
    (hloc : ∀ p, ∀ᶠ q in 𝓝 p, edist (f p) (f q) ≤ edist p q) (x y : X) :
    edist (f x) (f y) ≤ edist x y := by
  have h := hX.ennreal_le_add_edist_of_locally_le
    (r := fun v => edist (f v) (f y)) (hf.edist continuous_const) (fun p _ => ?_) x y
  · simpa using h
  · filter_upwards [hloc p] with q hq
    calc
      edist (f p) (f y) ≤ edist (f p) (f q) + edist (f q) (f y) := edist_triangle _ _ _
      _ ≤ edist (f q) (f y) + edist p q := by rw [add_comm]; gcongr

theorem IsLengthSpace.isometry_of_locally_edist_eq {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (hX : IsLengthSpace X) (hY : IsLengthSpace Y)
    (e : X ≃ₜ Y) (hloc : ∀ p, ∀ᶠ q in 𝓝 p, edist (e p) (e q) = edist p q) : Isometry e := by
  intro x y
  apply le_antisymm (hX.edist_map_le_of_locally e e.continuous (fun p => (hloc p).mono
    fun _ h => h.le) x y)
  have hrev (p : Y) : ∀ᶠ q in 𝓝 p, edist (e.symm p) (e.symm q) ≤ edist p q := by
    filter_upwards [e.symm.continuous.continuousAt.tendsto.eventually (hloc (e.symm p))] with q hq
    simpa using hq.ge
  simpa using hY.edist_map_le_of_locally e.symm e.symm.continuous hrev (e x) (e y)
