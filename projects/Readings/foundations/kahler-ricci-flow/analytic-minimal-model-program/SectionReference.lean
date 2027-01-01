/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DivisorReference
import RicciFlow.Analysis.Elliptic.DivisorResolution
import RicciFlow.Analysis.Elliptic.GeometricPatches
import RicciFlow.Analysis.Elliptic.ProjectionProduct

/-! # Spatial comparison from the common divisor presentation -/

open Filter Set Topology

namespace MeasureTheory

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {n d N : ℕ}
  {V : Measure Z} {b J : Z → ℝ} {ρ : Fin d → Z → ℝ} {a : Fin d → ℝ} {δ : ℕ → ℝ}
  {φ : Fin N → (Fin n → ℂ) → Z} {α : Fin N → Fin n → ℝ} {β : Fin N → Fin n → ℕ}
  {P : ℕ → Set (Z → ℝ)} {m : ℕ → (Z → ℝ) → Measure Z}

/-- Smooth positive weighted measure at a positive parameter. -/
noncomputable def sectionMeasure (V : Measure Z) (b : Z → ℝ) (ρ : Fin d → Z → ℝ)
    (a : Fin d → ℝ) (δ : ℕ → ℝ) (j : ℕ) : Measure Z :=
  V.withDensity (fun x => ENNReal.ofReal (sectionVolume b ρ a (δ j) x))

/-- The same reference will be used for spatial and product comparison. -/
theorem HasDivisorResolution.reference [CompactSpace Z] [OpensMeasurableSpace Z]
    (res : HasDivisorResolution V b ρ a J φ α β) [IsFiniteMeasure V] (nz : V ≠ 0)
    (small : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0))
    (sol : HasPrescribedMetrics V (fun j => sectionVolume b ρ a (δ j)) J δ n P m) :
    HasSpatialReference P m (sectionMeasure V b ρ a δ) :=
  sol.reference (res.charts.positive.mono fun _ h => h.2) small lim
    (res.smoothing (fun j => ⟨(small j).1.le, (small j).2⟩) lim) nz
    (fun j => res.weights.continuous_volume (small j).1)
    (fun j => res.weights.smooth_positive (small j).1)

namespace RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {C : RegularMassChart X Y n} {τ σ : Measure X} {θ : Measure Y}
  {D : I → Real.LeviMean Y} {v : Y → ℝ} {h : ℝ} {κ : X → Z} {q : Z → Y}

/-- The equations and geometry required on the spatial model. -/
def HasSpatialEquations (C : RegularMassChart X Y n) (D : I → Real.LeviMean Y)
    (τ : Measure X) (θ : Measure Y) (κ : X → Z) (q : Z → Y)
    (b : Z → ℝ) (ρ : Fin d → Z → ℝ) (a : Fin d → ℝ) (δ : ℕ → ℝ)
    (P : ℕ → Set (Z → ℝ)) (m : ℕ → (Z → ℝ) → Measure Z) (V : Measure Z)
    (h : ℝ) (v : Y → ℝ) : Prop :=
  ∃ (U : ℕ → Y → ℝ) (old : ℕ → Z → ℝ)
    (H : X → Matrix (Fin n) (Fin n) ℂ) (r : X → ℝ),
    HasSmoothedEquations C.inclusion κ q δ v U old h P m (sectionMeasure V b ρ a δ) ∧
    C.HasLiftedVolumes τ κ V δ old U m H r ∧
    C.HasGeometricPatches D τ θ κ b ρ δ h (fun j => old j ∘ κ) U H r

/-- Supply the two parts of the spatial approximation data. -/
theorem HasSpatialEquations.spatial [OpensMeasurableSpace X] [CompactSpace Y]
    [CompactSpace Z] [OpensMeasurableSpace Z] [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    [σ.IsOpenPosMeasure] (mq : Measurable q)
    (mass : σ.map C.inclusion =
      (V.withDensity (fun z => ENNReal.ofReal (sectionVolume b ρ a 0 z))).map q)
    (eq : C.HasSpatialEquations D τ θ κ q b ρ a δ P m V h v)
    (lift : IsRegularLift κ ρ) (over : ∀ x, q (κ x) = C.inclusion x)
    (data : HasDivisorWeights b ρ a) (ref : HasSpatialReference P m (sectionMeasure V b ρ a δ))
    (small : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0))
    (cv : Continuous v) (hh : 0 < h) : C.HasSpatialData D τ σ θ h v := by
  obtain ⟨U, old, H, r, smooth, vol, patches⟩ := eq
  obtain ⟨⟨L, bound⟩, prev, steps⟩ := smooth.restrict cv over small lim
  have law := vol.equation smooth data small (p := id) measurable_id continuous_id mq over
    mass (fun _ => rfl)
  exact ⟨U, patches.resolution law bound prev lift data small lim hh,
    Z, inferInstance, inferInstance, P, m, sectionMeasure V b ρ a δ, inferInstance, inferInstance,
    fun j => (data.measure V (small j).1).1, fun j => (data.measure V (small j).1).2,
    ref, steps⟩

end RegularMassChart

end MeasureTheory
