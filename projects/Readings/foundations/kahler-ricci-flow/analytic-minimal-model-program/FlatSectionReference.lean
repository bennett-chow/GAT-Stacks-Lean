/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionReference
import RicciFlow.Analysis.Elliptic.KltFlatStep

/-! # The prescribed spatial solution also controls the product equation -/

open Filter Set Topology

namespace MeasureTheory.RegularMassChart

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {n d : ℕ} {p : ℝ}
  {V : Measure Z} {b : Z → ℝ} {ρ : Fin d → Z → ℝ} {a : Fin d → ℝ} {δ : ℕ → ℝ}
  {P : ℕ → Set (Z → ℝ)} {m : ℕ → (Z → ℝ) → Measure Z}
  {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {C : RegularMassChart (X × AddCircle p × AddCircle p) (Y × AddCircle p × AddCircle p) (n + 1)}
  {τ : Measure (X × AddCircle p × AddCircle p)} {σ : Measure X} {θ : Measure Y}
  {ν : Measure (AddCircle p × AddCircle p)} {D : I → Real.LeviMean (Y × AddCircle p × AddCircle p)}
  {v : Y × AddCircle p × AddCircle p → ℝ} {h : ℝ} {κ : X → Z} {q : Z → Y}

/-- The lift keeps the elliptic curve coordinate fixed. The product
equation uses the spatial smoothing times the flat measure. -/
def HasFlatEquations
    (C : RegularMassChart (X × AddCircle p × AddCircle p) (Y × AddCircle p × AddCircle p) (n + 1))
    (D : I → Real.LeviMean (Y × AddCircle p × AddCircle p))
    (τ : Measure (X × AddCircle p × AddCircle p)) (θ : Measure Y)
    (ν : Measure (AddCircle p × AddCircle p)) (κ : X → Z) (q : Z → Y)
    (b : Z → ℝ) (ρ : Fin d → Z → ℝ) (a : Fin d → ℝ) (δ : ℕ → ℝ)
    (P : ℕ → Set (Z → ℝ)) (m : ℕ → (Z → ℝ) → Measure Z) (V : Measure Z)
    (h : ℝ) (v : Y × AddCircle p × AddCircle p → ℝ) : Prop :=
  ∃ (T : ℕ → Measure Z) (B : ℕ → RegularMassChart Z Z n) (M : ℕ → ℝ)
    (Q : ℕ → Set (Z × AddCircle p × AddCircle p → ℝ))
    (N : ℕ → (Z × AddCircle p × AddCircle p → ℝ) → Measure (Z × AddCircle p × AddCircle p))
    (U : ℕ → Y × AddCircle p × AddCircle p → ℝ)
    (old : ℕ → Z × AddCircle p × AddCircle p → ℝ)
    (H : X × AddCircle p × AddCircle p → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (r : X × AddCircle p × AddCircle p → ℝ),
    (∀ j, 0 < M j) ∧ (∀ j, ∀ w ∈ P j, (B j).HasSpatialVolume (T j) w (m j w)) ∧
    (∀ j, (B j).HasProductVolumes (T j) ν (M j) (Q j) (N j)) ∧
    HasSmoothedEquations C.inclusion (Prod.map κ id) (Prod.map q id) δ v U old h Q N
      (fun j => (sectionMeasure V b ρ a δ j).prod ν) ∧
    C.HasLiftedVolumes τ (Prod.map κ id) (V.prod ν) δ old U N H r ∧
    C.HasGeometricPatches D τ (θ.prod ν) (κ ∘ Prod.fst) b ρ δ h
      (fun j => old j ∘ Prod.map κ id) U H r

/-- The estimates above the product require the spatial reference only.
The smooth product solution itself need not be a sum of two functions. -/
theorem HasFlatEquations.product [Fact (0 < p)] [CompactSpace Y]
    [CompactSpace Z] [OpensMeasurableSpace Z] [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    [OpensMeasurableSpace (Z × AddCircle p × AddCircle p)]
    [OpensMeasurableSpace (X × AddCircle p × AddCircle p)]
    [IsFiniteMeasure ν] [(σ.prod ν).IsOpenPosMeasure] (mq : Measurable q)
    (mass : (σ.prod ν).map C.inclusion = ((V.prod ν).withDensity
      (fun z => ENNReal.ofReal (sectionVolume b ρ a 0 z.1))).map (Prod.map q id))
    (eq : C.HasFlatEquations D τ θ ν κ q b ρ a δ P m V h v)
    (lift : IsRegularLift κ ρ) (over : ∀ x, C.inclusion x = (q (κ x.1), x.2))
    (data : HasDivisorWeights b ρ a) (ref : HasSpatialReference P m (sectionMeasure V b ρ a δ))
    (small : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0))
    (cv : Continuous v) (hh : 0 < h) : C.HasFlatData D τ σ θ ν h v := by
  obtain ⟨T, B, M, Q, N, U, old, H, r, scale, spatial, product, smooth, vol, patches⟩ := eq
  obtain ⟨⟨L, bound⟩, prev, steps⟩ := smooth.restrict cv (fun x => (over x).symm) small lim
  have lift' : IsRegularLift (κ ∘ (Prod.fst : X × AddCircle p × AddCircle p → X)) ρ :=
    ⟨lift.continuous.comp continuous_fst, fun i x => lift.away i x.1⟩
  have law := vol.equation smooth data small (p := Prod.fst) measurable_fst continuous_fst
    (mq.prodMap measurable_id) (fun x => (over x).symm) mass (fun j =>
      prod_withDensity_left (data.measurable_volume (δ j)).ennreal_ofReal)
  exact ⟨U, patches.resolution law bound prev lift' data small lim hh,
    Z, inferInstance, inferInstance, P, m, sectionMeasure V b ρ a δ, T, n, B, M, Q, N,
    inferInstance, inferInstance, inferInstance,
    fun j => (data.measure V (small j).1).1, fun j => (data.measure V (small j).1).2,
    ref, scale, spatial, product, steps⟩

end MeasureTheory.RegularMassChart
