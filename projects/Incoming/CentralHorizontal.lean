/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CentralHorizontalInputs

/-! # The horizontal estimate without a supplied grid or metric comparison at its nodes -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Matrix ComplexOrder
local notation "d" => Module.finrank ℂ E
local notation "ι" => Fin d

variable {S Λ : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩

open FCapacityPotentialRicciFlow
variable [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [CompactSpace S] [BorelSpace S]
local notation "n" => Module.finrank ℝ E

omit [CompactSpace G] in
/-- Open positivity is forced by the physical volume equation at any
one positive clock. No smoothness of the reference weight is needed. -/
private theorem open_of_physical_volume (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (g : SmoothRiemannianMetric I Ω) (μ : Measure Ω) (w : Ω → ENNReal)
    (eq : kahlerVolume g = μ.withDensity w) : μ.IsOpenPosMeasure := by
  have : (riemannianVolumeMeasure I Ω g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  constructor
  intro U op ne h0
  have hzero : kahlerVolume g U = 0 := by
    rw [eq]
    exact withDensity_absolutelyContinuous _ _ h0
  unfold kahlerVolume at hzero
  rw [withDensity_apply_eq_zero measurable_const] at hzero
  have pos : 0 < ENNReal.ofReal ((d).factorial : ℝ) := ENNReal.ofReal_pos.mpr (by positivity)
  simp only [pos.ne', ne_eq, not_false_eq_true, Set.ofPred_true, univ_inter] at hzero
  exact op.measure_ne_zero _ ne hzero

/-- The regular scalar mesh selects its own metrics on the common open.
Only the initial comparison survives in the final coefficient. -/
theorem central_horizontal (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S d) (H : Ω → Matrix ι ι ℂ)
    (e : Ω → Module.Basis ι ℂ E) (h : SmoothRiemannianMetric J B) (f : G → B)
    (L : ℝ → Λ → Real.LeviMean S) : CentralHorizontal Ω C H e h f L := by
  unfold CentralHorizontal
  intro F₀ kh hol inj κ a hk curv ha hn q kq W pos hW A χ slope T b poles chart
    V _ _ _ σ r P m φ D Q μ data smooth path law init t ht short
  have : μ.IsOpenPosMeasure := open_of_physical_volume Ω _ _ _ (law t ht)
  obtain ⟨s, u, grid, last, mesh, reg, conv⟩ := central_mesh data t ht
  obtain ⟨top, stop, _, _, _, _, eq, _, _, _, _, steps, proper, _⟩ := data
  obtain ⟨herm, hp, endForm⟩ := path t ⟨ht.1.le, ht.2⟩
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ F₀ := hol.comp contMDiff_subtype_val
  refine implicit_horizontal (Q t) h F₀ herm kh hf inj q kq W pos hW A χ slope
    a κ t T b hn ha curv ht stop short poles (φ t) hp endForm P m (φ 0) s u
      grid last mesh ?_ conv
  intro N
  have mk (k : ℕ) (klt : k < N + 1) :
      ∃ g : SmoothRiemannianMetric I Ω, CanonicalKahlerPotential.IsKahler g ∧
      (∃ hu : ContMDiff I 𝓘(ℝ) ∞ (u N (k+1)), canonicalFundamentalForm g =
        A + s N (k+1) • χ + manifoldDdc canonicalRealTangentJ _ hu) ∧
      m (s N (k+1)) (u N (k+1)) = kahlerVolume g ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x v,
        c * h.inner (F₀ x) (mfderiv I J F₀ x v) (mfderiv I J F₀ x v) ≤ g.inner x v v := by
    have next := (grid N).time klt
    have inc := (grid N).inc k klt
    obtain ⟨v, Z, cv, rep, approx, sm⟩ := smooth _ _ inc next (u N k) (by
      cases k with
      | zero => exact Or.inl ⟨(grid N).start, (grid N).init⟩
      | succ i =>
        have hi : i < N + 1 := by omega
        exact Or.inr ⟨((grid N).time hi).1, (reg N i hi).1⟩)
    let y := s N (k+1)
    have hy : y ∈ Ioo 0 b := ⟨next.1, next.2.trans_lt stop⟩
    obtain ⟨z, cz, ez, strict⟩ := proper y next
    have ry : φ y ∈ (C.atTime H y).regularOutputs (L y) :=
      ⟨eq.smooth y hy, eq.positive y hy, z, cz, ez, strict⟩
    obtain ⟨hermy, sy, hyform⟩ := path y ⟨hy.1.le, next.2⟩
    have rate : D y = (C.atTime H y).volumeSpeed r (φ y) := funext (eq.rate y hy)
    have mvol := law y next
    rw [rate] at mvol
    have solution := (grid N).solve k klt
    rw [rep] at solution
    obtain ⟨g, hw, kg, eg, mg, lower⟩ :=
      smoothed_node Ω (C.atTime H y) e h f _ _ σ μ r _ _ kh hol κ hk curv
        (chart y next).1 (chart y next).2 V (steps.model y hy) (steps.frame y hy)
        _ ry sy _ hermy hyform mvol _ v Z (sub_pos.mpr inc) cv approx sm _ solution
    exact ⟨g, kg, ⟨hw, eg⟩, mg, lower⟩
  let : Nonempty (SmoothRiemannianMetric I Ω) := ⟨Q 0⟩
  choose! new node using mk
  let g : ℕ → SmoothRiemannianMetric I Ω := fun i => Nat.casesOn i (Q 0) new
  refine ⟨g, init, ?_, ?_⟩
  · intro k hk₀
    cases k with
    | zero =>
      rw [(grid N).start, (grid N).init]
      exact path 0 ⟨le_rfl, top.le⟩
    | succ i => exact ⟨(node i hk₀).1.1, (node i hk₀).2.1⟩
  · intro k hk₀
    exact ⟨(node k hk₀).1, (reg N k hk₀).2.1, (node k hk₀).2.2⟩

end MMPCheck.Projective
end
