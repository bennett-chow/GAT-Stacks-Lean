/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogDenominator
import OriginalDiscOpenLeviSources

/-! # Uniform moving logarithmic cost on the prescribed projective open -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Take the projective open as given. The moving measure is
the volume of the original flow restricted to that very open. -/
def nativeDiscResolutionLogContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
  ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
    nativeDiscLocalValues m ε →
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y], 0 < Module.finrank ℂ E →
  ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y) (C₀ C₁ : Form E Y 2)
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (k : Y → β),
    CanonicalKahlerPotential.IsKahler h → IsClosedReal11 C₀ → IsClosedReal11 C₁ →
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) z (k p)) →
  ∀ (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) D),
    let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
    let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
    ∀ (q : SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (f : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      (R : Ω → ℝ) (χ : Form E Ω 2) (T : ℝ), 0 < T → B₀ + T • χ = B₁ →
      nativeDiscAffineClockPath q f S.family.metric R B₀ χ T →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∀ (W : TopologicalSpace.Opens Ω) (O : M.Opens), Nonempty W → IsCompact (O : Set M) →
      (∀ y, m y ∈ O ↔ y ∈ Set.range (fun x : W => (x.val.val : Y))) →
      ∀ a : ℝ, 0 ≤ a → nativeUniformOpenLog S a T W

/-- Use the exact common locus and its own physical volume.
All spatial constants are chosen before the moving slice. -/
theorem native_disc_resolution_log : nativeDiscResolutionLogContract 𝒜 := by
  intro M i _ β _ v hv ha Y _ _ _ m ε _ hm E _ _ _ _ _ hdim h C₀ C₁ c U k hh h₀ h₁
    hc hu hreg Ω _ D S B₀ B₁ q f R χ T hT hend path hg W O hn hO hw
  let Z := fun p => nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm)
    (fun y => ε ((c p).symm y)) (v (k p))
  let F := fun p => Real.log ∘
    (fun y => ∑ b, ‖Z p (Away.isLocalizationElem (hv (k p)) (hv b)) y‖ ^ 2)
  have hF (p) (z) (hz : z ∈ U p) : ContDiffAt ℝ ∞ (F p) z :=
    (native_disc_log_denominator 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) z (k p) (hreg p z hz)).2
  obtain ⟨C, hC, hp⟩ := native_disc_open_pole h hh c U F hc hu hF
  obtain ⟨u, _, he, hκ⟩ := native_disc_open_weight 𝒜 i O hO v hv ha m ε hm (E := E)
  obtain ⟨κ, _, hk, hneg, hl⟩ := hκ 1 zero_lt_one
  let l := fun y => κ * Real.log (u y)
  let j := fun x : W => (x.val.val : Y)
  have heq (y) : 0 < u y ↔ y ∈ range j := (he y).2.trans (hw y)
  have hK (z : ℝ) : IsCompact {y | y ∈ range j ∧ z ≤ l y} := by
    have hs : {y | y ∈ range j ∧ z ≤ l y} = {y | 0 < u y ∧ z ≤ l y} := by
      ext y
      exact and_congr_left' (heq y).symm
    rw [hs]
    exact hk z
  have hL := hp Ω W hn l hK (fun x => hneg _ ((heq _).mpr ⟨x, rfl⟩))
  obtain ⟨L, _, hmin, hcomp, hlev⟩ := hL (by
    intro p z hz hj
    obtain ⟨hs, hd⟩ := hl (c p).symm z (k p) ((heq _).mpr hj) (hreg p z hz)
    refine ⟨hs, fun w => ?_⟩
    simpa only [one_mul] using hd w)
  obtain ⟨H, hH, hbound⟩ := native_disc_clock_ambient h hh C₀ C₁ h₀ h₁
  obtain ⟨hG, hν, hdom⟩ := hbound Ω
  exact native_disc_nested_log S hdim (h.restrictOpen Ω) q f R B₀ χ T H hG hν path hH.le
    (fun t ht => ⟨hg t ht, hdom χ T hT hend t ⟨ht.1.le, ht.2.le⟩⟩)
    W L C hmin hcomp hC.le hlev

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_resolution_log))

end DifferentialGeometry.PDE.RicciFlow
end
