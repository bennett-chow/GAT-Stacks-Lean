/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLiftLog
import OriginalDiscGermHessianSources

/-! # Uniform integral cutoff cost for the full-measure heat open -/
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

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- One auxiliary open and proper logarithm work for every
physical metric. The cutoff cost on its restriction is uniform
over the original positive clocks. -/
def nativeDiscHeatCostContract : Prop :=
  ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
  ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
    nativeDiscLocalValues m ε →
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] (Ω : TopologicalSpace.Opens Y)
    [SigmaCompactSpace Ω], Nonempty Ω →
    (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O)) →
    0 < Module.finrank ℂ E →
  ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y) (C₀ C₁ : Form E Y 2)
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (a : Y → β),
    CanonicalKahlerPotential.IsKahler h → IsClosedReal11 C₀ → IsClosedReal11 C₁ →
    (∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ x, x ∈ (c x).source ∧ IsOpen (U x) ∧ U x ⊆ (c x).target ∧ c x x ∈ U x) →
    (∀ x, ∀ z ∈ U x, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) z (a x)) →
  ∀ {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) D),
    let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
    let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
    ∀ (q : SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (f : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      (R : Ω → ℝ) (χ : Form E Ω 2) (T : ℝ), 0 < T → B₀ + T • χ = B₁ →
      nativeDiscAffineClockPath q f S.family.metric R B₀ χ T →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∃ (W : TopologicalSpace.Opens Ω) (L : Ω → ℝ),
      nativeProperLog (E := E) W L ∧ nativeUniformOpenLog S 0 T W ∧
      ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
        (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω g, x ∈ W) ∧
        (CanonicalKahlerPotential.IsKahler g → ∀ x ∈ W, ∀ u, 0 ≤ hermitianHessian g L x u u)

open private restricted_atlas from OriginalDiscPullbackMetricSources

/-- The chosen heat logarithm fixes the open. Its negative has the
exact cancelling Levi form on the same twice restricted charts. -/
theorem native_disc_heat_cost : nativeDiscHeatCostContract 𝒜 := by
  intro M X _ p i _ β _ v hv ha Y _ _ _ m ε _ hm E _ _ _ _ _ Ω _ hn ho hdim h C₀ C₁
    c U a hh h₀ h₁ hc hu hr D S B₀ B₁ q f R χ T hT hend path hg
  obtain ⟨W, L, hp, hμ, hW⟩ := native_disc_heat_log 𝒜 p i v hv ha m ε hm Ω hn ho
    (h.restrictOpen Ω) c U a hc hu hr
  refine ⟨W, L, hp, ?_, fun g => ⟨(hW g).1, fun hk => ((hW g).2 hk).1⟩⟩
  have hw : Nonempty W := by
    let : Nonempty Ω := hn
    let : (riemannianVolumeMeasure 𝓘(ℝ, E) Ω (h.restrictOpen Ω)).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure _
    obtain ⟨x, hx⟩ := hμ.exists
    exact ⟨⟨x, hx⟩⟩
  let Z := fun x => nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ (c x).symm)
    (fun y => ε ((c x).symm y)) (v (a x))
  let F := fun x => Real.log ∘
    (fun y => ∑ k, ‖Z x (Away.isLocalizationElem (hv (a x)) (hv k)) y‖ ^ 2)
  have hF (x) (z) (hz : z ∈ U x) : ContDiffAt ℝ ∞ (F x) z :=
    (native_disc_log_denominator 𝒜 (p ≫ i) v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) z (a x) (hr x z hz)).2
  obtain ⟨C, hC, haux⟩ := native_disc_open_pole h hh c U F hc hu hF
  obtain ⟨l, he, hK, hl⟩ := native_disc_lift_log Ω hn W L hp
  have hneg (x : W) : l x.val.val ≤ 0 :=
    (he x).trans_le (neg_nonpos.mpr (zero_le_one.trans (hp.2.1 _ x.property)))
  obtain ⟨H, hH, hbound⟩ := native_disc_clock_ambient h hh C₀ C₁ h₀ h₁
  obtain ⟨hG, hν, hdom⟩ := hbound Ω
  have hlev := (native_disc_germ_hessian (h.restrictOpen Ω) hG W L hp.1).1
  have hproj := ((hW (h.restrictOpen Ω)).2 hG).2
  obtain ⟨P, _, hmin, hcomp, hpos⟩ := haux Ω W hw l hK hneg (by
    intro x z hz hj
    have ht := restricted_atlas Ω hn (c x) (hc x)
    obtain ⟨htz, hx, hd, heq⟩ := hl (c x) ht z ((hu x).2.2.1 hz) hj
    refine ⟨hd, fun w => ?_⟩
    have h₁ := hlev ((c x).subtypeRestr hn).symm z hx
      (contMDiffAt_symm_of_mem_maximalAtlas ht htz) w
    have h₂ := hproj x z ⟨hz, htz⟩ hx w
    have eq : nativeDiscLevi (F x) z w =
        nativeDiscLevi (L ∘ ((c x).subtypeRestr hn).symm) z w := h₂.symm.trans h₁
    rw [heq w, eq, add_neg_cancel])
  exact native_disc_nested_log S hdim (h.restrictOpen Ω) q f R B₀ χ T H hG hν path hH.le
    (fun t ht => ⟨hg t ht, hdom χ T hT hend t ⟨ht.1.le, ht.2.le⟩⟩)
    W P C hmin hcomp hC.le hpos 0 le_rfl

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_heat_cost))

end DifferentialGeometry.PDE.RicciFlow
end
