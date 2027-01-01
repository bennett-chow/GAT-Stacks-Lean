/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviOverlap
import OriginalDiscTraceGlueSources

/-! # The moving Schwarz field of the original projective ratios -/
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

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

/-- On the actual resolution open construct the proper logarithm
and its smooth moving trace from the given regular patches. -/
def nativeDiscHeatSchwarzContract : Prop :=
  ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
  ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
    nativeDiscLocalValues m ε →
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] (Ω : TopologicalSpace.Opens Y)
    (hn : Nonempty Ω) [SigmaCompactSpace Ω],
    (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O)) →
  ∀ (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (a : Y → β),
    (∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ x, x ∈ (c x).source ∧ IsOpen (U x) ∧ U x ⊆ (c x).target ∧ c x x ∈ U x) →
    (∀ x, ∀ z ∈ U x, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) z (a x)) →
    ∀ {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) D),
    IsSolutionOn S → ∀ T : ℝ, 0 < T → Ioo 0 T ⊆ D.regular →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    let g := S.family.metric
    let Δ := fun t => laplacian (LeviCivita (g t)) (g t)
    let C := fun x => (c x).subtypeRestr hn
    let Z := fun x y k => nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (v (a x))
      (Away.isLocalizationElem (hv (a x)) (hv k)) y
    ∃ (W : TopologicalSpace.Opens Ω) (L : Ω → ℝ) (Q : ℝ → Ω → ℝ),
      let A := fun t y => Real.log (1 + Q t y)
      nativeProperLog (E := E) W L ∧
      (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
        (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω g', x ∈ W) ∧
        (CanonicalKahlerPotential.IsKahler g' → ∀ x ∈ W, ∀ u, 0 ≤ hermitianHessian g' L x u u)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun z : ℝ × Ω => Q z.1 z.2) (Ioo 0 T ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun z : ℝ × Ω => A z.1 z.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ x ∈ W, ∀ t ∈ Ioo 0 T, 4 * Q t x = Δ t L x) ∧
      (∀ x, ∀ z ∈ U x ∩ (C x).target, let y := (C x).symm z
        ∃ F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯,
          (∀ w, let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (C x).symm z w
            nativeDiscLevi (fun q => Real.log (∑ k, ‖Z x q k‖ ^ 2)) z w =
              manifoldDdc J F F.contMDiff y ![u, J y u]) ∧
          ∀ t ∈ Ioo 0 T, 4 * Q t y = Δ t F y) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ Q t x ∧ deriv (fun r => A r x) t - Δ t (A t) x ≤ 8 * Q t x

open private restricted_atlas from OriginalDiscPullbackMetricSources

/-- The same degree-one ratios work at omitted points. They supply
both the physical trace germ and the lift for the Schwarz estimate. -/
theorem native_disc_heat_schwarz : nativeDiscHeatSchwarzContract 𝒜 := by
  intro M X _ p i _ β _ v hv ha Y _ _ _ m ε _ hm E _ _ _ _ _ Ω hn _ ho c U a hc hu hr
    D S hS T hT hreg hk g Δ C Z
  let h := g (T / 2)
  obtain ⟨W, L, hp, hμ, hW⟩ := native_disc_heat_log 𝒜 p i v hv ha m ε hm Ω hn ho h c U a hc hu hr
  let H := fun x y => Real.log (∑ k, ‖Z x y k‖ ^ 2)
  have hat (x) := restricted_atlas Ω hn (c x) (hc x)
  have hH (x) (y) (hy : y ∈ U x) : ContDiffAt ℝ ∞ (H x) y :=
    (native_disc_log_denominator 𝒜 (p ≫ i) v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) y (a x) (hr x y hy)).2
  have patch (x) (z) (hz : z ∈ U x ∩ (C x).target) :=
    native_disc_levi_overlap W L (C x) (U x) (H x) z hp.1 (hat x) (hu x).2.1 hz (hH x)
      (fun g' hg y hy hyW => ((hW g').2 hg).2 x y hy hyW)
  let Fit := fun q (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) =>
    ∀ᶠ y in 𝓝 q, y ∈ W → ∀ t ∈ Ioo 0 T, Δ t F y = Δ t L y
  have fit (q : Ω) (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      (hf : ∀ᶠ y in 𝓝 q, y ∈ W → ∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
        CanonicalKahlerPotential.IsKahler g' →
        laplacian (LeviCivita g') g' F y = laplacian (LeviCivita g') g' L y) : Fit q F := by
    filter_upwards [hf] with y hy using fun hw t ht => hy hw (g t) (hk t ht)
  have loc (q : Ω) : ∃ (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      (d : OpenPartialHomeomorph Ω E) (G : E → β → ℂ),
      Fit q F ∧ d ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Ω ∧ q ∈ d.source ∧
      (∃ j, G (d q) j ≠ 0) ∧ (∀ᶠ z in 𝓝 (d q), ContDiffAt ℂ ∞ G z) ∧
      (⇑F ∘ d.symm =ᶠ[𝓝 (d q)] fun z => Real.log (∑ j, ‖G z j‖ ^ 2)) := by
    let x := q.val
    have hx : q ∈ (C x).source := by
      rw [show (C x).source = Subtype.val ⁻¹' (c x).source from (c x).subtypeRestr_source hn]
      exact (hu x).1
    have hz : C x q ∈ U x := (hu x).2.2.2
    obtain ⟨F, hf, _, he⟩ := patch x (C x q) ⟨hz, (C x).map_source hx⟩
    have ht := fit _ F he
    rw [(C x).left_inv hx] at ht
    have hZ := native_disc_regular_lifts 𝒜 (p ≫ i) v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (U x) (a x) (hu x).2.1 (hr x)
    refine ⟨F, C x, Z x, ht, hat x, hx, ⟨a x, ?_⟩, ?_, hf⟩
    · exact ((hZ.2.1 _ hz).trans_ne one_ne_zero)
    filter_upwards [(hu x).2.1.mem_nhds hz] with y hy
    exact (hZ.1 y hy).contDiffAt
  obtain ⟨Q, hs, ha', heq, he, hbound⟩ :=
    native_disc_trace_schwarz S hS 0 T hT hreg hk h W L hμ loc
  refine ⟨W, L, Q, hp, fun g' => ⟨(hW g').1, fun h' => ((hW g').2 h').1⟩,
    hs, ha', heq, ?_, hbound⟩
  intro x z hz y
  obtain ⟨F, _, hform, hf⟩ := patch x z hz
  exact ⟨F, hform, (he y F (fit _ F hf)).self_of_nhds⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_heat_schwarz))

end DifferentialGeometry.PDE.RicciFlow
end
