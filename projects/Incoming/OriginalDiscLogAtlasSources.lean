/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogAtlas
import OriginalDiscLagReactionSources

/-! # The Schwarz field of an arbitrary projective target map -/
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

/-- The projective map need not be an isomorphism on Ω.
A full measure logarithm is used only for matching germs. -/
def nativeDiscTargetSchwarzContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜)
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
  ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
    nativeDiscLocalValues m ε →
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] (Ω : TopologicalSpace.Opens Y)
    (hn : Nonempty Ω) [SigmaCompactSpace Ω],
  ∀ (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (a : Y → β),
    (∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ x, x ∈ (c x).source ∧ IsOpen (U x) ∧ U x ⊆ (c x).target ∧ c x x ∈ U x) →
    (∀ x, ∀ z ∈ U x, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) z (a x)) →
    ∀ {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) D),
    IsSolutionOn S → ∀ T : ℝ, 0 < T → Ioo 0 T ⊆ D.regular →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    let g := S.family.metric
    let Δ := fun t => laplacian (LeviCivita (g t)) (g t)
    let C := fun x => (c x).subtypeRestr hn
    let Z := fun x y k => nativeDiscPatchEval 𝒜 i (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (v (a x))
      (Away.isLocalizationElem (hv (a x)) (hv k)) y
    ∃ (W : TopologicalSpace.Opens Ω) (L : Ω → ℝ) (Q : ℝ → Ω → ℝ),
      let A := fun t y => Real.log (1 + Q t y)
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ L (W : Set Ω) ∧
      (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
        ∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω g', x ∈ W) ∧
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

/-- Push the reference measure to the full resolution to select
one degree-one section. The gluing only uses the region where
its normalized squared norm is positive. -/
theorem native_disc_target_schwarz : nativeDiscTargetSchwarzContract 𝒜 := by
  intro M i β _ v hv ha Y _ _ _ m ε _ hm E _ _ _ _ _ Ω hn _ c U a hc hu hr D S hS T hT
    hreg hk g Δ C Z
  let h := g (T / 2)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) Ω h
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite h
  let Y' : TopologicalSpace.Opens Y := ⊤
  let j : Ω → Y' := fun x => ⟨x.val, Set.mem_univ _⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hopen (y : Y) : y ∈ Y' ↔ ∃ k, i (m y) ∈ Proj.basicOpen 𝒜 (v k) :=
    ⟨fun _ => (native_disc_proj_cover 𝒜 v hv ha).1 (i (m y)), fun _ => Set.mem_univ _⟩
  obtain ⟨u, q, D₀, hD, hq, hpos, hval⟩ :=
    native_disc_full_section 𝒜 i v hv ha one_pos v hv m ε hm Y' (μ.map j) hopen
  let W : TopologicalSpace.Opens Ω :=
    ⟨{x | 0 < q x.val}, isOpen_lt continuous_const (hq.comp continuous_subtype_val)⟩
  have hμ : ∀ᵐ x ∂μ, x ∈ W :=
    ae_of_ae_map hj.measurable.aemeasurable (hpos _ (fun _ e => e))
  have hW (g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω) :
      ∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω g', x ∈ W := by
    rw [riemannianVolumeMeasure_eq_withDensity h g']
    apply withDensity_absolutelyContinuous
    exact hμ
  let L := fun x : Ω => 1 - (1 / ((1 : ℕ) : ℝ)) * Real.log (q x.val)
  let H := fun x y => Real.log (∑ k, ‖Z x y k‖ ^ 2)
  have hat (x) := restricted_atlas Ω hn (c x) (hc x)
  have hH (x) (y) (hy : y ∈ U x) : ContDiffAt ℝ ∞ (H x) y :=
    (native_disc_log_denominator 𝒜 i v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) y (a x) (hr x y hy)).2
  have cover (x : Ω) : ∃ y, x ∈ (C y).source ∧ C y x ∈ U y := by
    refine ⟨x.val, ?_, (hu x.val).2.2.2⟩
    rw [show (C x.val).source = Subtype.val ⁻¹' (c x.val).source from
      (c x.val).subtypeRestr_source hn]
    exact (hu x.val).1
  obtain ⟨hp, patch⟩ := native_disc_log_atlas W L C U H hat (fun x => (hu x).2.1) cover hH (by
    intro x z hz hw
    let w := fun k y => Z x y k
    let F := fun y => ∑ k, (u k : ℂ) * w k y
    let q' := fun y => q (((C x).symm y).val)
    let t := fun y => ∑ k, ‖w k y‖ ^ 2
    have hreg' := hr x z hz.1
    have hF : ContDiffAt ℂ ∞ F z :=
      ContDiffAt.sum fun k _ => contDiffAt_const.mul (hreg'.2.2 k)
    have ht : 0 < t z := (native_disc_log_denominator 𝒜 i v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) z (a x) hreg').1
    have he : ∀ᶠ y in 𝓝 z, q' y = ‖F y‖ ^ 2 / (D₀ * t y ^ (1 : ℕ)) := by
      filter_upwards [hreg'.1, (C x).open_target.mem_nhds hz.2] with y hy hy'
      refine (congrArg q ((c x).subtypeRestr_symm_apply hn hy')).trans ?_
      simp only [F, w, t, Z, nativeDiscPatchEval, dite_eq_left hy]
      exact ((hval ((c x).symm y)).2.2 (a x) hy).2
    obtain ⟨hl, hlev⟩ := native_disc_section_levi F w z q' D₀ 1 hD one_pos hF hreg'.2.2 ht hw he
    exact ⟨hl, fun b => (hlev b).2⟩)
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
    have hZ := native_disc_regular_lifts 𝒜 i v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (U x) (a x) (hu x).2.1 (hr x)
    refine ⟨F, C x, Z x, ht, hat x, hx, ⟨a x, ?_⟩, ?_, hf⟩
    · exact ((hZ.2.1 _ hz).trans_ne one_ne_zero)
    filter_upwards [(hu x).2.1.mem_nhds hz] with y hy
    exact (hZ.1 y hy).contDiffAt
  obtain ⟨Q, hs, ha', heq, he, hbound⟩ :=
    native_disc_trace_schwarz S hS 0 T hT hreg hk h W L hμ loc
  refine ⟨W, L, Q, hp, hW,
    hs, ha', heq, ?_, hbound⟩
  intro x z hz y
  obtain ⟨F, _, hform, hf⟩ := patch x z hz
  exact ⟨F, hform, (he y F (fit _ F hf)).self_of_nhds⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_target_schwarz))

end DifferentialGeometry.PDE.RicciFlow
end
