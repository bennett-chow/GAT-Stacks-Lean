/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceCeiling
import OriginalDiscReverseMarginSources

/-! # A single physical trace for both target comparisons -/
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

/-- Use the same physical trace to obtain the lag margin and
to compare the prescribed target form with the evolving metric. -/
def nativeDiscTargetControlContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜)
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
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
    ∀ (P : ∀ x, ({l : β // l ≠ a x} → ℂ) → ℝ) (B : Form E Ω 2)
      {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) D),
    IsSolutionOn S → ∀ T : ℝ, 0 < T → Ioo 0 T ⊆ D.regular →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    let g := S.family.metric
    let Δ := fun t => laplacian (LeviCivita (g t)) (g t)
    let C := fun x => (c x).subtypeRestr hn
    let Z := fun x y k => nativeDiscPatchEval 𝒜 i (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (v (a x))
      (Away.isLocalizationElem (hv (a x)) (hv k)) y
    let ψ := fun x z (l : {l : β // l ≠ a x}) => Z x z l
    (∀ x, ∀ z ∈ U x, ContDiffAt ℝ 2 (P x) (ψ x z)) →
    (∀ x, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P x) (ψ x (c x x)) w) →
    (∀ x, ∀ z ∈ U x ∩ (C x).target, ∀ w, let y := (C x).symm z
      let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (C x).symm z w
      nativeDiscLevi (P x ∘ ψ x) z w = B y ![u, J y u]) →
    (∀ x, ∀ u : TangentSpace 𝓘(ℝ, E) x, 0 ≤ B x ![u, J x u]) →
    ∃ (Q : ℝ → Ω → ℝ) (r : ℝ),
      let A := fun t y => Real.log (1 + Q t y)
      0 < r ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun z : ℝ × Ω => Q z.1 z.2) (Ioo 0 T ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun z : ℝ × Ω => A z.1 z.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ x, ∃ F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯,
        (∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
          r * manifoldDdc J F F.contMDiff x e ≤ B x e) ∧
        ∀ t ∈ Ioo 0 T, 4 * Q t x = Δ t F x) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ Q t x ∧ deriv (fun s => A s x) t - Δ t (A t) x ≤ 8 * Q t x ∧
        ∀ u : TangentSpace 𝓘(ℝ, E) x,
          r * B x ![u, J x u] ≤ 4 * Q t x * (g t).inner x u u

open private restricted_atlas from OriginalDiscPullbackMetricSources

/-- Use both estimates on one refined chart at each point.
The upper comparison uses only the nonnegative Levi trace. -/
theorem native_disc_target_control : nativeDiscTargetControlContract 𝒜 := by
  intro M i β _ _ v hv ha Y _ _ _ m ε _ hm E _ _ _ _ _ Ω hn _ c U a hc hu hZ P B I S
    hS T hT hreg hk g Δ C Z ψ hp hpa hmatch hB
  let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
  have hcoord (p) (z) (hz : z ∈ U p) :=
    native_disc_affine_coordinates (a p) (P p) (Z p z) (hp p z hz)
  let G := fun p => P p ∘ ψ p
  obtain ⟨b, V, r, _, hr, hs⟩ :=
    native_disc_target_margins 𝒜 i v hv m ε c U a (fun p => P p ∘ D p) G hu hZ
      (fun p z hz => ⟨(hcoord p z hz).1, fun _ => rfl⟩)
      (fun p => (hcoord p _ (hu p).2.2.2).2 (hpa p))
  obtain ⟨_, _, Q, _, _, hq, hlog, _, hchart, hineq⟩ :=
    native_disc_target_schwarz 𝒜 i v hv ha m ε hm Ω hn c U a hc hu hZ S hS T hT hreg hk
  have bound (x : Ω) : ∃ F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯,
      (∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
        r * manifoldDdc J F F.contMDiff x e ≤ B x e ∧
          r * B x e ≤ manifoldDdc J F F.contMDiff x e) ∧
      ∀ t ∈ Ioo 0 T, 4 * Q t x = Δ t F x := by
    let j := b x.val
    obtain ⟨hx, _, hsub, hz, hle⟩ := hs x.val
    have hx' : x ∈ (C j).source := by
      rw [show (C j).source = Subtype.val ⁻¹' (c j).source from (c j).subtypeRestr_source hn]
      exact hx
    let z := C j x
    have ht : z ∈ U j ∩ (C j).target := ⟨hsub hz, (C j).map_source hx'⟩
    obtain ⟨F, hF, htrace⟩ := hchart j z ht
    have hat := ComplexManifold.maximalAtlas_real (restricted_atlas Ω hn _ (hc j))
    have hd : (C j).MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hat).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hat).mdifferentiableOn (by simp)⟩
    have hm' (u : TangentSpace 𝓘(ℝ, E) ((C j).symm z)) :
        let e := ![u, J ((C j).symm z) u]
        let A := manifoldDdc J F F.contMDiff
        r * A ((C j).symm z) e ≤ B ((C j).symm z) e ∧
          r * B ((C j).symm z) e ≤ A ((C j).symm z) e := by
      obtain ⟨w, rfl⟩ := (hd.symm.mfderiv_bijective ht.2).2 u
      have hw := hle z hz w
      dsimp only [G] at hw
      rw [hmatch j z ht w, hF w] at hw
      exact hw
    have he : (C j).symm z = x := (C j).left_inv hx'
    dsimp only at hm' htrace
    rw [he] at hm' htrace
    exact ⟨F, hm', htrace⟩
  refine ⟨Q, r, hr, hq, hlog, ?_, ?_⟩
  · intro x
    obtain ⟨F, hf, he⟩ := bound x
    exact ⟨F, fun u => (hf u).1, he⟩
  intro t ht x
  refine ⟨(hineq t ht x).1, (hineq t ht x).2, ?_⟩
  intro u
  obtain ⟨F, hf, he⟩ := bound x
  rw [he t ht]
  exact (hf u).2.trans (native_disc_trace_ceiling (g t) (hk t ht) F x
    (fun w => (mul_nonneg hr.le (hB x w)).trans (hf w).2) u)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_target_control))

end DifferentialGeometry.PDE.RicciFlow
end
