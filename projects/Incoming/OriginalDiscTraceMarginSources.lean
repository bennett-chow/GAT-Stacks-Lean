/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceMargin
import OriginalDiscLeviOverlapSources

/-! # Uniform source margin for the original moving Schwarz trace -/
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

/-- The positive margin is chosen on the compact source before
the physical time varies. Its affine loss is displayed explicitly. -/
def nativeDiscSchwarzBackgroundContract : Prop :=
  ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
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
    ∀ (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
      (B χ : Form E Ω 2) (f : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
    ∀ {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) D),
    IsSolutionOn S → ∀ T : ℝ, 0 < T → Ioo 0 T ⊆ D.regular →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    let g := S.family.metric
    let Δ := fun t => laplacian (LeviCivita (g t)) (g t)
    let C := fun x => (c x).subtypeRestr hn
    let Z := fun x y k => nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (v (a x))
      (Away.isLocalizationElem (hv (a x)) (hv k)) y
    let ψ := fun x y (l : {l : β // l ≠ a x}) => Z x y l
    (∀ x, ∀ z ∈ U x, ContDiffAt ℝ 2 (P x) (ψ x z)) →
    (∀ x, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P x) (ψ x (c x x)) w) →
    (∀ x, ∀ z ∈ U x ∩ (C x).target, ∀ w, let y := (C x).symm z
      let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (C x).symm z w
      nativeDiscLevi (P x ∘ ψ x) z w = B y ![u, J y u]) →
    (∀ x, ∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
      0 ≤ B x e + T * χ x e) →
    (∀ t ∈ Ioo 0 T, canonicalFundamentalForm (g t) =
      B + t • χ + manifoldDdc J (f t) (f t).contMDiff) →
    ∃ (W : TopologicalSpace.Opens Ω) (L : Ω → ℝ) (Q : ℝ → Ω → ℝ) (r : ℝ),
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
      0 < r ∧
      (∀ x, ∃ F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯,
        (∀ v : TangentSpace 𝓘(ℝ, E) x, let e := ![v, J x v]
          r * manifoldDdc J F F.contMDiff x e ≤ B x e) ∧
        ∀ t ∈ Ioo 0 T, 4 * Q t x = Δ t F x) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ Q t x ∧
        deriv (fun s => A s x) t - Δ t (A t) x ≤ 8 * Q t x ∧
        ΔG (g t) (f t) x + (1 - t / T) * r * (4 * Q t x) ≤ (Module.finrank ℝ E : ℝ)

open private restricted_atlas from OriginalDiscPullbackMetricSources

/-- Choose a single initial margin on the compact source and
use the compatible potential in the selected patch at every time. -/
theorem native_disc_schwarz_background : nativeDiscSchwarzBackgroundContract 𝒜 := by
  intro M X _ p₀ i _ β _ _ v hv ha Y _ _ _ m ε _ hm E _ _ _ _ _ Ω hn _ ho c U a hc hu hZ
    P B χ f I S hS T hT hreg hk g Δ C Z ψ hp hpa hmatch hend hflow
  let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
  have hd (p r : Y) (x : Y) (hx : x ∈ (c p).source) (hr : x ∈ (c r).source) :
      DifferentiableAt ℂ (c r ∘ (c p).symm) (c p x) := by
    have hxr : (c p).symm (c p x) ∈ (c r).source := by rwa [(c p).left_inv hx]
    have h := (contMDiffAt_of_mem_maximalAtlas (hc r) hxr).comp (c p x)
      (contMDiffAt_symm_of_mem_maximalAtlas (hc p) ((c p).map_source hx))
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have hcoord (p) (z) (hz : z ∈ U p) :=
    native_disc_affine_coordinates (a p) (P p) (Z p z) (hp p z hz)
  let G := fun p => P p ∘ ψ p
  obtain ⟨b, V, c₀, _, hc₀, hs⟩ :=
    native_disc_original_ambient 𝒜 (p₀ ≫ i) v hv m ε c U a (fun p => P p ∘ D p) G hu hd hZ
      (fun p z hz => ⟨(hcoord p z hz).1, fun _ => rfl⟩)
      (fun p => (hcoord p _ (hu p).2.2.2).2 (hpa p))
  obtain ⟨W, L, Q, hproper, hW, hq, hlog, hΔ, hchart, hineq⟩ :=
    native_disc_heat_schwarz 𝒜 p₀ i v hv ha m ε hm Ω hn ho c U a hc hu hZ S hS T hT hreg hk
  have bound (x : Ω) : ∃ F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯,
      (∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
        c₀ * manifoldDdc J F F.contMDiff x e ≤ B x e) ∧
      (∀ t ∈ Ioo 0 T, 4 * Q t x = Δ t F x) ∧
      ∀ t ∈ Ioo 0 T, ΔG (g t) (f t) x + (1 - t / T) * c₀ * (4 * Q t x) ≤
        (Module.finrank ℝ E : ℝ) := by
    let j := b x.val
    obtain ⟨hx, _, hsub, hz, hle⟩ := hs x.val
    have hx' : x ∈ (C j).source := by
      rw [show (C j).source = Subtype.val ⁻¹' (c j).source from (c j).subtypeRestr_source hn]
      exact hx
    let z := C j x
    have ht : z ∈ U j ∩ (C j).target := ⟨hsub hz, (C j).map_source hx'⟩
    obtain ⟨F, hF, htrace⟩ := hchart j z ht
    have hm' := native_disc_trace_margin B (C j) z c₀ F (G j)
      (fun y => Real.log (∑ l, ‖Z j y l‖ ^ 2)) (restricted_atlas Ω hn _ (hc j)) ht.2
      (hle _ hz) (hmatch j z ht) hF
    have he : (C j).symm z = x := (C j).left_inv hx'
    dsimp only at hm' htrace
    rw [he] at hm' htrace
    refine ⟨F, hm'.1, htrace, ?_⟩
    intro t ht'
    rw [htrace t ht']
    exact hm'.2 (g t) χ (f t) T t (hk t ht') ht' (hend x) (hflow t ht')
  refine ⟨W, L, Q, c₀, hproper, hW, hq, hlog, hΔ, hc₀, ?_, ?_⟩
  · intro x
    obtain ⟨F, hF, ht, _⟩ := bound x
    exact ⟨F, hF, ht⟩
  intro t ht x
  obtain ⟨_, _, _, hb⟩ := bound x
  exact ⟨(hineq t ht x).1, (hineq t ht x).2, hb t ht⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_schwarz_background))

end DifferentialGeometry.PDE.RicciFlow
end
