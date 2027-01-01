/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPatch
import OriginalDiscMarkingResidualSources

/-! # Parametrizations through the resolution pivots -/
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

open MvPolynomial

/-- At every missing boundary test each point of the principal
piece has a regular parametrization in the chosen resolution chart. -/
def nativeDiscIsoMarkingPatchContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {n : ℕ} (v : Fin n → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
      (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)], nativeDiscLocalValues m ε →
    (∀ W : M.Opens, IsAffineOpen W →
      ∃ _ : Algebra ℂ Γ(M, W), ∃ e : {v : Y // m v ∈ W} → Γ(M, W) →ₐ[ℂ] ℂ,
        Function.Bijective e ∧
        ∀ v s, e v s = ε v.val (M.presheaf.germ W (m v.val) v.property s)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (o : Y → Fin n),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) z (o p)) →
    (∀ p, ∀ z ∈ U p, ∃ (V : M.Opens) (hV : m ((c p).symm z) ∈ V)
      (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
      let t := fun y => (c p).symm y
      let ξ := fun y (hy : m (t y) ∈ V) l =>
        ε (t y) (M.presheaf.germ V (m (t y)) hy (u l))
      DifferentiableAt ℂ F (ξ z hV) ∧
        ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, F (ξ y hy) = y) →
    ∀ (T : Set M), IsClosed T →
      let Z := m ⁻¹' T
      ∃ (A : Fin n → Set Y) (X : Fin n → Set (Fin n → ℂ)) (u : Fin n → Y → Fin n → ℂ),
        Z = ⋃ i, A i ∧
        (∀ i, X i = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (X i))) ∧
        (∀ i, MapsTo (u i) (A i) (X i) ∧ ContinuousOn (u i) (A i) ∧ Set.InjOn (u i) (A i)) ∧
        (∀ i, ∀ x ∈ A i, ∃ r : (Fin n → ℂ) → E,
          r (u i x) = c x x ∧ (∀ᶠ y in 𝓝[A i] x, r (u i y) = c x y) ∧
          ContDiffAt ℂ 2 r (u i x) ∧
          ∀ᶠ z in 𝓝[X i] (u i x), (c x).symm (r z) ∈ A i ∧
            u i ((c x).symm (r z)) = z) ∧
        (∀ i x, ∃ (d : E → ℂ) (f : Fin n → E → ℂ),
          (∀ z ∈ U x, ContDiffAt ℂ ∞ d z) ∧
          (∀ j, ∀ z ∈ U x, ContDiffAt ℂ ∞ (f j) z) ∧
          ∀ z ∈ U x, ((c x).symm z ∈ A i ↔ (c x).symm z ∈ Z ∧ d z ≠ 0) ∧
            ((c x).symm z ∈ A i → u i ((c x).symm z) = fun j => f j z / d z)) ∧
        ∀ i, ∀ V ⊆ X i, ∀ {m k : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)
          (s : Fin k → Fin m) (t : Fin k → Fin n),
          V = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) →
          Ideal.span (Set.range P) = MvPolynomial.vanishingIdeal ℂ V →
          let J := Matrix.of fun a l => MvPolynomial.pderiv l (P a)
          (∀ y ∈ V, ∀ a b, MvPolynomial.eval y
            (J.submatrix (Fin.cons a s) (Fin.cons b t)).det = 0) →
          let S := {y ∈ A i | u i y ∈ V ∧ MvPolynomial.eval (u i y) (J.submatrix s t).det ≠ 0}
          ∀ x ∈ closure S, x ∉ S → k < n ∧
            ∀ z ∈ U x ∩ (c x).symm ⁻¹' S,
              nativeDiscMarkingPatch (U x ∩ (c x).symm ⁻¹' S) z (n - k)

/-- The pivot determines an ambient ratio extension at each point
of its principal piece, including in charts centered outside the pivot. -/
theorem native_disc_iso_marking_patch : nativeDiscIsoMarkingPatchContract 𝒜 := by
  intro M _ i _ n v hv had Y _ _ _ _ m ε _ hm hcov E _ _ _ _ _ c U o hc hu hi hξ T ht Z
  obtain ⟨A', X', u, ha, hb, hd, hr, hden, hres⟩ :=
    native_disc_iso_marking_residual 𝒜 i v hv had m ε hm hcov c U o hc hu hi hξ T ht
  refine ⟨A', X', u, ha, hb, hd, hr, hden, ?_⟩
  intro l V hsub m' k P s t he hspan J hv' S x hc' hx
  obtain ⟨hk, hchart⟩ := hres l V hsub P s t he hspan hv' x hc' hx
  refine ⟨hk, ?_⟩
  intro z hz
  let y := (c x).symm z
  let R := {w ∈ V | eval w (J.submatrix s t).det ≠ 0}
  have hy : y ∈ S := hz.2
  have hz' := (hu x).2.2.1 hz.1
  have hy' : y ∈ (c x).source := (c x).map_target hz'
  have hz₀ : c x y = z := (c x).right_inv hz'
  have h₀ := (hu y).1
  obtain ⟨r, hr₀, hrl, hrd, hrr⟩ := hr l y hy.1
  obtain ⟨d, f, hd', hf, he'⟩ := hden l x
  let F := fun w j => f j w / d w
  have hne : d z ≠ 0 := (((he' z hz.1).1).mp hy.1).2
  have hfd : ContDiffAt ℂ 2 F z := contDiffAt_pi.mpr fun j =>
    ((hf j z hz.1).div (hd' z hz.1) hne).of_le (by simp)
  have htr : ContDiffAt ℂ ∞ (⇑(c x) ∘ (c y).symm) (c y y) :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (hc x)
      (by rwa [(c y).left_inv h₀])).comp _ (contMDiffAt_symm_of_mem_maximalAtlas
        (hc y) ((c y).map_source h₀)))
  obtain ⟨G, L, hG, hL, hg, hl, hgr, hlg⟩ := hchart y hy
  have hpatch : nativeDiscMarkingPatch R (u l y) (n - k) :=
    ⟨G, L, hG, hL, hg, hl.contDiffAt, hgr, hlg⟩
  rw [← hz₀]
  refine native_disc_marking_patch (A' l) R (u l) y (c y) (c x) (U x) r F hy.1 hy.2
    h₀ hy' ?_ (htr.of_le (by simp)) hr₀ hrd hrl ?_ ?_ ?_ hpatch
  · rw [hz₀]
    exact (hu x).2.1.mem_nhds hz.1
  · exact hrr.filter_mono (nhdsWithin_mono _ fun _ hw => hsub hw.1)
  · rwa [hz₀]
  rw [hz₀]
  filter_upwards [(hu x).2.1.mem_nhds hz.1] with w hw h
  exact ((he' w hw).2 h).symm

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_patch))

end DifferentialGeometry.PDE.RicciFlow
end
