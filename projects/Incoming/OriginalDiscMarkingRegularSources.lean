/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRegular
import OriginalDiscMarkingSliceSources

/-! # Regular charts and transverse counts in one presentation -/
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

/-- A single affine presentation supplies both the holomorphic
charts and the bounded-coordinate transverse counts for every principal piece. -/
def nativeDiscIsoMarkingRegularContract : Prop :=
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
        ∀ i, ∀ V ⊆ X i, ∀ p, nativeDiscPiecePrincipal V p →
          let S := {y ∈ A i | u i y ∈ V ∧ MvPolynomial.eval (u i y) p ≠ 0}
          ∀ x ∈ closure S, x ∉ S →
            nativeDiscMarkingArea (U x ∩ (c x).symm ⁻¹' S) (U x) (c x x)

/-- Retain the normalized tuple from the slice count and build
the inverse charts on exactly the same pivot and principal locus. -/
theorem native_disc_iso_marking_regular : nativeDiscIsoMarkingRegularContract 𝒜 := by
  intro M _ i _ n v hv had Y _ _ _ _ m ε _ hm hcov E _ _ _ _ _ c U o hc hu hi hξ T ht Z
  obtain ⟨A', X', u, ha, hb, hd, hr, W, hW, hslice⟩ :=
    native_disc_iso_marking_slice 𝒜 i v hv had m ε hm hcov c U o hc hu hi hξ T ht
  have hden (l : Fin n) (x : Y) : ∃ (d : E → ℂ) (f : Fin n → E → ℂ),
      (∀ z ∈ U x, ContDiffAt ℂ ∞ d z) ∧
      (∀ j, ∀ z ∈ U x, ContDiffAt ℂ ∞ (f j) z) ∧
      ∀ z ∈ U x, ((c x).symm z ∈ A' l ↔ (c x).symm z ∈ Z ∧ d z ≠ 0) ∧
        ((c x).symm z ∈ A' l → u l ((c x).symm z) = fun j => f j z / d z) := by
    let f := fun j z => W x z j
    have hf (j) (z) (hz : z ∈ U x) : ContDiffAt ℂ ∞ (f j) z :=
      contDiffAt_pi.mp ((hW x).2 z hz).1 j
    exact ⟨f l, f, hf l, hf, fun z hz => ((hW x).2 z hz).2.2 l⟩
  refine ⟨A', X', u, ha, hb, hd, hr, hden, ?_⟩
  intro l V hsub p hp S x hc' hx
  obtain ⟨k, m', P, s, t, he, hspan, rfl, _, hv'⟩ := hp
  let J := Matrix.of fun a r => pderiv r (P a)
  obtain ⟨hk, N, hN⟩ := hslice l V hsub P s t hspan x hc' hx
  refine ⟨inter_subset_left, (hu x).2.1, (hu x).2.2.2, n, n - k, W x, N, Nat.sub_pos_of_lt hk,
    ?_, ((hW x).2 _ (hu x).2.2.2).1, (hW x).1, hN⟩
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
  have hpatch : nativeDiscMarkingPatch R (u l y) (n - k) :=
    native_disc_marking_regular V P s t he hspan hv' (u l y) hy.2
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
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_regular))

end DifferentialGeometry.PDE.RicciFlow
end
