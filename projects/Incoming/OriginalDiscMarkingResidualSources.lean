/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingResidual
import OriginalDiscMarkingKernelSources

/-! # Fixed dimension for the full affine principal open -/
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

/-- The parametrizations on the actual cover land in the full
principal locus of the chosen remainder in the affine space. -/
def nativeDiscIsoMarkingResidualContract : Prop :=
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
          let R := {w ∈ V | MvPolynomial.eval w (J.submatrix s t).det ≠ 0}
          let S := {y ∈ A i | u i y ∈ V ∧ MvPolynomial.eval (u i y) (J.submatrix s t).det ≠ 0}
          ∀ x ∈ closure S, x ∉ S → k < n ∧
            ∀ y ∈ S,
              let D := EuclideanSpace ℂ (Fin (n - k))
              ∃ (G : D → Fin n → ℂ) (L : (Fin n → ℂ) → D),
                G 0 = u i y ∧ L (u i y) = 0 ∧ ContDiffAt ℂ 2 G 0 ∧ ContDiff ℂ 2 L ∧
                (∀ᶠ z in 𝓝 (0 : D), G z ∈ R ∧ L (G z) = z) ∧
                ∀ᶠ w in 𝓝[R] (u i y), G (L w) = w

/-- The full affine equations hold without changing the
parameter map or reducing its dimension. -/
theorem native_disc_iso_marking_residual : nativeDiscIsoMarkingResidualContract 𝒜 := by
  intro M _ i _ n v hv had Y _ _ _ _ m ε _ hm hcov E _ _ _ _ _ c U o hc hu hi hξ T ht Z
  obtain ⟨A', X', u, ha, hb, hd, hr, hden, hker⟩ :=
    native_disc_iso_marking_kernel 𝒜 i v hv had m ε hm hcov c U o hc hu hi hξ T ht
  refine ⟨A', X', u, ha, hb, hd, hr, hden, ?_⟩
  intro l V hsub m' k P s t he hspan J hv' R S x hc' hx
  obtain ⟨hk, hchart⟩ := hker l V hsub P s t hspan x hc' hx
  refine ⟨hk, ?_⟩
  intro y hy D
  obtain ⟨G, L, hG, hL, hg, hl, hsol, hret⟩ := hchart y hy
  have hmem : G 0 ∈ R := hG.symm ▸ (show u l y ∈ R from hy.2)
  have hres := native_disc_marking_residual V P s t he hspan hv' G hmem.1 hmem.2 hg
    (hsol.mono fun _ h j => congrFun h.1 j)
  refine ⟨G, L, hG, hL, hg, hl, (hres.and hsol).mono fun _ h => ⟨h.1, h.2.2⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hret.filter_mono nhdsWithin_le_nhds] with w hw hr'
  apply hr'
  funext j
  have h : P (s j) ∈ vanishingIdeal ℂ V := by
    rw [← hspan]
    exact Ideal.subset_span (Set.mem_range_self _)
  exact mem_vanishingIdeal_iff.mp h w hw.1

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_residual))

end DifferentialGeometry.PDE.RicciFlow
end
