/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingKernel
import OriginalDiscMarkingFiniteSources

/-! # Fixed dimension on the chosen principal piece -/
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

/-- At missing points of the actual cover the selected equations
have charts of the same positive dimension at every center in the piece. -/
def nativeDiscIsoMarkingKernelContract : Prop :=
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
          Ideal.span (Set.range P) = MvPolynomial.vanishingIdeal ℂ V →
          let J := Matrix.of fun a l => MvPolynomial.pderiv l (P a)
          let S := {y ∈ A i | u i y ∈ V ∧ MvPolynomial.eval (u i y) (J.submatrix s t).det ≠ 0}
          ∀ x ∈ closure S, x ∉ S → k < n ∧
            ∀ y ∈ S,
              let F := fun z a => MvPolynomial.eval z (P (s a))
              let D := EuclideanSpace ℂ (Fin (n - k))
              ∃ (G : D → Fin n → ℂ) (L : (Fin n → ℂ) → D),
                G 0 = u i y ∧ L (u i y) = 0 ∧ ContDiffAt ℂ 2 G 0 ∧ ContDiff ℂ 2 L ∧
                (∀ᶠ z in 𝓝 (0 : D), F (G z) = 0 ∧ L (G z) = z) ∧
                ∀ᶠ w in 𝓝 (u i y), F w = 0 → G (L w) = w

open private polynomial_smooth affine_minors from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private minor_onto from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder

/-- Apply the kernel chart at each center using the same
minor that defines the given open in the resolution. -/
theorem native_disc_iso_marking_kernel : nativeDiscIsoMarkingKernelContract 𝒜 := by
  intro M _ i _ n v hv had Y _ _ _ _ m ε _ hm hcov E _ _ _ _ _ c U o hc hu hi hξ T ht Z
  obtain ⟨A', X', u, ha, hb, hd, hr, hden, hpos⟩ :=
    native_disc_iso_marking_finite 𝒜 i v hv had m ε hm hcov c U o hc hu hi hξ T ht
  refine ⟨A', X', u, ha, hb, hd, hr, hden, ?_⟩
  intro l V hsub m' k P s t hspan J S x hc' hx
  refine ⟨hpos l V hsub P s t hspan x hc' hx, ?_⟩
  intro y hy F D
  let a := u l y
  have hzero (j) : eval a (P j) = 0 := by
    have h : P j ∈ vanishingIdeal ℂ V := by
      rw [← hspan]
      exact Ideal.subset_span (Set.mem_range_self j)
    exact mem_vanishingIdeal_iff.mp h a hy.2.1
  let Q := fun z j => eval z (P j)
  have hq : ContDiff ℂ 2 Q := contDiff_pi.mpr fun j => polynomial_smooth (P j)
  have hf : ContDiffAt ℂ 2 F a := contDiffAt_pi.mpr fun j =>
    (polynomial_smooth (P (s j))).contDiffAt
  refine native_disc_marking_kernel F a (funext fun j => hzero (s j)) hf ?_
  intro b
  obtain ⟨w, hw⟩ := minor_onto (fderiv ℂ Q a) s t ((affine_minors P a s t).trans_ne hy.2.2) b
  refine ⟨w, ?_⟩
  funext j
  exact (DFunLike.congr_fun (fderiv_apply (hf.differentiableAt (by decide)) j) w).symm.trans
    ((DFunLike.congr_fun (fderiv_apply (hq.differentiable (by decide) a) (s j)) w).trans
      (congrFun hw j))

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_kernel))

end DifferentialGeometry.PDE.RicciFlow
end
