/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFinite
import OriginalDiscMarkingStalkSources

/-! # Positive dimension at the missing points of the resolution pieces -/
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

/-- The finite affine presentation with separation and the
strict dimension inequality at any missing closure point. -/
def nativeDiscIsoMarkingFiniteContract : Prop :=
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
          ∀ x ∈ closure S, x ∉ S → k < n

/-- On the same injective affine cover only positive dimensional
pieces can need a boundary argument. -/
theorem native_disc_iso_marking_finite : nativeDiscIsoMarkingFiniteContract 𝒜 := by
  intro M _ i _ n v hv had Y _ _ _ _ m ε _ hm hcov E _ _ _ _ _ c U o hc hu hi hξ T ht Z
  have hi₀ := fun a => hi a _ (hu a).2.2.2
  have hc₀ := fun a => (hu a).1
  have h₁ (a : Y) : i (m a) ∈ Proj.basicOpen 𝒜 (v (o a)) := by
    simpa only [Function.comp_apply, (c a).left_inv (hc₀ a)] using (hi₀ a).1.self_of_nhds
  obtain ⟨G, ⟨hg, hchart, hr⟩, _⟩ := native_disc_iso_projector 𝒜 i v hv m ε c U o hc hu hi
  have hsep := native_disc_iso_marking_separate 𝒜 i v hv had m ε (by
    intro W hW
    obtain ⟨alg, e, hbij, he⟩ := hcov W hW
    exact ⟨alg, e, hbij.1, he⟩) c o hc₀ hi₀
  have hinj : Function.Injective G := by
    intro x y he
    have hy := (hr x (o x)).1.mpr (h₁ x)
    rw [he] at hy
    have hy' := (hr y (o x)).1.mp hy
    refine hsep x y (o x) (h₁ x) hy' ?_
    intro l
    rw [← (hr x _).2 (h₁ x), ← (hr y _).2 hy', he]
  have hrec (y : Y) (k : Fin n) (hk : G y k k ≠ 0) :
      nativeDiscProjector (fun l => G y l k / G y k k) = G y := by
    have he := hchart y _ (hu y).2.2.2
    rw [(c y).left_inv (hc₀ y)] at he
    have hl := native_disc_regular_lifts 𝒜 i v hv (m ∘ (c y).symm)
      (fun z => ε ((c y).symm z)) (U y) (o y) (hu y).2.1 (hi y)
    have hn := (hl.2.1 _ (hu y).2.2.2).trans_ne one_ne_zero
    rw [he] at hk ⊢
    exact (native_disc_marking_column _ k (((native_disc_projector _ (o y) hn).2.2.1 k).mp hk)).1
  have hs := native_disc_iso_marking_slices 𝒜 i v hv had m ε (by
    intro W hW
    obtain ⟨alg, e, hbij, he⟩ := hcov W hW
    exact ⟨alg, e, hbij.2, he⟩) c o hc₀ hi₀ G hr T ht
  have hret := native_disc_iso_marking_retract 𝒜 i v hv had m ε c U o hm.1 hu hi hξ G hchart
  let A' := fun l => {y | m y ∈ T ∧ G y l l ≠ 0}
  let u := fun l y j => G y j l / G y l l
  have hinju (l : Fin n) : Set.InjOn (u l) (A' l) := by
    intro x hx y hy he
    exact hinj ((hrec x l hx.2).symm.trans
      ((congrArg nativeDiscProjector he).trans (hrec y l hy.2)))
  refine ⟨A', fun l => u l '' A' l, u, ?_, hs, ?_, ?_, ?_, ?_⟩
  · ext y
    rw [Set.mem_iUnion]
    exact ⟨fun hy => ⟨o y, hy, (hr y _).1.mpr (h₁ y)⟩, fun ⟨_, h⟩ => h.1⟩
  · intro l
    refine ⟨Set.mapsTo_image _ _, ?_, hinju l⟩
    have hgj (j : Fin n) : Continuous (fun y => G y j l) :=
      (continuous_apply l).comp ((continuous_apply j).comp hg.continuous)
    exact continuousOn_pi.mpr fun j =>
      (hgj j).continuousOn.div (hgj l).continuousOn (fun _ hy => hy.2)
  · intro l x hx
    obtain ⟨r, hreg, hleft⟩ := hret x l hx.2
    refine ⟨r, hleft.self_of_nhds, hleft.filter_mono nhdsWithin_le_nhds, hreg, ?_⟩
    exact native_disc_marking_return G hg.continuous hinj l (A' l)
      (fun y hy => ⟨hy.2, hrec y l hy.2⟩) (c x) x r hx (hc₀ x) hleft
  · intro l x
    let f := fun j => nativeDiscPatchEval 𝒜 i (m ∘ (c x).symm)
      (fun z => ε ((c x).symm z)) (v (o x)) (Away.isLocalizationElem (hv (o x)) (hv j))
    have hf (j) (z) (hz : z ∈ U x) : ContDiffAt ℂ ∞ (f j) z := (hi x z hz).2.2 j
    refine ⟨f l, f, hf l, hf, ?_⟩
    intro z hz
    let w := fun j => f j z
    have hw : w (o x) ≠ 0 := ((native_disc_regular_lifts 𝒜 i v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (U x) (o x) (hu x).2.1 (hi x)).2.1 z hz).trans_ne one_ne_zero
    have he : G ((c x).symm z) = nativeDiscProjector w := hchart x z hz
    have ha : G ((c x).symm z) l l ≠ 0 ↔ w l ≠ 0 := by
      rw [he]
      exact (native_disc_projector _ _ hw).2.2.1 l
    refine ⟨and_congr_right fun _ => ha, fun h => ?_⟩
    unfold u
    rw [he]
    exact funext (native_disc_projector w l (ha.mp h.2)).2.2.2
  intro l V _ m' k P s t hspan J S x hc hx
  by_contra! hn
  have hzero (z) (hz : z ∈ V) (a) : MvPolynomial.eval z (P a) = 0 := by
    have h : P a ∈ MvPolynomial.vanishingIdeal ℂ V := by
      rw [← hspan]
      exact Ideal.subset_span (Set.mem_range_self a)
    exact MvPolynomial.mem_vanishingIdeal_iff.mp h z hz
  have hf := native_disc_marking_finite V P s t hn hzero
  have hfi : S.Finite := hf.of_injOn (fun _ hy => hy.2) ((hinju l).mono (fun _ hy => hy.1))
  exact hx (hfi.isClosed.closure_subset hc)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_finite))

end DifferentialGeometry.PDE.RicciFlow
end
