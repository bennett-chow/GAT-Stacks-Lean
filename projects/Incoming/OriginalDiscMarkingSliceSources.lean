/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSlice
import OriginalDiscMarkingCountSources

/-! # Normalized projections on the actual resolution -/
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

/-- A locally bounded normalized coordinate map at every center,
with full differential rank and uniform transverse slice counts. -/
def nativeDiscIsoMarkingSliceContract : Prop :=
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
        ∃ w : Y → E → Fin n → ℂ,
          (∀ x, Function.Injective (fderiv ℂ (w x) (c x x)) ∧
            ∀ z ∈ U x, ContDiffAt ℂ ∞ (w x) z ∧ w x z (o x) = 1 ∧
              ∀ l, ((c x).symm z ∈ A l ↔ (c x).symm z ∈ Z ∧ w x z l ≠ 0) ∧
                ((c x).symm z ∈ A l → u l ((c x).symm z) = fun j => w x z j / w x z l)) ∧
          ∀ l, ∀ V ⊆ X l, ∀ {m k : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)
            (s : Fin k → Fin m) (t : Fin k → Fin n),
            Ideal.span (Set.range P) = MvPolynomial.vanishingIdeal ℂ V →
            let J := Matrix.of fun a r => MvPolynomial.pderiv r (P a)
            let S := {y ∈ A l | u l y ∈ V ∧ MvPolynomial.eval (u l y) (J.submatrix s t).det ≠ 0}
            ∀ x ∈ closure S, x ∉ S → k < n ∧
              let R := U x ∩ (c x).symm ⁻¹' S
              ∃ N : ℕ, ∀ (L : (Fin n → ℂ) →L[ℂ] (Fin (n - k) → ℂ))
                (b : Fin (n - k) → ℂ) (B : Set E), B ⊆ R →
                (∀ z ∈ B, L (w x z) = b ∧
                  ∃ G : EuclideanSpace ℂ (Fin (n - k)) → E, G 0 = z ∧
                    DifferentiableAt ℂ G 0 ∧ (∀ᶠ a in 𝓝 0, G a ∈ R) ∧
                    Function.Surjective (fderiv ℂ (L ∘ w x ∘ G) 0)) →
                B.Finite ∧ B.ncard ≤ N

open private polynomial_smooth affine_minors from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private minor_onto from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder

/-- A nonzero pivot at the center provides the normalized
coordinates for all transverse slices in that chart. -/
theorem native_disc_iso_marking_slice : nativeDiscIsoMarkingSliceContract 𝒜 := by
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
  refine ⟨A', fun l => u l '' A' l, u, ?_, hs, ?_, ?_, ?_⟩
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
  let w := fun x z j => nativeDiscPatchEval 𝒜 i (m ∘ (c x).symm)
    (fun a => ε ((c x).symm a)) (v (o x)) (Away.isLocalizationElem (hv (o x)) (hv j)) z
  have hw (x) (z) (hz : z ∈ U x) : ContDiffAt ℂ ∞ (w x) z :=
    contDiffAt_pi.mpr fun j => (hi x z hz).2.2 j
  have hnorm (x) (z) (hz : z ∈ U x) : w x z (o x) = 1 :=
    (native_disc_regular_lifts 𝒜 i v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) (U x) (o x) (hu x).2.1 (hi x)).2.1 z hz
  have hp (x) (z) (hz : z ∈ U x) (l) :
      (G ((c x).symm z) l l ≠ 0 ↔ w x z l ≠ 0) ∧
        (w x z l ≠ 0 → u l ((c x).symm z) = fun j => w x z j / w x z l) := by
    have he : G ((c x).symm z) = nativeDiscProjector (w x z) := hchart x z hz
    unfold u
    rw [he]
    exact ⟨(native_disc_projector _ _ ((hnorm x z hz).trans_ne one_ne_zero)).2.2.1 l,
      fun h => funext (native_disc_projector _ l h).2.2.2⟩
  refine ⟨w, ?_, ?_⟩
  · intro x
    refine ⟨?_, fun z hz => ⟨hw x z hz, hnorm x z hz, fun l =>
      ⟨and_congr_right fun _ => (hp x z hz l).1,
        fun h => (hp x z hz l).2 ((hp x z hz l).1.mp h.2)⟩⟩⟩
    have hz := (hu x).2.2.2
    have hU := (hu x).2.2.1 hz
    obtain ⟨r, hreg, hleft⟩ := hret x (o x) ((hr x _).1.mpr (h₁ x))
    have he (z) (hz' : z ∈ U x) : u (o x) ((c x).symm z) = w x z := by
      rw [(hp x z hz' _).2 ((hnorm x z hz').trans_ne one_ne_zero)]
      simp [hnorm x z hz']
    have he₀ := he (c x x) hz
    rw [(c x).left_inv (hc₀ x)] at he₀
    change ContDiffAt ℂ 2 r (u (o x) x) at hreg
    rw [he₀] at hreg
    have hl : r ∘ w x =ᶠ[𝓝 (c x x)] id := by
      have hlim := ((c x).continuousAt_symm hU).tendsto
      rw [(c x).left_inv (hc₀ x)] at hlim
      filter_upwards [(hu x).2.1.mem_nhds hz, hlim.eventually hleft] with z hz' hr'
      change r (u (o x) ((c x).symm z)) = _ at hr'
      rw [he z hz', (c x).right_inv ((hu x).2.2.1 hz')] at hr'
      exact hr'
    have heq := hl.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ (hreg.differentiableAt (by decide))
      ((hw x _ hz).differentiableAt (by simp)), fderiv_id] at heq
    intro a b hab
    have hh := congrArg (fderiv ℂ r (w x (c x x))) hab
    exact (DFunLike.congr_fun heq a).symm.trans (hh.trans (DFunLike.congr_fun heq b))
  intro l V _ m' k P s t hspan J S x hc' hx
  have hzero (z) (hz : z ∈ V) (a) : MvPolynomial.eval z (P a) = 0 := by
    have h : P a ∈ MvPolynomial.vanishingIdeal ℂ V := by
      rw [← hspan]
      exact Ideal.subset_span (Set.mem_range_self a)
    exact MvPolynomial.mem_vanishingIdeal_iff.mp h z hz
  have hk : k < n := by
    by_contra! hn
    have hf := native_disc_marking_finite V P s t hn hzero
    have hfi : S.Finite := hf.of_injOn (fun _ hy => hy.2) ((hinju l).mono (fun _ hy => hy.1))
    exact hx (hfi.isClosed.closure_subset hc')
  refine ⟨hk, ?_⟩
  intro R
  let q := fun z j => w x z j / w x z l
  have hq (z) (hz : z ∈ R) : q z = u l ((c x).symm z) :=
    ((hp x z hz.1 l).2 ((hp x z hz.1 l).1.mp hz.2.1.2)).symm
  obtain ⟨N, hN⟩ := native_disc_marking_slice (fun j => P (s j)) hk.le
  refine ⟨N, hN R (w x) (o x) l ?_ ?_⟩
  · intro a ha b hb he
    have hsym := hinju l ha.2.1 hb.2.1 ((hq a ha).symm.trans (he.trans (hq b hb)))
    exact (c x).symm.injOn ((hu x).2.2.1 ha.1) ((hu x).2.2.1 hb.1) hsym
  intro z hz
  have hmem : (c x).symm z ∈ S := hz.2
  refine ⟨(hw x z hz.1).differentiableAt (by simp), hnorm x z hz.1,
    (hp x z hz.1 l).1.mp hmem.1.2, ?_, ?_⟩
  · change (fun y j => eval y (P (s j))) (q z) = 0
    rw [hq z hz]
    exact funext fun j => hzero _ hmem.2.1 (s j)
  change Function.Surjective (fderiv ℂ (fun y j => eval y (P (s j))) (q z))
  rw [hq z hz]
  let a := u l ((c x).symm z)
  let F := fun z j => eval z (P (s j))
  let Q := fun z j => eval z (P j)
  have hQ : ContDiff ℂ 2 Q := contDiff_pi.mpr fun j => polynomial_smooth (P j)
  have hf : ContDiffAt ℂ 2 F a := contDiffAt_pi.mpr fun j =>
    (polynomial_smooth (P (s j))).contDiffAt
  intro b
  obtain ⟨w, hw⟩ := minor_onto (fderiv ℂ Q a) s t ((affine_minors P a s t).trans_ne hmem.2.2) b
  refine ⟨w, ?_⟩
  funext j
  exact (DFunLike.congr_fun (fderiv_apply (hf.differentiableAt (by decide)) j) w).symm.trans
    ((DFunLike.congr_fun (fderiv_apply (hQ.differentiable (by decide) a) (s j)) w).trans
      (congrFun hw j))

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_slice))

end DifferentialGeometry.PDE.RicciFlow
end
