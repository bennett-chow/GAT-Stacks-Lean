/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OpenEquations
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import OriginalDiscClockAtlasSources

/-! # A logarithmic pole on the chosen regular open

Adapted from Peng Lu's native_disc_iso_weight and native_disc_iso_pole
in OriginalDiscClockWeightSources and OriginalDiscClockAtlasSources.
The equations now define a prescribed open, including any extra deletion.
The chart argument uses a constant comparison form to give the bound
needed by the outgoing barrier as well as the two affine clock paths.
-/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow Filter
open scoped _root_.Topology ContDiff

namespace MMPCheck.Projective

section Weight

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The positive locus on the compact model is exactly the preimage of V.
One coefficient works for all the regular affine charts. -/
theorem open_weight {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (ha : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (V : X.Opens)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (hm : nativeDiscLocalValues m ε) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
      ∃ q : Y → ℝ, Continuous q ∧
        (∀ y, q y ∈ Set.Icc (0 : ℝ) 1 ∧
          (0 < q y ↔ p (m y) ∈ V)) ∧
        ∀ c : ℝ, 0 < c → ∃ κ : ℝ, 0 < κ ∧
          let l := fun y => κ * Real.log (q y)
          (∀ s : ℝ, IsCompact {y | 0 < q y ∧ s ≤ l y}) ∧
          (∀ y, 0 < q y → l y ≤ 0) ∧
          ∀ (γ : E → Y) (x : E) (a : β), 0 < q (γ x) →
            nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x a →
            let Z := nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ γ) (fun z => ε (γ z)) (v a)
            let t := fun y => ∑ b, ‖Z (Away.isLocalizationElem (hv a) (hv b)) y‖ ^ 2
            ContDiffAt ℝ ∞ (l ∘ γ) x ∧
              ∀ w, 0 ≤ c * nativeDiscLevi (Real.log ∘ t) x w + nativeDiscLevi (l ∘ γ) x w := by
  obtain ⟨L, hl, N, hn, g, hg, he⟩ := open_equations 𝒜 v hv ha i V
  obtain ⟨q, C, hC, hc, hq⟩ := native_disc_normalized_rows 𝒜 (p ≫ i) v hv ha hn g hg m ε hm
  refine ⟨q, hc, fun y => ⟨(hq y).1, (hq y).2.1.trans (he (p (m y))).symm⟩, ?_⟩
  intro c hcp
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let κ := c / (N : ℝ)
  have hκ : 0 < κ := div_pos hcp hn'
  refine ⟨κ, hκ, (native_disc_log_levels q κ hc hκ).1, fun y hy =>
    mul_nonpos_of_nonneg_of_nonpos hκ.le (Real.log_nonpos hy.le (hq y).1.2), ?_⟩
  intro γ x a hp hZ Z t
  have hd := native_disc_smooth_weight 𝒜 (p ≫ i) v hv ha g hg (m ∘ γ) (fun z => ε (γ z))
    x a (q ∘ γ) C hC hZ (fun y hy => ((hq (γ y)).2.2 a hy).2)
  refine ⟨hd.2 hp κ, ?_⟩
  let z := fun k => Z (Away.isLocalizationElem (hv a) (hv k))
  let F := fun ri : L × Unit => Z (Away.isLocalizationElem (hv a) (hg ri.1 ri.2))
  have hF (ri) : ContDiffAt ℂ 2 (F ri) x :=
    (native_disc_pole_charts 𝒜 (p ≫ i) v hv ha (m ∘ γ) (fun y => ε (γ y)) x a hZ
      (Away.isLocalizationElem (hv a) (hg ri.1 ri.2))).of_le (by simp)
  obtain ⟨r, k, hk⟩ := (hq (γ x)).2.1.mp hp
  have hx := hZ.1.self_of_nhds
  have hf : F (r, k) x ≠ 0 := by
    simp only [F, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 (p ≫ i) (m (γ x)) (ε (γ x)) (hv a) hx (hg r k) hn).1.mpr hk
  have hz : z a x ≠ 0 := by
    simp only [z, Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 (p ≫ i) (m (γ x)) (ε (γ x)) (hv a) hx
      (hv a) Nat.one_pos).1.mpr hx
  apply native_disc_clock_weight F z x (q ∘ γ) N C c hn hC hcp hF
    (fun l => (hZ.2.2 l).of_le (by simp)) ⟨(r, k), hf⟩ ⟨a, hz⟩
  filter_upwards [hZ.1] with y hy
  simp only [F, z, Z, nativeDiscPatchEval, dite_eq_left hy, Fintype.sum_prod_type]
  exact ((hq (γ y)).2.2 a hy).2

end Weight

section Charts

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

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityCanonicalApproximation

/-- A nonpositive smooth pole on the whole chosen open, with compact
superlevels and complex Hessian bounded below by minus the ambient form.
The embedding and chart functions are exactly those in the weight. -/
theorem open_comparison_pole {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (ha : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (V₀ : X.Opens)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (Ω : TopologicalSpace.Opens Y) (hm : nativeDiscLocalValues m ε)
    (hΩ : ∀ y, y ∈ Ω ↔ p₀ (m y) ∈ V₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (hn : Nonempty Ω) (B₀ : Form E Ω 2) (hB : ∀ x, SemiposAt B₀ x) :
    ∀ (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (a p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (ψ p z)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      let S := fun p => (c p).subtypeRestr hn
      (∀ p, ∀ z ∈ U p ∩ (S p).target, ∀ w,
        let x := (S p).symm z
        let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z w
        nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![u, J x u]) →
      ∃ L : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
        (∀ x, L x ≤ 0) ∧ ∀ x, SemiposAt (manifoldDdc J L L.contMDiff + (1 : ℝ) • B₀) x := by
  intro c U a P hc hu hZ Z D ψ hp hpa S hmatch
  have hd (p r : Y) (x : Y) (hx : x ∈ (c p).source) (hr : x ∈ (c r).source) :
      DifferentiableAt ℂ (c r ∘ (c p).symm) (c p x) := by
    have hxr : (c p).symm (c p x) ∈ (c r).source := by rwa [(c p).left_inv hx]
    have h := (contMDiffAt_of_mem_maximalAtlas (hc r) hxr).comp (c p x)
      (contMDiffAt_symm_of_mem_maximalAtlas (hc p) ((c p).map_source hx))
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have hcoord (p) (z) (hz : z ∈ U p) :=
    native_disc_affine_coordinates (a p) (P p) (Z p z) (hp p z hz)
  let Q := fun p => P p ∘ ψ p
  obtain ⟨b, V, c₀, _, hc₀, hs⟩ :=
    native_disc_original_ambient 𝒜 (p₀ ≫ i) v hv m ε c U a (fun p => P p ∘ D p) Q hu hd hZ
      (fun p z hz => ⟨(hcoord p z hz).1, fun _ => rfl⟩)
      (fun p => (hcoord p _ (hu p).2.2.2).2 (hpa p))
  obtain ⟨q, hq, he, hl⟩ :=
    open_weight 𝒜 v hv ha p₀ i V₀ m ε hm (E := E)
  obtain ⟨κ, hk, hcomp, hneg, hloc⟩ := hl c₀ hc₀
  let l := fun y => κ * Real.log (q y)
  have ho (y) : y ∈ Ω ↔ 0 < q y := (hΩ y).trans (he y).2.symm
  let t := fun p z => ∑ k, ‖Z p z k‖ ^ 2
  have hchart := native_disc_clock_atlas Ω B₀ hn c U Q t q l c₀ ho hc
    (fun x => by
      obtain ⟨hx, _, hsub, hz, hle⟩ := hs x
      exact ⟨b x, hx, hsub hz, hle _ hz⟩) hmatch
    (fun p z hz hpos => hloc (c p).symm z (a p) hpos (hZ p z hz))
  have hz (x : Ω) (u : TangentSpace 𝓘(ℝ, E) x) :
      (0 : Form E Ω 2) x ![u, J x u] = 0 := rfl
  have hend (x : Ω) (u : TangentSpace 𝓘(ℝ, E) x) :
      0 ≤ B₀ x ![u, J x u] + 2 * (0 : Form E Ω 2) x ![u, J x u] := by
    rw [hz, mul_zero, add_zero]
    exact hB x u
  obtain ⟨L, _, hcompact, hnonpos, htest⟩ :=
    native_disc_restricted_pole Ω B₀ hn 0 2 q l ho hcomp
      (fun x => hneg x ((ho x).mp x.property)) hend hchart 1 ⟨zero_lt_one, one_lt_two⟩
  refine ⟨L, hcompact, hnonpos, ?_⟩
  intro x u
  have h : 0 ≤ B₀ x ![u, J x u] + 1 * (0 : Form E Ω 2) x ![u, J x u] +
      manifoldDdc J L L.contMDiff x ![u, J x u] := htest x u
  rw [hz, mul_zero, add_zero] at h
  rw [form_add_apply, form_smul_apply, one_mul, add_comm]
  exact h

end Charts

end MMPCheck.Projective
