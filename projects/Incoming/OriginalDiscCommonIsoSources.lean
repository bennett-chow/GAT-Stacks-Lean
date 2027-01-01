/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCommonIso
import OriginalDiscGermFaithfulSources

/-! # Positive endpoint forms on one dense regular open -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter DifferentialGeometry.ComplexDifferential
open scoped _root_.Topology ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
open FCapacityCanonicalApproximation
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- Pull the ambient forms back at ordinary and terminal chart
centers on the original isomorphism locus. Only the ambient
Levi forms are required to be strictly positive there. -/
def nativeDiscPositivePatchesContract : Prop :=
  ∀ {M X Z : Scheme.{0}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (π : X ⟶ Z)
    (O : X.Opens) (W : Z.Opens), Nonempty O → Nonempty W →
    IsIso (p ∣_ O) → IsIso (π ∣_ W) →
    ∀ (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] {β : Type*} [Fintype β] [DecidableEq β]
      (v : β → A) (hv : ∀ l, v l ∈ 𝒜 1), Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
      (𝒞 : ℕ → κ) [GradedRing 𝒞] (i' : Z ⟶ Proj 𝒞) [IsClosedImmersion i']
      {γ : Type*} [Fintype γ] [DecidableEq γ] (v' : γ → A') (hv' : ∀ l, v' l ∈ 𝒞 1),
      Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (Ω : TopologicalSpace.Opens Y) (hn : Nonempty Ω),
      Continuous m → (∀ q, ∃ᶠ y in 𝓝 q, y ∈ Ω) →
      (∀ y, y ∈ Ω ↔ ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
      (b : ℂ →+* Γ(X, ⊤)),
      (∀ y a, ε y (M.presheaf.germ (p ⁻¹ᵁ ⊤) (m y) (by simp) (p.app ⊤ (b a))) = a) →
      (∀ l : β, let V := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v l)
        Nonempty V → ∃ _ : Algebra ℂ Γ(X, V), (∀ a, algebraMap ℂ Γ(X, V) a =
          X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) ∧
          Algebra.trdeg ℂ Γ(X, V) ≤ ↑(Module.finrank ℂ E)) →
    ∀ (C₀ C₁ : Form E Y 2), IsClosedReal11 C₀ → IsClosedReal11 C₁ →
    ∀ (c : Y → OpenPartialHomeomorph Y E) (a : Y → β) (o : Y → γ)
      (P : ∀ y, ({l : β // l ≠ a y} → ℂ) → ℝ) (Q : ∀ y, ({l : γ // l ≠ o y} → ℂ) → ℝ),
      (∀ y, c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ y ∈ (c y).source) →
      let φ := fun y => m ∘ (c y).symm
      let e := fun y z => ε ((c y).symm z)
      let x := fun y => c y y
      (∀ y ∈ Ω, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (φ y) (e y) (x y) (a y)) →
      (∀ y ∈ Ω, nativeDiscRegularPatch 𝒞 (p ≫ π ≫ i') v' hv' (φ y) (e y) (x y) (o y)) →
      (∀ y ∈ Ω, ∃ (V : M.Opens) (hV : φ y (x y) ∈ V)
        (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
        let ξ := fun z (hz : φ y z ∈ V) l => e y z (M.presheaf.germ V (φ y z) hz (u l))
        DifferentiableAt ℂ F (ξ (x y) hV) ∧
          ∀ᶠ z in 𝓝 (x y), ∀ hz : φ y z ∈ V, F (ξ z hz) = z) →
      let ψ := fun y z (l : {l : β // l ≠ a y}) =>
        nativeDiscPatchEval 𝒜 (p ≫ i) (φ y) (e y) (v (a y))
          (Away.isLocalizationElem (hv (a y)) (hv l)) z
      let ρ := fun y z (l : {l : γ // l ≠ o y}) =>
        nativeDiscPatchEval 𝒞 (p ≫ π ≫ i') (φ y) (e y) (v' (o y))
          (Away.isLocalizationElem (hv' (o y)) (hv' l)) z
      let S := fun y => (c y).subtypeRestr hn
      let B := fun C : Form E Y 2 =>
        DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C
      (∀ y ∈ Ω, ContDiffAt ℝ 2 (P y) (ψ y (x y)) ∧ ContDiffAt ℝ 2 (Q y) (ρ y (x y)) ∧
        (∀ w, w ≠ 0 → 0 < nativeDiscLevi (P y) (ψ y (x y)) w) ∧
        (∀ w, w ≠ 0 → 0 < nativeDiscLevi (Q y) (ρ y (x y)) w) ∧
        let t := (S y).symm (x y)
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S y).symm (x y)
        (∀ w, nativeDiscLevi (P y ∘ ψ y) (x y) w = B C₀ t ![d w, J t (d w)]) ∧
        (∀ w, nativeDiscLevi (Q y ∘ ρ y) (x y) w = B C₁ t ![d w, J t (d w)])) →
      (∀ y, SemiposAt C₀ y) ∧ (∀ y, SemiposAt C₁ y) ∧
        ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ Ω ∧ Dense V ∧
          ∀ y ∈ V, PosAt C₀ y ∧ PosAt C₁ y

open private restricted_twist from OriginalDiscVerticalLeviSources
open private dense_sign from OriginalDiscSourceInverseSources

private lemma positive_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    (Ω : TopologicalSpace.Opens Y) (hn : Nonempty Ω) (C : Form E Y 2)
    (c : OpenPartialHomeomorph Y E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y)
    (y : Y) (hy : y ∈ Ω) (hy' : y ∈ c.source)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : E → F) (P : F → ℝ)
    (hf : ContDiffAt ℂ ∞ ψ (c y)) (hi : Function.Injective (fderiv ℂ ψ (c y)))
    (hP : ContDiffAt ℝ 2 P (ψ (c y)))
    (hp : ∀ w, w ≠ 0 → 0 < nativeDiscLevi P (ψ (c y)) w) :
    let S := c.subtypeRestr hn
    let B := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C
    let x := S.symm (c y)
    let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) S.symm (c y)
    (∀ w, nativeDiscLevi (P ∘ ψ) (c y) w = B x ![d w, J x (d w)]) → PosAt C y := by
  intro S B x d he
  have hx := c.map_source hy'
  have hz : c y ∈ S.target := by
    rw [show S.target = _ from (native_disc_restricted_frames h Ω hn c hc).2.1]
    refine ⟨hx, ?_⟩
    change c.symm (c y) ∈ Ω
    rwa [c.left_inv hy']
  have hL := (native_disc_pullback ψ P (c y) (hf.of_le (by simp)) hP).2
  suffices hpos : PosAt C (c.symm (c y)) by rwa [c.left_inv hy'] at hpos
  intro v hv
  obtain ⟨w, rfl⟩ := ((native_disc_pullback_metric h c hc).1.symm.mfderiv_bijective hx).2 v
  have hw : w ≠ 0 := fun h' => hv (by rw [h']; exact map_zero _)
  have hw' : fderiv ℂ ψ (c y) w ≠ 0 := fun h' => hw (hi (h'.trans (map_zero _).symm))
  exact (hp _ hw').trans_eq ((hL w).symm.trans ((he w).trans
    (restricted_twist h Ω hn C c hc _ hz w)))

/-- Meet the common open near every regular center. Compute the
two positive forms there and extend only their weak signs by density. -/
theorem native_disc_positive_patches : nativeDiscPositivePatchesContract 𝒜 := by
  intro M X Z _ _ p π O W hO hW hp hπ i _ β _ _ v hv had κ A' _ _ _ 𝒞 _ i' _
    γ _ _ v' hv' had' Y _ _ m ε _ Ω hn hm hden hΩ E _ _ _ _ _ h b hb hdim C₀ C₁ h₀ h₁
    c a o P Q hc φ e x hZ hR ht ψ ρ S B hpot
  obtain ⟨D, _, hD, hsub, _, _, hi⟩ := native_disc_common_iso p π O W hO hW hp hπ
  let V : TopologicalSpace.Opens Y :=
    ⟨(p ∘ m) ⁻¹' (π ⁻¹ᵁ D : X.Opens), (π ⁻¹ᵁ D).isOpen.preimage (p.continuous.comp hm)⟩
  have hle : (V : Set Y) ⊆ Ω := fun y hy => (hΩ y).mpr ⟨O, hsub hy, hp⟩
  have hcen (y) : φ y (x y) = m y := congrArg m ((c y).left_inv (hc y).2)
  have hiso (y) (hy : y ∈ Ω) : ∃ U : X.Opens, p (φ y (x y)) ∈ U ∧ IsIso (p ∣_ U) := by
    rw [hcen]
    exact (hΩ y).mp hy
  have hnear (y) : ContinuousAt (φ y) (x y) :=
    hm.continuousAt.comp ((c y).continuousAt_symm ((c y).map_source (hc y).2))
  have hcl : (Ω : Set Y) ⊆ closure (V : Set Y) := by
    intro y hy
    obtain ⟨U, hU, d, u, F, hF, hξ⟩ := ht y hy
    obtain ⟨alg, hconst, hdeg⟩ :=
      hdim (a y) ⟨⟨p (φ y (x y)), (hZ y hy).1.self_of_nhds⟩⟩
    have hd := native_disc_chart_dense 𝒜 p i v hv had (φ y) (e y)
      b (fun z => hb ((c y).symm z)) (x y) (a y) (hnear y) (hiso y hy) (hZ y hy)
      hconst hdeg U hU d u F hF hξ (π ⁻¹ᵁ D) hD
    apply mem_closure_iff_frequently.mpr
    intro hbad
    have hlim : Tendsto (c y).symm (𝓝 (x y)) (𝓝 y) := by
      have h' := ((c y).continuousAt_symm ((c y).map_source (hc y).2)).tendsto
      rw [(c y).left_inv (hc y).2] at h'
      exact h'
    exact hd (hlim.eventually hbad)
  have hd : Dense (V : Set Y) := fun y =>
    closure_minimal hcl isClosed_closure (mem_closure_iff_frequently.mpr (hden y))
  have hpos (y) (hy : y ∈ V) : PosAt C₀ y ∧ PosAt C₁ y := by
    have hy' := hle hy
    obtain ⟨U, hU, d, u, F, hF, hξ⟩ := ht y hy'
    obtain ⟨hP, hQ, hp₀, hp₁, he₀, he₁⟩ := hpot y hy'
    have hψ : ContDiffAt ℂ ∞ (ψ y) (x y) := contDiffAt_pi.mpr fun l => (hZ y hy').2.2 l
    have hρ : ContDiffAt ℂ ∞ (ρ y) (x y) := contDiffAt_pi.mpr fun l => (hR y hy').2.2 l
    have hsrc := (native_disc_source_inverse 𝒜 p i v hv had (φ y) (e y)
      (x y) (a y) (hnear y) (hiso y hy') (hZ y hy') U hU d u F hF hξ).2
    have hz : (p ≫ π) (φ y (x y)) ∈ D := by rw [hcen]; exact hy
    have hlift := native_disc_source_inverse 𝒞 (p ≫ π) i' v' hv' had' (φ y) (e y)
      (x y) (o y) (hnear y) ⟨D, hz, hi⟩
    rw [Category.assoc] at hlift
    have htgt := (hlift (hR y hy') U hU d u F hF hξ).2
    exact ⟨positive_center h Ω hn C₀ (c y) (hc y).1 y hy' (hc y).2
      (ψ y) (P y) hψ hsrc hP hp₀ he₀,
      positive_center h Ω hn C₁ (c y) (hc y).1 y hy' (hc y).2
        (ρ y) (Q y) hρ htgt hQ hp₁ he₁⟩
  have hv (q) := mem_closure_iff_frequently.mp (hd q)
  have hweak (C : Form E Y 2) (hC : IsClosedReal11 C) (hp : ∀ y ∈ V, PosAt C y) :
      ∀ y, SemiposAt C y := by
    refine (dense_sign V hv C hC ?_).2
    intro y hy w
    by_cases hw : w = 0
    · subst w
      rw [← C.twistedBilinear_apply J, map_zero]
    exact (hp y hy w hw).le
  exact ⟨hweak C₀ h₀ (fun y hy => (hpos y hy).1), hweak C₁ h₁ (fun y hy => (hpos y hy).2),
    V, V.isOpen, (hv (Classical.choice hn).val).exists, hle, hd, hpos⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_positive_patches))

end DifferentialGeometry.PDE.RicciFlow
end
