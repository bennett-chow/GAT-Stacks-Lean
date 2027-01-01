/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpotential

/-! # Ambient Kähler potentials in the actual projective patches -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- A local ambient potential in one standard projective chart
per point. The quadratic pullback fixes the given real form.
No rank or sign condition on that pullback is imposed. -/
def nativeDiscPointAmbient {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {M : Scheme.{0}}
    (i : M ⟶ Proj 𝒜) {l : ℕ} (v : Fin l → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (B : Form F Y 2) : Prop :=
  IsReal11 B ∧ ∀ p : Y,
    let c := chartAt F p
    ∃ (k : Fin l) (P : ({j : Fin l // j ≠ k} → ℂ) → ℝ),
      i (m p) ∈ Proj.basicOpen 𝒜 (v k) ∧
      let Z := fun z j => nativeDiscPatchEval 𝒜 i (m ∘ c.symm)
        (fun y => ε (c.symm y)) (v k) (Away.isLocalizationElem (hv k) (hv j)) z
      let D := fun y : Fin l → ℂ => fun j : {j : Fin l // j ≠ k} => y j
      ContDiffAt ℝ 2 P (D (Z (c p))) ∧
      (∀ w, w ≠ 0 → 0 < nativeDiscLevi P (D (Z (c p))) w) ∧
      ∀ w : TangentSpace 𝓘(ℝ, F) p,
        nativeDiscLevi ((P ∘ D) ∘ Z) (c p) w = B p ![w, J p w]

/-- Semipositivity for any projective map and strict positivity
for a closed immersion with regular local parameters. -/
def nativeDiscMarkingPointpositiveContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M : Scheme.{0}} [IsIntegral M]
    (i : M ⟶ Proj 𝒜) {l : ℕ} (v : Fin l → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
      [IsManifold 𝓘(ℂ, F) ∞ Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
      [∀ y, IsLocalHom (ε y)] (B : Form F Y 2),
      nativeDiscPointSections F m ε → nativeDiscPointAmbient 𝒜 i v hv m ε B →
      IsSemipositive11 B ∧ (IsClosedImmersion i →
        (∀ p, nativeDiscPointParameters m ε (chartAt F p) (chartAt F p p)) →
        ∀ p, PosAt B p)

private lemma ambient_patch_sign {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : ℕ} (k : Fin l) (Z : F → Fin l → ℂ) (x : F)
    (P : ({j : Fin l // j ≠ k} → ℂ) → ℝ) (hZ : ContDiffAt ℂ 2 Z x)
    (hk : ∀ᶠ z in 𝓝 x, Z z k = 1) :
    let D := fun y : Fin l → ℂ => fun j : {j : Fin l // j ≠ k} => y j
    ContDiffAt ℝ 2 P (D (Z x)) → (∀ w, w ≠ 0 → 0 < nativeDiscLevi P (D (Z x)) w) →
    ∀ w : F, let u := nativeDiscLevi ((P ∘ D) ∘ Z) x w
      0 ≤ u ∧ (fderiv ℂ Z x w ≠ 0 → 0 < u) := by
  intro D hP hp w u
  have h₀ : fderiv ℂ Z x w k = 0 := by
    let L : (Fin l → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj k
    have h := L.hasFDerivAt.comp x (hZ.differentiableAt (by decide)).hasFDerivAt
    have h' : HasFDerivAt (L ∘ Z) (0 : F →L[ℂ] ℂ) x :=
      (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) x).congr_of_eventuallyEq hk
    exact DFunLike.congr_fun (h.unique h') w
  obtain ⟨h₁, h₂⟩ := native_disc_affine_coordinates k P (Z x) hP
  unfold u
  rw [(native_disc_pullback Z (P ∘ D) x hZ h₁).2]
  refine ⟨?_, h₂ hp _ h₀⟩
  by_cases he : fderiv ℂ Z x w = 0
  · simp [he, nativeDiscLevi]
  exact (h₂ hp _ h₀ he).le

/-- The normalized coordinate has zero differential. Every remaining
direction has positive ambient Levi form unless the entire differential
vanishes. The local parameter criterion excludes exactly that kernel. -/
theorem native_disc_marking_pointpositive : nativeDiscMarkingPointpositiveContract := by
  intro σ A _ _ _ 𝒜 _ M _ i l v hv ha F _ _ _ Y _ _ _ _ m ε _ B hs hB
  classical
  let c := chartAt F (M := Y)
  have hc (p : Y) : c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ (c p).source :=
    ⟨IsManifold.chart_mem_maximalAtlas p, mem_chart_source F p⟩
  choose k P h using hB.2
  have hreg (p : Y) : nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) (c p p) (k p) := by
    apply (native_disc_marking_pointpatch 𝒜 i v hv F m ε hs (c p) (hc p).1
      (c p p) ((c p).map_source (hc p).2) (k p) _).1
    rw [(c p).left_inv (hc p).2]
    exact (h p).1
  let Z := fun p z j => nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm)
    (fun y => ε ((c p).symm y)) (v (k p))
    (Away.isLocalizationElem (hv (k p)) (hv j)) z
  have hsign (p : Y) (w : TangentSpace 𝓘(ℝ, F) p) :
      0 ≤ B p ![w, J p w] ∧
      (fderiv ℂ (Z p) (c p p) w ≠ 0 → 0 < B p ![w, J p w]) := by
    have hZ : ContDiffAt ℂ 2 (Z p) (c p p) :=
      contDiffAt_pi.mpr fun j => ((hreg p).2.2 j).of_le (by simp)
    have hk : ∀ᶠ y in 𝓝 (c p p), Z p y (k p) = 1 := by
      filter_upwards [(hreg p).1] with y hy
      unfold Z nativeDiscPatchEval
      have hone : Proj.awayToSection 𝒜 (v (k p))
          (Away.isLocalizationElem (hv (k p)) (hv (k p))) = 1 :=
        (native_disc_proj_cover 𝒜 v hv ha).2.1 (k p)
      rw [dite_eq_left hy, hone, map_one, map_one, map_one]
    rw [← (h p).2.2.2 w]
    exact ambient_patch_sign (k p) (Z p) (c p p) (P p) hZ hk (h p).2.1 (h p).2.2.1 w
  refine ⟨⟨hB.1, fun p w => (hsign p w).1⟩, ?_⟩
  intro hi hpar p w hw
  have hinj := (native_disc_marking_pointrank 𝒜 i v hv ha F m ε c k hc hreg).1.mpr hpar
  apply (hsign p w).2
  exact fun he => hw (hinj p (he.trans (_root_.map_zero (fderiv ℂ (Z p) (c p p))).symm))

end DifferentialGeometry.PDE.RicciFlow
end
