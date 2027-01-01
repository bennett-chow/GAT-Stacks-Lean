/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarkedcurve
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Ambient extension of regular ratios at a proper clock -/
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

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- The second tuple agrees near the chosen point with one holomorphic
function of the first tuple, defined in the ambient coordinate space. -/
def nativeDiscPointRatioGerm {E A B : Type*} [TopologicalSpace E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (f : E → A) (g : E → B) (x : E) : Prop :=
  ∃ G : A → B, (∀ᶠ z in 𝓝 (f x), ContDiffAt ℂ ∞ G z) ∧ G ∘ f =ᶠ[𝓝 x] g

open scoped Classical in
/-- Extend a finite family of sections on the base through the source
embedding. In particular the resolution need not be locally invertible. -/
def nativeDiscMarkingPointpullratioContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} [IsIntegral X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β), ContinuousAt m x →
      nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε x b →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ (O : X.Opens), p (m x) ∈ O → ∀ {κ : Type*} [Fintype κ] (s : κ → Γ(X, O)),
        let ρ := fun y l => if h : p (m y) ∈ O then
          ε y (M.presheaf.germ (p ⁻¹ᵁ O) (m y) h (p.app O (s l))) else 0
        nativeDiscPointRatioGerm ψ ρ x

/-- The denominator is a unit at the given source point. Extend numerator
and denominator in the ambient variables, then shrink there before
evaluating the quotient on the resolution. -/
theorem native_disc_marking_pointpullratio : nativeDiscMarkingPointpullratioContract := by
  classical
  intro σ A _ _ _ 𝒜 _ M X _ p i _ β _ _ v hv ha E _ _ m ε _ x b hm hpatch ψ O hx κ _ s ρ
  let j := p ≫ i
  let U := Proj.basicOpen 𝒜 (v b)
  have hU := Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos
  have hmem : p (m x) ∈ i ⁻¹ᵁ U ⊓ O := ⟨hpatch.1.self_of_nhds, hx⟩
  obtain ⟨V, hV, hvx, hs⟩ := exists_isAffineOpen_mem_and_subset hmem
  have e : V ≤ i ⁻¹ᵁ U := fun _ hy => (hs hy).1
  have e' : V ≤ O := fun _ hy => (hs hy).2
  have : Nonempty V := ⟨p (m x), hvx⟩
  have hnear : ∀ᶠ y in 𝓝 x, p (m y) ∈ V :=
    (p.continuous.continuousAt.comp hm).eventually (V.isOpen.eventually_mem hvx)
  have hext := native_disc_ambient_functions 𝒜 j v hv ha m ε x b hpatch
  have coord (l : κ) : ∃ f : ({l : β // l ≠ b} → ℂ) → ℂ,
      (∀ᶠ z in 𝓝 (ψ x), ContDiffAt ℂ ∞ f z) ∧ ∀ᶠ y in 𝓝 x, f (ψ y) = ρ y l := by
    let a := X.presheaf.map (homOfLE e').op (s l)
    obtain ⟨d, hd, t, hdt⟩ := native_disc_stalk_ratios i U hU V e hV
      ⟨p (m x), hvx⟩ (i.stalkMap_surjective _) a
    obtain ⟨H, hH, hdf⟩ := hext d
    obtain ⟨G, hG, htg⟩ := hext t
    have hu := ((native_disc_scheme_graph i).1 U hU ⟨i (p (m x)), e hvx⟩ d).mpr hd
    have hn : H (ψ x) ≠ 0 := by
      have hh : m x ∈ j ⁻¹ᵁ U := e hvx
      have h : H (ψ x) = ε x (M.presheaf.germ (j ⁻¹ᵁ U) (m x) hh (j.app U d)) :=
        hdf.self_of_nhds hh
      rw [h, ← isUnit_iff_ne_zero, isUnit_map_iff,
        ← M.mem_basicOpen, ← Scheme.preimage_basicOpen]
      exact hu
    refine ⟨G / H, ?_, ?_⟩
    · filter_upwards [hH.continuous.continuousAt.eventually_ne hn] with z hz
      exact hG.contDiffAt.div hH.contDiffAt hz
    have hc : ContinuousAt ψ x :=
      continuousAt_pi.mpr fun k => (hpatch.2.2 k.val).continuousAt
    filter_upwards [hnear, hdf, htg,
      (hH.continuous.continuousAt.comp hc).eventually_ne hn] with y hy h₁ h₂ h₃
    have eq := congrArg (X.presheaf.germ V (p (m y)) hy) hdt
    simp only [Scheme.Hom.appLE, a, CommRingCat.comp_apply, map_mul,
      X.presheaf.germ_res_apply] at eq
    have he := congrArg (p.stalkMap (m y)) eq
    simp only [map_mul, p.germ_stalkMap_apply] at he
    change H (ψ y) ≠ 0 at h₃
    rw [Pi.div_apply, div_eq_iff h₃, mul_comm]
    simp only [ρ, dite_eq_left (e' hy)]
    exact (h₂ (e hy)).trans ((congrArg (ε y) he).trans ((map_mul (ε y) _ _).trans
      (congrArg (fun z => z * ε y (M.presheaf.germ (p ⁻¹ᵁ O) (m y) (e' hy)
        (p.app O (s l)))) (h₁ (e hy)).symm)))
  choose f hf he using coord
  refine ⟨fun z l => f l z, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr hf] with z hz
    exact contDiffAt_pi.mpr hz
  filter_upwards [eventually_all.mpr he] with y hy
  exact funext hy

end DifferentialGeometry.PDE.RicciFlow
end
