/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmixform
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdet
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointclasses

/-! # Stopping the original scalar solution at a proper clock -/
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

/-- Time-dependent inputs on the given resolution, with the two endpoint classes. -/
def nativeDiscPointSlice {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (C₀ C₁ : Form E Y 2) (T : ℝ) (χ₀ A₀ : Form E Ω 2)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) : Prop :=
  let R := fun C : Form E Y 2 =>
    DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C
  nativeDiscPointEquivalent Ω A₀ (R C₀) ∧
  nativeDiscPointEquivalent Ω (A₀ + T • χ₀) (R C₁) ∧
  nativeDiscPointDet p₀ E m ε n D₀ α Ω χ₀ T g ν₀ ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × Ω => f₀ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f₀ u x) (ν₀ t x) t) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f₀ t x| ≤ C) ∧
  (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = A₀ + t • χ₀ + manifoldDdc J (f₀ t) (f₀ t).contMDiff)

/-- Stop the very same path, interpolating only its endpoint reference form. -/
def nativeDiscMarkingPointshortContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (C₀ C₁ : Form E Y 2) (T : ℝ) (χ₀ A₀ : Form E Ω 2)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
    nativeDiscPointSlice p₀ m ε n D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ →
    ∀ s ∈ Ioo 0 T,
      nativeDiscPointSlice p₀ m ε n D₀ α Ω C₀ ((1 - s / T) • C₀ + (s / T) • C₁)
        s χ₀ A₀ g f₀ ν₀

/-- All frame data can be reused, since the final time quantifier occurs
inside the neighborhood statement. The initial trace is unchanged. -/
theorem native_disc_marking_pointshort : nativeDiscMarkingPointshortContract := by
  intro M _ _ X _ p₀ E _ _ _ Y _ _ _ m ε n δ _ D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ h s hs
  obtain ⟨hA, hend, hdet, hf, hd, hb, hg⟩ := h
  have sub : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hs.2.le
  refine ⟨hA, ?_, ?_, hf.mono (Set.prod_mono sub (Subset.refl _)),
    fun t ht => hd t (sub ht), fun a b ha hab hbs => hb a b ha hab (hbs.trans hs.2),
    fun t ht => hg t (sub ht)⟩
  · obtain ⟨a, b, -, -, he⟩ :=
      ((native_disc_marking_pointclasses Ω).2 T (hs.1.trans hs.2) A₀ χ₀ _ _).mp ⟨hA, hend⟩
    refine ⟨a + s • b, ?_⟩
    dsimp only
    rw [DifferentialForm.pullback_add, DifferentialForm.pullback_smul,
      DifferentialForm.pullback_smul]
    exact he s
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hD, hd₀, hunit, hframe⟩ := hdet
  refine ⟨ℓ, z, K, U, d, hℓ, hz, hD, hd₀, hunit, ?_⟩
  intro e he
  obtain ⟨hord, hlocal⟩ := hframe e he
  refine ⟨hord, ?_⟩
  intro p
  obtain ⟨t, k, ht, hk, hi, L, f, j, A, C, b, hp, hj, hne, hK, hχ, hnear⟩ := hlocal p
  refine ⟨t, k, ht, hk, hi, L, f, j, A, C, b, hp, hj, hne, hK, hχ, ?_⟩
  filter_upwards [hnear] with y hy
  obtain ⟨ha, ha', hc, hc', hb₀, hb', eq⟩ := hy
  exact ⟨ha, ha', hc, hc', hb₀, hb', fun hy' a he' r hr => eq hy' a he' r (sub hr)⟩

end DifferentialGeometry.PDE.RicciFlow
end
