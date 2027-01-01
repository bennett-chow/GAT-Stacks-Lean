/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialInstallInputs
import SpatialSupply

/-! # Supplying the scalar and metric approximations at every step -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart
omit [FiniteDimensional ℂ F] [T2Space B] [T2Space S] [BorelSpace S] in
/-- Use the model at the old clock for the sign, and the one at
the new clock for injectivity of the unchanging inclusion. -/
theorem spatial_install [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T : ℝ) (v₀ : S → ℝ) :
    SpatialInstall p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T v₀ := by
  unfold SpatialInstall
  intro m ε μ R K f₀ stop hb cv₀ poles center₀ smooth₀ semi₀ classes
    hj hi baseM baseX norm dim res hr sec hd kh pos axes ha dense hp hw
    hW slope hf inj mk volume agree slices solve localEst V _ _ P₀ m₀ model
  refine spatial_scheme p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T v₀ stop
    cv₀ hj hi baseM baseX norm dim res hr sec hd kh pos axes ha dense hp hw hW slope hf inj
    mk volume agree slices ?_ V P₀ m₀ model
  intro s t hst ht v cv adm
  have nn (i : ι) (y : G) : 0 ≤ D i y := by
    obtain ⟨_, _, _, _, _, germs, _⟩ := axes y
    obtain ⟨_, _, positive, equality⟩ := germs.self_of_nhds i
    exact (mul_nonneg positive.le (sq_nonneg _)).trans_eq equality.symm
  have hs : s ∈ Ico 0 b := ⟨adm.elim (fun h => h.1.ge) (fun h => h.1.le), hst.trans ht.2⟩
  have zero : C.atTime H 0 = C := by simp [atTime]
  have center : CenteredChart (C.atTime H s) (A + s • χ) e := by
    rcases hs.1.eq_or_lt with hz | hpos
    · rw [← hz, zero, zero_smul, add_zero]
      exact center₀
    exact (slices s ⟨hpos, hs.2⟩).1
  refine spatial_supply Ω C H e h P Y A χ k f D a q (L t) b s t v dense kh hb poles classes
    agree hs center cv ?_ ?_ hst ht.2 nn (model t ht).inducing.injective solve
    (localEst s t hst ht v cv adm)
  · rcases adm with ⟨_, _, rfl⟩ | ⟨_, _, sm⟩
    · exact smooth₀
    exact sm
  rcases adm with ⟨rfl, _, rfl⟩ | ⟨hpos, strict, sm⟩
  · rw [zero]
    intro x w
    exact (Complex.le_def.mp ((semi₀ x).dotProduct_mulVec_nonneg w)).1
  exact ((model s ⟨hpos, hs.2⟩).volume v cv strict sm).2.1


end MMPCheck.Projective
end
