/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted use of the original weak initial condition.
-/
import CurrentTranspose
import InitialRegular
import ScalarLevi

/-! # Initial data in the coefficients of the given two-forms

The positive-time and background terms use pullbacks of alternating
forms. The potential term is interpreted distributionally, using the
constant coefficient operator in the fixed holomorphic parameters.
-/

open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open FCapacityPotentialRicciFlowProof
open private canonicalJ_in_preferred_coordinates from
  RicciFlow.Analysis.Complex.CanonicalRealTangentJMap

noncomputable section
namespace MMPCheck

open private regular_test_eq from InitialRegular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- The pullback of a two-form in an ordered pair of constant real directions. -/
def currentComponent (ωₜ : DifferentialForm II V 2) (ψ : E → V) (v w z : E) : ℝ :=
  ωₜ (ψ z) ![mfderiv II II ψ z v, mfderiv II II ψ z w]

/-- Weak convergence of the coefficient distributions of ωₜ to A + ddᶜu.
These tests involve no positive-time potentials and no reference metric. -/
def WeakInitialForms (ωₜ : ℝ → DifferentialForm II V 2) (A : DifferentialForm II V 2)
    (u : V → ℝ) : Prop :=
  ∀ (D : Set E) (ψ : E → V), IsOpen D → InjOn ψ D →
    (∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z)) →
    ∀ (v w : E) (η : E → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
    Tendsto (fun t => ∫ z, currentComponent (ωₜ t) ψ v w z * η z ∂modelHaar)
      (𝓝[>] 0) (𝓝 ((∫ z, currentComponent A ψ v w z * η z ∂modelHaar) +
        ∫ z, u (ψ z) * modelDdc η z v w ∂modelHaar))

omit [FiniteDimensional ℂ E] in
private theorem current_j_slot {ψ : E → V} {z : E} (h : ContMDiffAt IC IC ∞ ψ z)
    (v : E) (A : DifferentialForm II V 2) :
    currentComponent A ψ v (Complex.I • v) z = regularDiagonal A ψ v z := by
  have e := canonicalRealTangentJ_mfderiv (h.mdifferentiableAt (by simp)) v
  have hJ := canonicalJ_in_preferred_coordinates (E := E) (M := E) z v
  erw [hJ] at e
  unfold currentComponent regularDiagonal
  dsimp only
  rw [e]

/-- Take the ordered pair v, Jv. Holomorphicity moves J to the target and
Hermitian symmetry recovers the diagonal metric. Only proper times are used. -/
theorem initial_current_forms {ωₜ : ℝ → DifferentialForm II V 2}
    {A : DifferentialForm II V 2} {u : V → ℝ} (hw : WeakInitialForms ωₜ A u)
    {g : ℝ → SmoothRiemannianMetric II V} {T : ℝ} (hT : 0 < T)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧ ωₜ t = canonicalFundamentalForm (g t)) :
    RegularWeakCurrent g A u := by
  intro D ψ ho hi hψ v η hη hk hs
  have h := hw D ψ ho hi hψ v (Complex.I • v) η hη hk hs
  have ha : (∫ z, currentComponent A ψ v (Complex.I • v) z * η z ∂modelHaar) =
      ∫ z, regularDiagonal A ψ v z * η z ∂modelHaar :=
    regular_test_eq hs fun z hz => current_j_slot (hψ z hz).1 v A
  have hu : (∫ z, u (ψ z) * modelDdc η z v (Complex.I • v) ∂modelHaar) =
      (∫ z, u (ψ z) * scalarPlane v (Complex.I • v) η z ∂modelHaar) / 2 := by
    rw [← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    rw [← current_transpose_plane, current_transpose_ddc hη]
    ring
  rw [ha, hu] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  apply regular_test_eq hs
  intro z hz
  obtain ⟨hh, he⟩ := hg t ht
  rw [current_j_slot (hψ z hz).1, he, pullbackMetricCoefficients_apply]
  unfold regularDiagonal
  dsimp only
  rw [canonicalFundamentalForm_apply (g t) hh, hh]

/-- Transfer the weak initial data of the given forms to the unique
metric family on the resolution open together with its initial tests. -/
theorem initial_forms_on_open [T2Space M] [SigmaCompactSpace M] [T2Space V]
    [SigmaCompactSpace V] (j : M → V) (hj : nativeDiscPointForward E j)
    {ωₜ : ℝ → DifferentialForm II V 2} {A : DifferentialForm II V 2} {u : V → ℝ}
    (hw : WeakInitialForms ωₜ A u) {h : ℝ → SmoothRiemannianMetric II V} {T : ℝ} (hT : 0 < T)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (h t) ∧ ωₜ t = canonicalFundamentalForm (h t)) :
    ∃! g, nativeDiscPointTransport j h g ∧
      InitialWeakCurrent g
        (DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A)
        (u ∘ j) :=
  initial_regular_transport j hj (initial_current_forms hw hT hg)

end MMPCheck
end
