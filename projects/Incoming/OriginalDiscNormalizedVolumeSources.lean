/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalizedVolume
import OriginalDiscPhysicalDensitySources

/-! # Uniform flow densities after every positive restart -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open FCapacityDistinctPrimeDensity (admissibleExponent exceptional closedPolydisc localNorms)
open FCapacityDistinctPrimeDensity.Proof
local notation "sncWeight" => FCapacityDistinctPrimeDensity.density

/-- The physical flow density, in the normalization used by
the finite Poisson argument, is bounded in one Lᵖ up to T. -/
def nativeDiscMovingLpContract (h : SmoothRiemannianMetric II M) : Prop :=
  let ν := riemannianVolumeMeasure II M h
  let μ := (ν univ)⁻¹ • ν
  let ρ := ν.real univ
  IsCompact (univ : Set M) → CanonicalKahler.Hermitian h →
  ∀ {ι : Type*} [Fintype ι] (α : ι → ℝ), (∀ i, -1 < α i) →
    ∃ q : ℝ, admissibleExponent α q ∧
    ∀ (r : M → ι → ℝ) (b : M → ℝ), (∀ i, Continuous fun y => r y i) →
    Continuous b → (∀ y, 0 < b y) → ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
    (∀ p, ∃ χ : OpenPartialHomeomorph M (Model (n + 2)),
      p ∈ χ.source ∧ χ p = 0 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ χ.symm χ.target ∧
      ∃ (I : Finset ι) (j : ι → Fin (n + 2)),
        Set.InjOn j (I : Set ι) ∧ nativeDiscAxisGerms r p χ I j) →
  ∀ (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω], Nonempty Ω →
    let j := (Subtype.val : Ω → M)
    let η := DifferentialForm.pullback j contMDiff_subtype_val (canonicalFundamentalForm h)
    (∀ y i, 0 ≤ r y i) → (∀ y, y ∈ Ω ↔ 0 < ∏ i, r y i) →
    let W := fun x : Ω => b x * ∏ i, r x i ^ (α i)
    ∀ (φ : ℝ → C^∞⟮II, Ω; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II Ω)
      (A χ : Form E Ω 2) (T : ℝ), nativeDiscAffineClockPath (h.restrictOpen Ω) φ g W A χ T →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ A x e + T * χ x e) →
    ∀ a ∈ Ioo 0 T, 0 < ρ ∧ ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧ ∀ t ∈ Ico a T,
    (∀ x, |φ t x| ≤ B) ∧
    ∃ f : M → ℝ, (∀ y, 0 ≤ f y) ∧ (∀ y ∉ Ω, f y = 0) ∧
      MemLp f (ENNReal.ofReal q) μ ∧ lpNorm f (ENNReal.ofReal q) μ ≤ K ∧
      ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f (range j) ∧
      Measure.map j (riemannianVolumeMeasure II Ω (g t)) =
        μ.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      ∀ x : Ω, f x = ρ * volumeRatio (canonicalFundamentalForm (g t)) η x

/-- Both constants are chosen before the observation time.
Only the upper speed is needed, so the right endpoint stays open. -/
theorem native_disc_moving_lp (h : SmoothRiemannianMetric II M) :
    nativeDiscMovingLpContract h := by
  unfold nativeDiscMovingLpContract
  intro ν μ ρ hc hh ι _ α hα
  obtain ⟨q, hq, hprod⟩ := native_disc_adapted_lp h hc α hα
  refine ⟨q, hq, ?_⟩
  intro r b hr hb hbp n hn hax Ω _ hne j η hnn ho W φ g A χ T path hend a ha
  let r' := fun i y => r y i
  let G := sncWeight r' α b
  obtain ⟨hz, hl⟩ := hprod r b hr hb hbp n hn hax
  have hfull : ∀ᵐ y ∂ν, y ∈ Ω := by
    rw [ae_iff]
    refine measure_mono_null ?_ hz
    intro y hn'
    by_contra hy
    apply hn'
    apply (ho y).mpr
    exact Finset.prod_pos fun i _ => lt_of_le_of_ne (hnn y i)
      (fun h' => hy ⟨i, h'.symm⟩)
  have he (x : Ω) : G x = W x := by
    have hnz : (x : M) ∉ exceptional r' := by
      rintro ⟨i, hi⟩
      exact ((ho x).mp x.property).ne' (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    simp only [G, FCapacityDistinctPrimeDensity.density, ite_eq_right hnz]
    rfl
  obtain ⟨B, hB, hu, _⟩ := native_disc_affine_speed (h.restrictOpen Ω) φ g W A χ T path hend a ha
  obtain ⟨hρ, K, hK, hv⟩ := native_disc_normalized_volume h hc hh Ω hne hfull G q B hl
    (fun x => (path.2.1 x).trans_eq (he x).symm)
  refine ⟨hρ, B, K, hB, hK, ?_⟩
  intro t ht
  refine ⟨fun x => (hu t ht x).1, hv (g t) (path.2.2.2.1 t ⟨ha.1.trans_le ht.1, ht.2⟩).1 ?_⟩
  intro x
  rw [he]
  exact (hu t ht x).2.1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_moving_lp))

end DifferentialGeometry.PDE.RicciFlow
end
