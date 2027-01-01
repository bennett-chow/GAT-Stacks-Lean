/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInterior

/-! # Compact Green on regular pieces of the original chart fibers -/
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

/-- The regular piece carries one finite immersion volume
on a compact neighborhood with the full compact Green property. -/
def nativeDiscMarkingImmersed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  letI : MeasurableSpace E := borel E
  ∃ K, IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧ nativeDiscPieceImmersion (K ∩ S) K x

/-- Local compact Green with a single frame and measure
gives the full compact test identity on the same regular piece. -/
def nativeDiscMarkingGreenContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingLocalGreen S U x → nativeDiscMarkingImmersed S U x

open private plate from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCutStokes

section
variable {j : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [MeasurableSpace N]
  {v : N → Fin j → N} {μ : Measure N} {S : Set N} {f g u w : N → ℝ}

private def green_pair (μ : Measure N) (v : N → Fin j → N) (f g : N → ℝ) : Prop :=
  Integrable (fun z => f z * nativeDiscPlaneTrace v g z) μ ∧
  Integrable (fun z => g z * nativeDiscPlaneTrace v f z) μ ∧
  (∫ z, f z * nativeDiscPlaneTrace v g z ∂μ) = ∫ z, g z * nativeDiscPlaneTrace v f z ∂μ

private lemma green_split (ha : ∀ᵐ z ∂μ, z ∈ S)
    (hu : ∀ z ∈ S, ContDiffAt ℝ ∞ u z) (hw : ∀ z ∈ S, ContDiffAt ℝ ∞ w z)
    (he : g = fun z => u z + w z) (h₁ : green_pair μ v f u) (h₂ : green_pair μ v f w) :
    green_pair μ v f g := by
  let L := fun (a : N → ℝ) z => f z * nativeDiscPlaneTrace v a z
  let R := fun (a : N → ℝ) z => a z * nativeDiscPlaneTrace v f z
  have hl : L g =ᵐ[μ] L u + L w := by
    filter_upwards [ha] with z hz
    have hd (d : N) : nativeDiscLevi g z d = nativeDiscLevi u z d + nativeDiscLevi w z d := by
      rw [he]
      simpa only [one_mul, add_zero] using
        (native_disc_affine_levi u w z 1 0 ((hu z hz).of_le (by simp))
          ((hw z hz).of_le (by simp))).2 d
    simp only [L, Pi.add_apply, nativeDiscPlaneTrace, hd, mul_add, Finset.sum_add_distrib]
  have hr : R g = R u + R w := by
    funext z
    simp only [he, R, Pi.add_apply, add_mul]
  obtain ⟨hlu, hru, hgu⟩ := h₁
  obtain ⟨hlw, hrw, hgw⟩ := h₂
  change Integrable (L g) μ ∧ Integrable (R g) μ ∧ (∫ z, L g z ∂μ) = ∫ z, R g z ∂μ
  rw [hr]
  refine ⟨(hlu.add hlw).congr hl.symm, hru.add hrw, ?_⟩
  rw [integral_congr_ae hl, integral_add' hlu hlw, integral_add' hru hrw, hgu, hgw]

variable [FiniteDimensional ℂ N]

omit [MeasurableSpace N] in
private lemma split_support {C U V : Set N}
    (hc : IsCompact C) (hu : IsOpen U) (hv : IsOpen V) (hcov : C ⊆ U ∪ V)
    (hs : ∀ z ∈ S, g z ≠ 0 → z ∈ C) :
    ∃ (b : N → ℝ), ContDiff ℝ ∞ b ∧
      C ∩ tsupport b ⊆ U ∧ C ∩ tsupport (fun z => 1 - b z) ⊆ V ∧
      (∀ z ∈ S, b z * g z ≠ 0 → z ∈ C ∩ tsupport b) ∧
      (∀ z ∈ S, (1 - b z) * g z ≠ 0 → z ∈ C ∩ tsupport (fun z => 1 - b z)) := by
  have hd : IsCompact (C \ V) := hc.diff hv
  have he : C \ V ⊆ interior U := by
    rw [hu.interior_eq]
    exact fun _ h => (hcov h.1).resolve_right h.2
  obtain ⟨b, hb, hbu, _, h1⟩ := plate U _ hd he
  refine ⟨b, hb, fun _ h => interior_subset (hbu h.2), ?_, ?_, ?_⟩
  · rintro z ⟨hz, hn⟩
    by_contra h
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hn
    filter_upwards [h1 z ⟨hz, h⟩] with x hx
    exact sub_eq_zero.mpr hx.symm
  · intro z hz hn
    exact ⟨hs z hz (right_ne_zero_of_mul hn), subset_closure (left_ne_zero_of_mul hn)⟩
  · intro z hz hn
    exact ⟨hs z hz (right_ne_zero_of_mul hn), subset_closure (left_ne_zero_of_mul hn)⟩
end

/-- Split only the compact test, keeping the first test,
the frame and the finite measure fixed throughout the cover. -/
theorem native_disc_marking_green : nativeDiscMarkingGreenContract := by
  classical
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  obtain ⟨j, K, t, μ, v, hj, hK, hu, hx, _, hf, ha, hm, ho, hl, O, hc, hs⟩ := h
  have ha' : ∀ᵐ z ∂μ, z ∈ K ∩ S := ha.mono fun _ hz => hz.1
  refine ⟨K, hK, hu, hx, μ, j, v, hf, ha', hj, hm, ha'.mono ho, hl, ?_⟩
  intro f g hF hG hsupport
  obtain ⟨C, hC, hsub, hcg⟩ := hsupport
  change green_pair μ v f g
  have hO (a) := (hs a).1
  obtain ⟨s, hcov⟩ := hC.elim_finite_subcover O hO (fun _ h => hc (hsub h).1)
  induction s using Finset.induction_on generalizing C g with
  | empty =>
    by_cases ht : Nonempty t
    · refine (hs ht.some).2 f g hF hG ⟨C, hC, hsub, ?_, hcg⟩
      have he : C = ∅ := by simpa using hcov
      rw [he]
      exact empty_subset _
    have hμ : μ = 0 := by
      apply ae_eq_bot.mp
      apply empty_mem_iff_bot.mp
      exact ha'.mono fun _ h => (ht ⟨(mem_iUnion.mp (hc h)).choose⟩).elim
    simp [green_pair, hμ]
  | @insert a s _ ih =>
    let V := ⋃ i ∈ s, O i
    have hV : IsOpen V := isOpen_iUnion fun i => isOpen_iUnion fun _ => hO i
    have hc' : C ⊆ O a ∪ V := by simpa only [Finset.set_biUnion_insert, V] using hcov
    obtain ⟨b, hb, h₁, h₂, h₃, h₄⟩ := split_support hC (hO a) hV hc' hcg
    let u := fun z => b z * g z
    let w := fun z => (1 - b z) * g z
    have hu' : ∀ z ∈ K ∩ S, ContDiffAt ℝ ∞ u z :=
      fun z hz => hb.contDiffAt.mul (hG z hz)
    have hw' : ∀ z ∈ K ∩ S, ContDiffAt ℝ ∞ w z :=
      fun z hz => (contDiffAt_const.sub hb.contDiffAt).mul (hG z hz)
    refine green_split ha' hu' hw' ?_ ?_ ?_
    · funext z
      dsimp only [u, w]
      ring
    · exact (hs a).2 f u hF hu' ⟨_, hC.inter_right isClosed_closure,
        fun _ h => hsub h.1, h₁, h₃⟩
    · exact ih w hw' _ (hC.inter_right isClosed_closure) (fun _ h => hsub h.1) h₄ h₂

end DifferentialGeometry.PDE.RicciFlow
end
