/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingProjection

/-! # Controlled local graphs in a compact resolution neighborhood -/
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

/-- A compact neighborhood and finitely many ambient projections.
Each smooth point has one local inverse of controlled derivative.
For each projection only points admitting local sections are counted. -/
def nativeDiscMarkingLocalGraphs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  ∃ (j m N : ℕ) (p : Fin m → E → EuclideanSpace ℂ (Fin j)) (K : Set E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧
    (∀ i, ∀ z ∈ K, ContDiffAt ℂ 2 (p i) z) ∧
    (∀ z ∈ K ∩ S, ∃ i, ∃ G : D → E,
      G (p i z) = z ∧ ContDiffAt ℂ 2 G (p i z) ∧ ‖fderiv ℂ G (p i z)‖ ≤ 2 ∧
      (∀ᶠ a in 𝓝 (p i z), G a ∈ S ∧ p i (G a) = a) ∧
      ∀ᶠ w in 𝓝[S] z, G (p i w) = w) ∧
    ∀ i (b : D) (B : Set E), B ⊆ S →
      (∀ z ∈ B, p i z = b ∧
        ∃ G : D → E, G b = z ∧ DifferentiableAt ℂ G b ∧
          ∀ᶠ a in 𝓝 b, G a ∈ S ∧ p i (G a) = a) →
      B.Finite ∧ B.ncard ≤ N

/-- Use the inverse function theorem in the given parameters.
The graph radius is local while the derivative and count bounds are uniform. -/
def nativeDiscMarkingSheetsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingProjections S U x → nativeDiscMarkingLocalGraphs S U x

private lemma inverse_graph {D N : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] [NormedAddCommGroup N] [NormedSpace ℂ N]
    (S : Set N) (z : N) (G : D → N) (L p : N → D) (hG : G 0 = z) (hL : L z = 0)
    (hg : ContDiffAt ℂ 2 G 0) (hl : ContDiffAt ℂ 2 L z) (hp : ContDiffAt ℂ 2 p z)
    (hi : Function.Injective (fderiv ℂ G 0))
    (hle : ∀ v, ‖fderiv ℂ G 0 v‖ ≤ 2 * ‖fderiv ℂ p z (fderiv ℂ G 0 v)‖)
    (hs : ∀ᶠ a in 𝓝 0, G a ∈ S) (hr : ∀ᶠ w in 𝓝[S] z, G (L w) = w) :
    ∃ H : D → N, H (p z) = z ∧ ContDiffAt ℂ 2 H (p z) ∧ ‖fderiv ℂ H (p z)‖ ≤ 2 ∧
      (∀ᶠ a in 𝓝 (p z), H a ∈ S ∧ p (H a) = a) ∧ ∀ᶠ w in 𝓝[S] z, H (p w) = w := by
  let : CompleteSpace D := FiniteDimensional.complete ℂ D
  let F := p ∘ G
  have hf : ContDiffAt ℂ 2 F 0 := (hG.symm ▸ hp : ContDiffAt ℂ 2 p (G 0)).comp _ hg
  have hF : F 0 = p z := by simp [F, hG]
  have hd : fderiv ℂ F 0 = (fderiv ℂ p z).comp (fderiv ℂ G 0) := by
    rw [← hG] at hp ⊢
    exact fderiv_comp _ (hp.differentiableAt (by decide)) (hg.differentiableAt (by decide))
  have hin : Function.Injective (fderiv ℂ F 0) := by
    intro u v he
    have hzero : fderiv ℂ F 0 (u - v) = 0 := by rw [map_sub, he, sub_self]
    have h := hle (u - v)
    rw [← ContinuousLinearMap.comp_apply, ← hd, hzero, norm_zero, mul_zero] at h
    exact hi (sub_eq_zero.mp (by rw [← map_sub]; exact norm_le_zero_iff.mp h))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
    (f := (fderiv ℂ F 0).toLinearMap)).mp hin
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℂ F 0)
    (LinearMap.ker_eq_bot.mpr hin) (LinearMap.range_eq_top.mpr hsur)
  have hd' : HasFDerivAt F (A : D →L[ℂ] D) 0 := (hf.differentiableAt (by decide)).hasFDerivAt
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let e := hf.toOpenPartialHomeomorph F hd' hn
  have he : (e : D → D) = F := rfl
  have h₀ := hf.mem_toOpenPartialHomeomorph_source hd' hn
  have h₁ : p z ∈ e.target := hF ▸ e.map_source h₀
  have hv : e.symm (p z) = 0 := by rw [← hF, ← he, e.left_inv h₀]
  have hv' : ContDiffAt ℂ 2 e.symm (p z) := by
    rw [← hF]
    exact hf.to_localInverse hd' hn
  let H := G ∘ e.symm
  have hH : H (p z) = z := by simp only [H, Function.comp_apply, hv, hG]
  have hh : ContDiffAt ℂ 2 H (p z) := (hv.symm ▸ hg : ContDiffAt ℂ 2 G (e.symm (p z))).comp _ hv'
  have hsec : ∀ᶠ a in 𝓝 (p z), H a ∈ S ∧ p (H a) = a := by
    have ht : Tendsto e.symm (𝓝 (p z)) (𝓝 0) := hv ▸ hv'.continuousAt.tendsto
    filter_upwards [ht.eventually hs, e.open_target.mem_nhds h₁] with a ha ha'
    exact ⟨ha, e.right_inv ha'⟩
  refine ⟨H, hH, hh, ?_, hsec, ?_⟩
  · have hid : F ∘ e.symm =ᶠ[𝓝 (p z)] id := hsec.mono fun _ h => h.2
    have heq := hid.fderiv_eq (𝕜 := ℂ)
    have df : DifferentiableAt ℂ F (e.symm (p z)) := hv.symm ▸ hd'.differentiableAt
    have dg : DifferentiableAt ℂ G (e.symm (p z)) := hv.symm ▸ hg.differentiableAt (by decide)
    have dv := hv'.differentiableAt (by decide)
    rw [fderiv_comp _ df dv, hv, hd, fderiv_id] at heq
    unfold H
    rw [fderiv_comp _ dg dv, hv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have h := hle (fderiv ℂ e.symm (p z) v)
    rw [show fderiv ℂ p z (fderiv ℂ G 0 (fderiv ℂ e.symm (p z) v)) = v from
      DFunLike.congr_fun heq v] at h
    exact h
  have ht : Tendsto L (𝓝 z) (𝓝 0) := hL ▸ hl.continuousAt.tendsto
  filter_upwards [hr, nhdsWithin_le_nhds (ht (e.open_source.mem_nhds h₀))] with w hw hw'
  have he' : p w = e (L w) := by rw [he, show F (L w) = p (G (L w)) from rfl, hw]
  unfold H
  rw [he', Function.comp_apply, e.left_inv hw', hw]

/-- Shrink once for all projections. Recenter each section at
the origin only when applying the transverse multiplicity estimate. -/
theorem native_disc_marking_sheets : nativeDiscMarkingSheetsContract := by
  intro E _ _ _ S U x h
  obtain ⟨_, ho, hx, j, m, N, p, hj, hpatch, hp, hproj, hcnt⟩ := h
  let D := EuclideanSpace ℂ (Fin j)
  have hsm : ∀ᶠ z in 𝓝 x, ∀ i, ContDiffAt ℂ 2 (p i) z :=
    eventually_all.mpr fun i => (hp i).eventually (by decide)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hx) (hsm.and hproj))
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  refine ⟨j, m, N, p, Metric.closedBall x r, hj, isCompact_closedBall _ _,
    fun _ hz => (hball hz).1, Metric.closedBall_mem_nhds x hr,
    fun i _ hz => (hball hz).2.1 i, ?_, ?_⟩
  · intro z hz
    obtain ⟨G, L, hG, hL, hg, hl, h₁, h₂⟩ := hpatch z hz.2
    have hid : L ∘ G =ᶠ[𝓝 (0 : D)] id := h₁.mono fun _ h' => h'.2
    have he := hid.fderiv_eq (𝕜 := ℂ)
    have dl : DifferentiableAt ℂ L (G 0) := hG.symm ▸ hl.differentiableAt (by decide)
    rw [fderiv_comp _ dl (hg.differentiableAt (by decide)), fderiv_id] at he
    have hi : Function.Injective (fderiv ℂ G 0) := by
      intro u v huv
      have hh := congrArg (fderiv ℂ L (G 0)) huv
      exact (DFunLike.congr_fun he u).symm.trans (hh.trans (DFunLike.congr_fun he v))
    obtain ⟨i, hle⟩ := (hball hz.1).2.2 (fderiv ℂ G 0) hi
    exact ⟨i, inverse_graph S z G L (p i) hG hL hg hl ((hball hz.1).2.1 i) hi hle
      (h₁.mono fun _ h' => h'.1) h₂⟩
  intro i b B hB h
  apply hcnt i b B hB
  intro z hz
  obtain ⟨he, G, hG, hg, hs⟩ := h z hz
  let T := fun a : D => a + b
  have hT : T 0 = b := zero_add _
  have hd : HasFDerivAt T (ContinuousLinearMap.id ℂ D) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : D)).add_const b
  have ht : Tendsto T (𝓝 0) (𝓝 b) := hT ▸ hd.continuousAt.tendsto
  refine ⟨he, G ∘ T, by rw [Function.comp_apply, hT, hG], ?_,
    (ht.eventually hs).mono fun _ h' => h'.1, ?_⟩
  · exact (hT.symm ▸ hg : DifferentiableAt ℂ G (T 0)).comp _ hd.differentiableAt
  have hid : p i ∘ G ∘ T =ᶠ[𝓝 0] T := (ht.eventually hs).mono fun _ h' => h'.2
  rw [hid.fderiv_eq, hd.fderiv]
  exact Function.surjective_id

end DifferentialGeometry.PDE.RicciFlow
end
