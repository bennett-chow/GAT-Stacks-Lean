/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSectionContact
import OriginalLeviCutoffSources

/-! # Logarithmic exhaustion on the exact common nonzero locus -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open GlobalHermitianSectionCapacity ConvexHermitianCutoffs
open scoped Manifold ContDiff Topology ComplexConjugate
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
local notation "Sections" => HolSection (E := E) (V := V)
local notation "Line" => LineMetric (E := E) (V := V)
variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]

/-- The open set is characterized by the common base locus. The
reference form is pulled back by its given holomorphic embedding. -/
def nativeSectionExhaustionContract (h : Line) (g : SmoothRiemannianMetric II M)
    (j : U → M) (q : SmoothRiemannianMetric II U) : Prop :=
  IsHermitian h → CanonicalKahler.Hermitian g →
  ∀ hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j, Topology.IsEmbedding j →
    canonicalFundamentalForm q = DifferentialForm.pullback j
      (SchwarzPotential.contMDiff_real_of_complex hj) (canonicalFundamentalForm g) →
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (σ : Fin d → Sections),
      Set.range j = {y | ∃ i, σ i y ≠ 0} →
      ∃ (A : ℝ) (L : C^∞⟮II, U; ℝ⟯),
        (∀ x, L x = A - Real.log (∑ i, normSquare h (σ i) (j x))) ∧
        (∀ x, 1 ≤ L x) ∧ (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
        IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • canonicalFundamentalForm q)

open private ddc_sub ddc_closed from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence
open private support_pull_eval from RicciFlow.Geometry.Flow.RicciFlow.NativeSupportPullback
open SchwarzPotential FCapacityCanonicalApproximation
local notation "JU" => canonicalRealTangentJ (E := E) (M := U)
local notation "JM" => canonicalRealTangentJ (E := E) (M := M)

private lemma contact_levi_transfer {j : U → M}
    (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j)
    (g : SmoothRiemannianMetric II M) (hg : CanonicalKahler.Hermitian g)
    (L : C^∞⟮II, U; ℝ⟯) (C : ℝ)
    (hs : ∀ x : U, ∃ v : C^∞⟮II, M; ℝ⟯, IsLocalMax (fun y => v (j y) + L y) x ∧
      IsSemipositive11 (manifoldDdc JM v v.contMDiff + C • canonicalFundamentalForm g)) :
    IsSemipositive11 (manifoldDdc JU (-L) (-L).contMDiff + C •
      DifferentialForm.pullback j (contMDiff_real_of_complex hj) (canonicalFundamentalForm g)) := by
  have hr := contMDiff_real_of_complex hj
  let η := DifferentialForm.pullback j hr (canonicalFundamentalForm g)
  let D := manifoldDdc JU (-L) (-L).contMDiff
  constructor
  · intro x v w
    have he : η x ![JU x v, JU x w] = η x ![v, w] := by
      unfold η
      rw [support_pull_eval, support_pull_eval,
        canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x),
        canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x),
        canonicalFundamentalForm_apply g hg, canonicalFundamentalForm_apply g hg]
      exact hg _ _ _
    change D x ![JU x v, JU x w] + C * η x ![JU x v, JU x w] = D x ![v, w] + C * η x ![v, w]
    exact congrArg₂ (· + ·) ((ddc_closed (-L)).2 x v w) (congrArg (C * ·) he)
  intro x w
  obtain ⟨v, hv, hc⟩ := hs x
  let Y : C^∞⟮II, U; ℝ⟯ := ⟨v ∘ j, v.contMDiff.comp hr⟩
  have hmax : IsLocalMax (⇑(Y - (-L))) x := by
    rw [sub_neg_eq_add]
    exact hv
  have hm := manifoldDdc_nonpos_of_isLocalMax E U (⇑(Y - (-L))) (Y - (-L)).contMDiff x hmax w
  rw [ddc_sub, sub_eq_add_neg] at hm
  let z := ![w, JU x w]
  let B := DifferentialForm.pullback j hr (manifoldDdc JM v v.contMDiff)
  have ht : 0 ≤ B x z + C * η x z := by
    dsimp only [B, η, z]
    rw [support_pull_eval, support_pull_eval,
      canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x)]
    exact hc.2 (j x) _
  unfold B at ht
  rw [pullback_manifoldDdc JU JM hr
    (fun y => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) y)) v.contMDiff] at ht
  let R := manifoldDdc JU Y Y.contMDiff
  change R x z + (-1) * D x z ≤ 0 at hm
  change 0 ≤ R x z + C * η x z at ht
  change 0 ≤ D x z + C * η x z
  linarith only [hm, ht]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ U]
    [ChartedSpace E M] [ChartedSpace E U] in
private lemma contact_compact [CompactSpace M] {j : U → M}
    (he : Topology.IsEmbedding j) (S : M → ℝ) (hs : Continuous S)
    (hr : Set.range j = {y | 0 < S y}) (A z : ℝ) :
    IsCompact {x | A - Real.log (S (j x)) ≤ z} := by
  rw [he.isCompact_iff]
  have hi : j '' {x | A - Real.log (S (j x)) ≤ z} = {y | Real.exp (A - z) ≤ S y} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hp : 0 < S (j x) := by
        have hx' : j x ∈ Set.range j := mem_range_self _
        rw [hr] at hx'
        exact hx'
      exact (Real.le_log_iff_exp_le hp).mp (sub_le_comm.mp hx)
    intro hy
    have hp : 0 < S y := (Real.exp_pos _).trans_le hy
    obtain ⟨x, rfl⟩ := (show y ∈ Set.range j by rw [hr]; exact hp)
    exact ⟨x, sub_le_comm.mp ((Real.le_log_iff_exp_le hp).mpr hy), rfl⟩
  rw [hi]
  exact (isClosed_le continuous_const hs).isCompact

variable [CompactSpace M]

/-- The logarithm is taken only where the section sum is positive.
Its upper levels in that locus are compact even at a singular zero set. -/
theorem native_section_exhaustion (h : Line) (g : SmoothRiemannianMetric II M)
    (j : U → M) (q : SmoothRiemannianMetric II U) :
    nativeSectionExhaustionContract h g j q := by
  intro hh hg hj hj' hq
  obtain ⟨C, hc, hv⟩ := native_section_contact h g hh hg
  refine ⟨C, hc, ?_⟩
  intro d σ he
  let S := fun y => ∑ i, normSquare h (σ i) y
  obtain ⟨hs, hw⟩ := hv d σ
  have hr : Set.range j = {y | 0 < S y} := by
    rw [he]
    ext y
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.sum_pos' (fun i _ => normSquare_nonneg h (σ i) y)
        ⟨i, Finset.mem_univ _, h.pos y _ hi⟩
    intro hy
    change 0 < ∑ i, normSquare h (σ i) y at hy
    by_contra hn
    have hz (i : Fin d) : normSquare h (σ i) y = 0 :=
      (normSquare_eq_zero h (σ i) y).mpr (Classical.byContradiction fun hi => hn ⟨i, hi⟩)
    simp [hz] at hy
  have hp (x : U) : 0 < S (j x) := by
    have hx : j x ∈ Set.range j := mem_range_self _
    rw [hr] at hx
    exact hx
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuous.continuousOn
  let L : C^∞⟮II, U; ℝ⟯ := ⟨fun x => B - Real.log (S (j x)), fun x =>
    contMDiffAt_const.sub
      ((Real.contDiffAt_log.mpr (show (S ∘ j) x ≠ 0 from (hp x).ne')).comp_contMDiffAt
        ((hs.comp (contMDiff_real_of_complex hj)) x))⟩
  refine ⟨B, L, fun _ => rfl, ?_, contact_compact hj' S hs.continuous hr B, ?_⟩
  · intro x
    have hB : S (j x) ≤ B := le_trans (le_abs_self _) (by
      rw [← Real.norm_eq_abs]
      exact hb _ (mem_univ _))
    change 1 ≤ B - Real.log (S (j x))
    linarith only [hB, Real.log_le_sub_one_of_pos (hp x)]
  rw [hq]
  apply contact_levi_transfer hj g hg L C
  intro x
  obtain ⟨v, hmax, hv'⟩ := hw _ (hp x)
  refine ⟨v, ?_, hv'⟩
  have hm : ∀ᶠ y in 𝓝 (j x), v y - Real.log (S y) ≤ v (j x) - Real.log (S (j x)) := hmax
  filter_upwards [(hj.continuous.tendsto x).eventually hm] with y hy
  change v (j y) + (B - Real.log (S (j y))) ≤ v (j x) + (B - Real.log (S (j x)))
  linarith only [hy]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_section_exhaustion))

end DifferentialGeometry.PDE.RicciFlow
end
