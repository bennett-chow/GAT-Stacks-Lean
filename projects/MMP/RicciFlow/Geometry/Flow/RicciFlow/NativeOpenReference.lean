/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSectionContact
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # A finite Kähler reference on the resolution locus -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open GlobalHermitianSectionCapacity ConvexHermitianCutoffs
open scoped Manifold ContDiff Topology ComplexConjugate
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
open _root_.MeasureTheory DifferentialGeometry.Integral.Measure SchwarzPotential
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "IC" => 𝓘(ℂ, E)
variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- Construct one Kähler reference with exact physical volume, then
dominate the entire bounded part of any affine real (1,1) family. -/
def nativeOpenReferenceContract (g : SmoothRiemannianMetric II M)
    (O : TopologicalSpace.Opens M) (e : U ≃ₘ⟮IC, IC⟯ O) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
  let j := fun x => (e x : M)
  ∃ (hj : ContMDiff IC IC ∞ j) (q : SmoothRiemannianMetric II U),
    Topology.IsEmbedding j ∧ Set.range j = O ∧ CanonicalKahlerPotential.IsKahler q ∧
    canonicalFundamentalForm q =
      DifferentialForm.pullback j (contMDiff_real_of_complex hj) (canonicalFundamentalForm g) ∧
    _root_.MeasureTheory.Measure.map j (riemannianVolumeMeasure II U q) =
      (riemannianVolumeMeasure II M g).restrict O ∧
    IsFiniteMeasure (riemannianVolumeMeasure II U q) ∧
    ∀ (A χ : DifferentialForm II M 2), IsReal11 A → IsReal11 χ →
    ∀ R : ℝ, 0 ≤ R → ∃ H : ℝ, 0 ≤ H ∧ ∀ t : ℝ, |t| ≤ R →
      IsSemipositive11 (H • canonicalFundamentalForm q -
        DifferentialForm.pullback j (contMDiff_real_of_complex hj) (A + t • χ))

open private support_pull_eval from RicciFlow.Geometry.Flow.RicciFlow.NativeSupportPullback
local notation "JU" => canonicalRealTangentJ (E := E) (M := U)
local notation "JM" => canonicalRealTangentJ (E := E) (M := M)

omit [CompactSpace M] [SigmaCompactSpace U] in
private lemma open_reference_kahler (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g)
    (O : TopologicalSpace.Opens M) (f : U ≃ₘ⟮II, II⟯ O)
    (hj : ContMDiff IC IC ∞ (fun x => (f x : M))) :
    let q := Diffeomorph.pullbackMetricCross (g.restrictOpen O) f
    CanonicalKahlerPotential.IsKahler q ∧ canonicalFundamentalForm q =
      DifferentialForm.pullback (fun x => (f x : M)) (contMDiff_real_of_complex hj)
        (canonicalFundamentalForm g) := by
  intro q
  let j := fun x => (f x : M)
  have hi (x : U) (v w : TangentSpace II x) :
      q.inner x v w = g.inner (j x) (mfderiv II II j x v) (mfderiv II II j x w) := by
    have hd : mfderiv II II j x = mfderiv II II f x := by
      change mfderiv II II (Subtype.val ∘ f) x = _
      rw [mfderiv_comp x
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (f.contMDiff.mdifferentiableAt (by simp)), mfderiv_subtype_val]
      rfl
    rw [hd]
    exact Diffeomorph.pullbackMetricCross_inner (g.restrictOpen O) f x v w
  have hJ (x : U) (v : TangentSpace II x) :
      mfderiv II II j x (JU x v) = JM (j x) (mfderiv II II j x v) :=
    canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x) v
  have hh : CanonicalKahler.Hermitian q := by
    intro x v w
    rw [hi, hi, hJ, hJ, hg.1]
  have he : canonicalFundamentalForm q =
      DifferentialForm.pullback j (contMDiff_real_of_complex hj) (canonicalFundamentalForm g) := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, support_pull_eval, canonicalFundamentalForm_apply g hg.1,
      canonicalFundamentalForm_apply q hh, hi, hJ]
  refine ⟨⟨hh, ?_⟩, he⟩
  rw [he, ← DifferentialForm.exteriorDerivative_pullback, hg.2]
  ext x v
  simp [DifferentialForm.pullback_apply]

private local instance (O : TopologicalSpace.Opens M) : MeasurableSpace O := borel O
private local instance (O : TopologicalSpace.Opens M) : BorelSpace O := ⟨rfl⟩

private lemma open_reference_measure (g : SmoothRiemannianMetric II M)
    (O : TopologicalSpace.Opens M) (f : U ≃ₘ⟮II, II⟯ O) :
    let j := fun x => (f x : M)
    let q := Diffeomorph.pullbackMetricCross (g.restrictOpen O) f
    Measure.map j (riemannianVolumeMeasure II U q) =
      (riemannianVolumeMeasure II M g).restrict O ∧
    IsFiniteMeasure (riemannianVolumeMeasure II U q) := by
  intro j q
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II O.isOpen)
  have hj : Measurable j := (continuous_subtype_val.comp f.continuous).measurable
  have hm : Measure.map j (riemannianVolumeMeasure II U q) =
      (riemannianVolumeMeasure II M g).restrict O := by
    have he : j ∘ f.symm = (Subtype.val : O → M) := by
      funext x
      exact congrArg Subtype.val (f.apply_symm_apply x)
    unfold q
    rw [riemannianVolumeMeasure_pullback_cross, Measure.map_map hj f.symm.continuous.measurable,
      he, map_riemannianVolumeMeasure_restrictOpen]
  refine ⟨hm, ⟨?_⟩⟩
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have ht := congrArg (fun μ : Measure M => μ univ) hm
  rw [Measure.map_apply hj MeasurableSet.univ, preimage_univ] at ht
  rw [ht]
  exact measure_lt_top _ _

private lemma affine_upper_scalar {a c r t H K : ℝ}
    (ha : 0 ≤ H * r + (-1) * a) (hc : 0 ≤ K * r + c)
    (hc' : 0 ≤ K * r + (-1) * c) (R : ℝ) (ht : |t| ≤ R) :
    0 ≤ (H + R * K) * r + (-1) * (a + t * c) := by
  have h : |c| ≤ K * r := abs_le.mpr ⟨by linarith, by linarith⟩
  have htc : t * c ≤ R * (K * r) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul ht h (abs_nonneg _) ((abs_nonneg _).trans ht)
  linarith only [ha, htc]

omit [T2Space M] in
private lemma compact_affine_upper (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahler.Hermitian g)
    (A χ : DifferentialForm II M 2) (hA : IsReal11 A) (hχ : IsReal11 χ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t : ℝ, |t| ≤ R →
      IsSemipositive11 (H • canonicalFundamentalForm g - (A + t • χ)) := by
  obtain ⟨H, hH, _, hb⟩ := CompactFormDomination.exists_uniform_real11_domination g hg A hA
  obtain ⟨K, hK, hc, hd⟩ := CompactFormDomination.exists_uniform_real11_domination g hg χ hχ
  refine ⟨H + R * K, by positivity, ?_⟩
  intro t ht
  rw [sub_eq_add_neg]
  let η := canonicalFundamentalForm g
  constructor
  · intro x v w
    let z := ![JM x v, JM x w]
    let y := ![v, w]
    have he : η x z = η x y := by
      dsimp only [η, z, y]
      rw [canonicalFundamentalForm_apply g hg, canonicalFundamentalForm_apply g hg, hg]
    change (H + R * K) * η x z + (-1) * (A x z + t * χ x z) =
      (H + R * K) * η x y + (-1) * (A x y + t * χ x y)
    rw [he, show A x z = A x y from hA x v w, show χ x z = χ x y from hχ x v w]
  intro x v
  let z := ![v, JM x v]
  have ha := hb.2 x v
  have hu := hd.2 x v
  rw [sub_eq_add_neg] at ha hu
  exact affine_upper_scalar (a := A x z) (c := χ x z) (r := η x z)
    (H := H) (K := K) ha (hc.2 x v) hu R ht

omit [FiniteDimensional ℂ E] [T2Space U] [SigmaCompactSpace U] [T2Space M] [CompactSpace M] in
private lemma open_reference_pull {j : U → M} (hj : ContMDiff IC IC ∞ j)
    (η A : DifferentialForm II M 2) (H : ℝ) (hh : IsSemipositive11 (H • η - A)) :
    let P := fun α : DifferentialForm II M 2 =>
      DifferentialForm.pullback j (contMDiff_real_of_complex hj) α
    IsSemipositive11 (H • P η - P A) := by
  intro P
  rw [sub_eq_add_neg] at hh ⊢
  have he (x : U) (v w : TangentSpace II x) :
      (H • P η + -P A) x ![v, w] =
        (H • η + -A) (j x) ![mfderiv II II j x v, mfderiv II II j x w] := by
    change H * (P η) x ![v, w] + (-1) * (P A) x ![v, w] = _
    dsimp only [P]
    rw [support_pull_eval, support_pull_eval]
    rfl
  constructor
  · intro x v w
    rw [he, he, canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x),
      canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x), hh.1]
  intro x v
  rw [he, canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x)]
  exact hh.2 _ _

/-- Use the same diffeomorphism in the pullback metric, the change of
variables and the comparison of the affine part. -/
theorem native_open_reference (g : SmoothRiemannianMetric II M)
    (O : TopologicalSpace.Opens M) (e : U ≃ₘ⟮IC, IC⟯ O) :
    nativeOpenReferenceContract g O e := by
  intro hg j
  let f : U ≃ₘ⟮II, II⟯ O :=
    ⟨e.toEquiv, contMDiff_real_of_complex e.contMDiff, contMDiff_real_of_complex e.symm.contMDiff⟩
  let q := Diffeomorph.pullbackMetricCross (g.restrictOpen O) f
  have hj : ContMDiff IC IC ∞ j := contMDiff_subtype_val.comp e.contMDiff
  have he : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
  have hr : Set.range j = O := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    intro hy
    exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  obtain ⟨hk, hp⟩ := open_reference_kahler g hg O f hj
  obtain ⟨hm, hv⟩ := open_reference_measure g O f
  refine ⟨hj, q, he, hr, hk, hp, hm, hv, ?_⟩
  intro A χ hA hχ R hR
  obtain ⟨H, hH, hu⟩ := compact_affine_upper g hg.1 A χ hA hχ R hR
  refine ⟨H, hH, ?_⟩
  intro t ht
  rw [show canonicalFundamentalForm q = _ from hp]
  exact open_reference_pull hj _ _ _ (hu t ht)

end DifferentialGeometry.PDE.RicciFlow
end
