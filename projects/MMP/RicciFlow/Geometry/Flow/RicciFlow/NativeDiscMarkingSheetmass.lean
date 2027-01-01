/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFloor
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInduced
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaInequality

/-! # Volume from bounded projective lifts of countably many sheets -/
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

open DifferentialGeometry.Geometry

/-- Near each missing point the piece has a countable parametrization.
Its parameter sets have bounded multiplicity inside one compact set.
The projective lifts need only have bounded first derivative on these sets. -/
def nativeDiscSheetPiece {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X]
    (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (n : ℕ) : Prop :=
  let N := EuclideanSpace ℂ (Fin (n + 1))
  ∃ C : ChartedSpace N S, letI : ChartedSpace N S := C
  ∃ H : IsManifold 𝓘(ℂ, N) ∞ S, letI : IsManifold 𝓘(ℂ, N) ∞ S := H
  ∃ K : SigmaCompactSpace S, letI : SigmaCompactSpace S := K
  let j : S → Y := ι ∘ Subtype.val
  ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j ∧
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) j x)) ∧
    ∀ x ∈ closure S, x ∉ S →
      ∃ (U : Set X) (t : Set F) (C : Set N) (m : ℕ) (R : ℝ),
        U ∈ 𝓝 x ∧ t.Countable ∧ IsCompact C ∧ 0 < R ∧
        ∃ (B W : t → Set N) (γ : t → N → S),
          Subtype.val ⁻¹' U ⊆ ⋃ i, γ i '' B i ∧
          (∀ b, {i | b ∈ B i}.Finite ∧ {i | b ∈ B i}.ncard ≤ m) ∧
          ∀ i, MeasurableSet (B i) ∧ B i ⊆ C ∧ IsOpen (W i) ∧ B i ⊆ W i ∧
            (∀ b ∈ W i, ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ (γ i) b) ∧
            ∀ b ∈ B i, ∃ Z : N → EuclideanSpace ℂ (Fin k),
              ContDiffAt ℂ 2 Z b ∧ 1 ≤ ‖Z b‖ ∧ ‖fderiv ℂ Z b‖ ≤ R ∧
              ∀ᶠ y in 𝓝 b, ∃ r : ℂ, V (j (γ i y)) = r • Z y

/-- Bounded multiplicity and the area inequality imply finite induced volume. -/
def nativeDiscMarkingSheetmassContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)), (∀ y, ‖V y‖ = 1) →
    ∀ (S : Set X) (j : X → Y) (n : ℕ),
      nativeDiscSheetPiece (F := F) S j V n → nativeDiscFinitePiece (F := F) S j V n

open private parameter_mass from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInduced
open private affine_relation from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingComparison
open private tangent_normalize from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent

private lemma sheet_velocity {D A : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] (W Z : D → A) (p : D)
    (hW : ∀ y, ‖W y‖ = 1) (hZ : ContDiffAt ℂ 2 Z p) (h₁ : 1 ≤ ‖Z p‖)
    (he : ∀ᶠ y in 𝓝 p, ∃ r : ℂ, W y = r • Z y) :
    ∃ Q : D → A, ContDiffAt ℂ 2 Q p ∧ Q p = W p ∧
      (∀ᶠ y in 𝓝 p, (∃ r : ℂ, W y = r • Q y) ∧ inner ℂ (Q p) (Q y) = 1) ∧
      ∀ v, ‖fderiv ℂ Q p v‖ ≤ ‖fderiv ℂ Z p v‖ := by
  obtain ⟨Q, hQ, hQp, hloc, horth⟩ := tangent_normalize W Z p (hW p) hZ he
  refine ⟨Q, hQ, hQp, hloc, ?_⟩
  let L := innerSL ℂ (Q p)
  have hz : Z =ᶠ[𝓝 p] fun y => (L ∘ Z) y • Q y := by
    filter_upwards [he, hloc] with y hy h
    exact affine_relation L _ _ _ (hW y) h.2 h.1 hy
  have hL : 1 ≤ ‖L (Z p)‖ := by
    have h := congrArg norm hz.eq_of_nhds
    rw [norm_smul, hQp, hW, mul_one] at h
    exact h₁.trans_eq h
  have hzd := hZ.differentiableAt (by decide)
  have hd := hz.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_smul (L.differentiableAt.comp p hzd) (hQ.differentiableAt (by decide)),
    fderiv_comp p L.differentiableAt hzd, L.fderiv] at hd
  intro v
  let u := fderiv ℂ Q p v
  let z := fderiv ℂ Z p v
  have hr : z = L (Z p) • u + L z • Q p := DFunLike.congr_fun hd v
  have ho : inner ℂ (L z • Q p) (L (Z p) • u) = 0 := by
    rw [inner_smul_left, inner_smul_right, show inner ℂ (Q p) u = 0 from horth v]
    simp
  have hsq : ‖z‖ ^ 2 = ‖L z • Q p‖ ^ 2 + ‖L (Z p) • u‖ ^ 2 := by
    conv_lhs => rw [hr, add_comm]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  calc
    ‖u‖ ≤ ‖L (Z p) • u‖ := by
      rw [norm_smul]
      exact le_mul_of_one_le_left (norm_nonneg _) hL
    _ ≤ ‖z‖ := by nlinarith only [hsq, sq_nonneg ‖L z • Q p‖, norm_nonneg z]

section Sheets

open DifferentialGeometry.Tensor.Coordinates
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  {S : Type*} [TopologicalSpace S] [ChartedSpace D S] [IsManifold 𝓘(ℂ, D) ∞ S]
local notation "I₀" => 𝓘(ℝ, D)

private lemma sheet_density (g : SmoothRiemannianMetric I₀ S) (R : ℝ) :
    ∃ A : ℝ, ∀ (γ : D → S) (b : D),
      (∀ v : D, let u := mfderiv I₀ I₀ γ b v
        Real.sqrt (g.inner (γ b) u u) ≤ R * ‖v‖) →
      paramDensity g γ b ≤ A := by
  obtain ⟨L, hL⟩ := (finite_range fun i => R * ‖chartModelBasis D i‖).bddAbove
  let n := Fintype.card (Fin (Module.finrank ℝ D))
  refine ⟨Real.sqrt (Nat.factorial n • (L * L) ^ n), ?_⟩
  intro γ b hv
  have hbound (i) : let u := mfderiv I₀ I₀ γ b (chartModelBasis D i)
      Real.sqrt (g.inner (γ b) u u) ≤ L :=
    (hv _).trans (hL (mem_range_self i))
  have ha (i j) : |paramGramMatrix g γ b i j| ≤ L * L := by
    rw [paramGramMatrix_apply]
    apply (g.abs_metric_inner_le_sqrt_metric_quadratic _ _ _).trans
    exact mul_le_mul (hbound i) (hbound j) (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans (hbound i))
  apply Real.sqrt_le_sqrt
  exact (le_abs_self _).trans (Matrix.det_le (abv := AbsoluteValue.abs) ha)

private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩
private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩

variable [T2Space S] [SigmaCompactSpace S]

private lemma sheet_mass {ι : Type*} [Countable ι] (g : SmoothRiemannianMetric I₀ S)
    (C : Set D) (m : ℕ) (R : ℝ) (B W : ι → Set D) (γ : ι → D → S)
    (hc : IsCompact C) (hcnt : ∀ b, {i | b ∈ B i}.Finite ∧ {i | b ∈ B i}.ncard ≤ m)
    (hp : ∀ i, MeasurableSet (B i) ∧ B i ⊆ C ∧ IsOpen (W i) ∧ B i ⊆ W i ∧
      (∀ b ∈ W i, ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, D) ∞ (γ i) b) ∧
      ∀ b ∈ B i, ∀ v : D, let u := mfderiv I₀ I₀ (γ i) b v
        Real.sqrt (g.inner (γ i b) u u) ≤ R * ‖v‖) :
    riemannianVolumeMeasure I₀ S g (⋃ i, γ i '' B i) < ⊤ := by
  let ν := modelHaar (E := D)
  have htotal := parameter_mass ν C hc.measure_lt_top B m
    (fun i => (hp i).1) (fun i => (hp i).2.1) hcnt
  obtain ⟨A, hA⟩ := sheet_density g R
  let μ := riemannianVolumeMeasure I₀ S g
  have hl (i) : μ (γ i '' B i) ≤ ENNReal.ofReal A * ν (B i) := by
    obtain ⟨hb, _, ho, hs, hγ, hd⟩ := hp i
    have hγ' : ContMDiffOn I₀ I₀ 1 (γ i) (W i) := by
      intro b h
      have hb' : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, D) 1 (γ i) b := (hγ b h).of_le (by simp)
      apply ContMDiffAt.contMDiffWithinAt
      rw [contMDiffAt_iff] at hb' ⊢
      refine ⟨hb'.1, ?_⟩
      simpa only [mfld_simps] using hb'.2.restrict_scalars ℝ
    have harea := lintegral_image_le_lintegral_paramDensity_mul g ho hb hs hγ' (fun _ => 1)
    simp only [mul_one, setLIntegral_const, one_mul] at harea
    apply harea.trans
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hb fun b h => ENNReal.ofReal_le_ofReal (hA _ _ (hd b h))
  refine (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum hl).trans_lt ?_)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htotal

end Sheets

private lemma sheet_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : Set X) [MeasurableSpace S] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (h : ∀ x ∈ closure S, x ∉ S → ∃ U ∈ 𝓝 x, μ (Subtype.val ⁻¹' U) < ⊤) :
    IsFiniteMeasure μ := by
  have hh : μ (Subtype.val ⁻¹' closure S) < ⊤ := by
    refine (isClosed_closure (s := S)).isCompact.induction_on
      (p := fun T => μ (Subtype.val ⁻¹' T) < ⊤) (by simp) ?_ ?_ ?_
    · exact fun _ _ hst ht => (measure_mono (preimage_mono hst)).trans_lt ht
    · exact fun _ _ hs ht => (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hs, ht⟩)
    intro x hx
    by_cases hx' : x ∈ S
    · let z : S := ⟨x, hx'⟩
      obtain ⟨V, hv, hμ⟩ := μ.finiteAt_nhds z
      rw [nhds_subtype] at hv
      obtain ⟨U, hu, hs⟩ := mem_comap.mp hv
      exact ⟨U, nhdsWithin_le_nhds hu, (measure_mono hs).trans_lt hμ⟩
    obtain ⟨U, hu, ht⟩ := h x hx hx'
    exact ⟨U, nhdsWithin_le_nhds hu, ht⟩
  have he : (Subtype.val ⁻¹' closure S : Set S) = univ :=
    eq_univ_of_forall fun x => subset_closure x.property
  exact ⟨he ▸ hh⟩

/-- Estimate the actual Riemannian volume on every missing-point neighborhood. -/
theorem native_disc_marking_sheetmass : nativeDiscMarkingSheetmassContract := by
  intro F _ _ Y _ _ X _ _ _ k V hv S j n hs
  obtain ⟨A, H, K, hj, d, P, hP, hd, hb, hi, hcov⟩ := hs
  refine ⟨A, H, K, hj, d, P, hP, hd, hb, hi, ?_⟩
  intro g _ hval μ
  let N := EuclideanSpace ℂ (Fin (n + 1))
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  apply sheet_compact
  intro x hx hx'
  obtain ⟨U, t, C, m, R, hu, ht, hc, _, B, W, γ, hU, hcnt, hp⟩ := hcov x hx hx'
  let : Countable t := ht.to_subtype
  refine ⟨U, hu, (measure_mono hU).trans_lt (sheet_mass g C m R B W γ hc hcnt ?_)⟩
  intro i
  obtain ⟨hm, hs, ho, hw, hγ, hz⟩ := hp i
  rw [BorelSpace.measurable_eq (α := EuclideanSpace ℂ (Fin (n + 1)))] at hm
  refine ⟨hm, hs, ho, hw, hγ, ?_⟩
  intro b h v
  obtain ⟨Z, hZ, h₁, hR, he⟩ := hz b h
  obtain ⟨Q, hQ, hQp, hl, hvel⟩ :=
    sheet_velocity (fun y => V (j (γ i y))) Z b (fun _ => hv _) hZ h₁ he
  dsimp only
  rw [hval (γ i) b (hγ _ (hw h)) Q hQ hQp hl v, Real.sqrt_sq (norm_nonneg _)]
  exact (hvel v).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))

end DifferentialGeometry.PDE.RicciFlow
end
