/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.SlowBranch
public import GenericTypeI.Statements.Section09
public import GenericTypeI.SlowBranch.SlowReferenceClose
public import DifferentialGeometry.Geometry.Metric.Pullback.CarrierRechart
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Path.ConstantSpeed
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.SphereShortConnector
public import DifferentialGeometry.Geometry.Metric.Distance.EuclideanBall
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient

/-!
# Concrete non-vacuity witnesses for all three Section 9 cylindrical quotient charts

Constructs explicit smooth `CylQuotientChart` witnesses on `EuclideanSpace ℝ (Fin 3)`-modeled
three-manifolds for all three cases of `CylinderQuotient`:
1. `.product` on `S² × ℝ` (`CylCarrier`);
2. `.untwisted` on `(S² × ℝ) / ((p, x) ~ (-p, x)) ≅ ℝP² × ℝ` (`RP2Carrier`);
3. `.reflected` on `(S² × ℝ) / ((p, x) ~ (-p, -x))` (`DiagCarrier`).

In both degree-two cases, the central-slice antipodal points `(p, 0)` and `(-p, 0)` lie in the
open source `Set.univ` and map to the same point without contradiction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace GenericTypeI

namespace Sec09QuotientWitness

/-- The standard 3D Euclidean model with corners. -/
abbrev I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- The product cylinder `S² × ℝ`, recharted to the `EuclideanSpace ℝ (Fin 3)` model. -/
abbrev CylCarrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart
    (Homeomorph.refl Cyl) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- Smooth diffeomorphism `S² × ℝ ≃ₘ CylCarrier`. -/
noncomputable def cylCarrierDiffeomorph : Cyl ≃ₘ⟮CylModel, I3⟯ CylCarrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart.diffeomorph
    (Homeomorph.refl Cyl) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- Concrete `CylQuotientChart` witness for `CylinderQuotient.product`. -/
noncomputable def productChartWitness : CylQuotientChart CylCarrier .product where
  toFun := cylCarrierDiffeomorph
  source := Set.univ
  open_source := isOpen_univ
  source_invariant := fun _ _ => trivial
  localDiffeo := fun z _ => cylCarrierDiffeomorph.isLocalDiffeomorph z
  fiber_eq := fun z₁ _ z₂ _ => by
    constructor
    · intro h
      exact Or.inl (cylCarrierDiffeomorph.injective h)
    · rintro (rfl | rfl) <;> rfl

/-- The untwisted quotient `(S² × ℝ) / ((p, x) ~ (-p, x))`, recharted to `E3`. -/
abbrev RP2Carrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart
    (Homeomorph.refl CylinderAntipodalQuotient) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- Smooth diffeomorphism `CylinderAntipodalQuotient ≃ₘ RP2Carrier`. -/
noncomputable def rp2CarrierDiffeomorph :
    CylinderAntipodalQuotient ≃ₘ⟮CylModel, I3⟯ RP2Carrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart.diffeomorph
    (Homeomorph.refl CylinderAntipodalQuotient) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- Concrete `CylQuotientChart` witness for `CylinderQuotient.untwisted` (`ℝP² × ℝ`). -/
noncomputable def untwistedChartWitness : CylQuotientChart RP2Carrier .untwisted where
  toFun := rp2CarrierDiffeomorph ∘ cylinderAntipodalQuotientMap
  source := Set.univ
  open_source := isOpen_univ
  source_invariant := fun _ _ => trivial
  localDiffeo := fun z _ =>
    DifferentialGeometry.isLocalDiffeomorph_comp
      rp2CarrierDiffeomorph.isLocalDiffeomorph
      cylinderAntipodalQuotientMap_isLocalDiffeomorph z
  fiber_eq := fun z₁ _ z₂ _ => by
    constructor
    · intro h
      have hq := rp2CarrierDiffeomorph.injective h
      rcases cylinderAntipodalQuotientMap_eq_iff.mp hq with h' | h'
      · exact Or.inl h'
      · right
        simpa [cylinderAntipodalDiffeomorph_apply, cylinderAntipodal, CylinderQuotient.act] using h'
    · rintro (rfl | h)
      · rfl
      · apply congrArg rp2CarrierDiffeomorph
        apply cylinderAntipodalQuotientMap_eq_iff.mpr
        right
        simpa [cylinderAntipodalDiffeomorph_apply, cylinderAntipodal, CylinderQuotient.act] using h

/-- In the untwisted witness, `(p, 0)` and `(-p, 0)` are distinct points in `source` with equal
image. -/
theorem untwistedChartWitness_central_antipodal
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (-p, (0 : ℝ)) ∈ untwistedChartWitness.source ∧
    (p, (0 : ℝ)) ∈ untwistedChartWitness.source ∧
    (-p, (0 : ℝ)) ≠ (p, (0 : ℝ)) ∧
    untwistedChartWitness (-p, (0 : ℝ)) = untwistedChartWitness (p, (0 : ℝ)) := by
  refine ⟨trivial, trivial, ?_, untwistedChartWitness.equivariant (z := (p, 0)) trivial⟩
  intro h
  have hp : (-p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = p := congrArg Prod.fst h
  have hval : -(p : EuclideanSpace ℝ (Fin 3)) = (p : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val hp
  have hp0 : (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h2 : (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]
      calc (p : EuclideanSpace ℝ (Fin 3)) + (p : EuclideanSpace ℝ (Fin 3))
          = (p : EuclideanSpace ℝ (Fin 3)) + -(p : EuclideanSpace ℝ (Fin 3)) := by rw [hval]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  rw [hp0, norm_zero] at hnorm
  norm_num at hnorm

/-- The reflected/diagonal quotient `(S² × ℝ) / ((p, x) ~ (-p, -x))`, recharted to `E3`. -/
abbrev DiagCarrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart
    (Homeomorph.refl CylinderDiagonalQuotient) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- Smooth diffeomorphism `CylinderDiagonalQuotient ≃ₘ DiagCarrier`. -/
noncomputable def diagCarrierDiffeomorph :
    CylinderDiagonalQuotient ≃ₘ⟮CylModel, I3⟯ DiagCarrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart.diffeomorph
    (Homeomorph.refl CylinderDiagonalQuotient) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- Concrete `CylQuotientChart` witness for `CylinderQuotient.reflected`. -/
noncomputable def reflectedChartWitness : CylQuotientChart DiagCarrier .reflected where
  toFun := diagCarrierDiffeomorph ∘ cylinderDiagonalQuotientMap
  source := Set.univ
  open_source := isOpen_univ
  source_invariant := fun _ _ => trivial
  localDiffeo := fun z _ =>
    DifferentialGeometry.isLocalDiffeomorph_comp
      diagCarrierDiffeomorph.isLocalDiffeomorph
      cylinderDiagonalQuotientMap_isLocalDiffeomorph z
  fiber_eq := fun z₁ _ z₂ _ => by
    constructor
    · intro h
      have hq := diagCarrierDiffeomorph.injective h
      rcases cylinderDiagonalQuotientMap_eq_iff.mp hq with h' | h'
      · exact Or.inl h'
      · right
        simpa [cylinderDiagonalDiffeomorph_apply, cylinderDiagonal, CylinderQuotient.act] using h'
    · rintro (rfl | h)
      · rfl
      · apply congrArg diagCarrierDiffeomorph
        apply cylinderDiagonalQuotientMap_eq_iff.mpr
        right
        simpa [cylinderDiagonalDiffeomorph_apply, cylinderDiagonal, CylinderQuotient.act] using h

/-- In the reflected witness, `(p, 0)` and `(-p, 0)` are distinct points in `source` with equal
image. -/
theorem reflectedChartWitness_central_antipodal
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (-p, (0 : ℝ)) ∈ reflectedChartWitness.source ∧
    (p, (0 : ℝ)) ∈ reflectedChartWitness.source ∧
    (-p, (0 : ℝ)) ≠ (p, (0 : ℝ)) ∧
    reflectedChartWitness (-p, (0 : ℝ)) = reflectedChartWitness (p, (0 : ℝ)) := by
  have heq : reflectedChartWitness (-p, (0 : ℝ)) = reflectedChartWitness (p, (0 : ℝ)) := by
    have hact : CylinderQuotient.reflected.act (p, (0 : ℝ)) = (-p, (0 : ℝ)) := by
      simp [CylinderQuotient.act]
    rw [← hact]
    exact reflectedChartWitness.equivariant (z := (p, 0)) trivial
  exact ⟨trivial, trivial, (untwistedChartWitness_central_antipodal p).2.2.1, heq⟩

/-! ### Regression tests for Section 9 relative/block norms and first-restart prefix usability -/

/-- The spherical perturbation `h = λ g_S` on `Cyl = S² × ℝ`. -/
noncomputable def sphericalPerturb (lam : ℝ) (w : Cyl) :
    TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ :=
  lam •
    ((sphereGS w.1).bilinearComp
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) w.1) ℝ)
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) w.1) ℝ))

/-- Regression test for relative `C⁰` norm as `λ → 0`: at `x = 0`, the spherical perturbation
`λ g_S` has intrinsic squared `g_*`-norm `2 / (1 - 2a)²` (hence `|λ g_S|_{g_*} ≥ √2 > 1`),
uniformly bounded away from `0` independent of `λ ∈ (0, 1]`. -/
theorem sphericalPerturb_relMetricNormSq_eq (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    relMetricNormSq (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1)
      (p, (0 : ℝ)) (sphericalPerturb lam (p, (0 : ℝ))) = 2 / (1 - 2 * a) ^ 2 := by
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B := slowCylFrame a lam ha ha' hlam hlam1 (p, (0 : ℝ))
  have hON := slowCylFrame_orthonormal a lam ha ha' hlam hlam1 (p, (0 : ℝ))
  have hU0 : slowReferenceU a lam 0 = (1 - 2 * a) * lam := by
    simp [slowReferenceU]
  have h12a : 0 < 1 - 2 * a := by linarith
  have heq_t : slowBilinToTensor02 (p, (0 : ℝ)) (sphericalPerturb lam (p, (0 : ℝ))) =
      bilinToTensor02 (I := CylModel) (p, (0 : ℝ)) (sphericalPerturb lam (p, (0 : ℝ))) := by
    apply Tensor0SBundle.tensor0SSpace_ext 2 (p, (0 : ℝ))
    intro v
    rw [slowBilinToTensor02_apply, bilinToTensor02_apply]
  unfold relMetricNormSq
  rw [heq_t]
  change sym02TensorNormSq (I := CylModel) G (p, (0 : ℝ)) (sphericalPerturb lam (p, (0 : ℝ))) = _
  rw [sym02TensorNormSq_eq_sum_orthonormal (I := CylModel) G (p, (0 : ℝ)) B hON]
  have heval : ∀ i j : Fin 3,
      sphericalPerturb lam (p, (0 : ℝ)) (B i) (B j) =
        if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then (1 - 2 * a)⁻¹ else 0 := by
    intro i j
    have h1 := slowSphTensor_slowCylFrame a lam ha ha' hlam hlam1 (p, (0 : ℝ)) i j
    rw [slowSphTensor_apply, hU0] at h1
    change lam * sphereGS p (B i).1 (B j).1 = _
    split_ifs with h
    · simp only [h, ↓reduceIte] at h1
      have hmul : (1 - 2 * a) * (lam * sphereGS p (B i).1 (B j).1) = 1 := by
        simpa [mul_assoc] using h1
      have hdiv := congrArg (fun z : ℝ => (1 - 2 * a)⁻¹ * z) hmul
      simpa [inv_mul_cancel_left₀ h12a.ne'] using hdiv
    · simp only [h, ↓reduceIte] at h1
      have hmul : ((1 - 2 * a) * lam) * sphereGS p (B i).1 (B j).1 = 0 := h1
      have hs0 : sphereGS p (B i).1 (B j).1 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (mul_pos h12a hlam).ne'
      simp [hs0]
  simp only [Fin.sum_univ_three, heval, Fin.isValue, Fin.reduceEq, true_and, false_and,
    true_or, false_or, or_self, ↓reduceIte]
  field_simp [h12a.ne']
  ring

/-- Regression test for block-unit rescaling as `λ → 0`: in units `r = √λ`, the spherical
perturbation `λ g_S` rescales identically to `g_S` independent of `λ > 0`. -/
theorem sphericalPerturb_blockRescaled_eq (lam : ℝ) (hlam : 0 < lam) (y : Cyl) :
    blockRescaledTensor (Real.sqrt lam) (sphericalPerturb lam) y =
      (sphereGS y.1).bilinearComp
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y.1) ℝ)
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y.1) ℝ) := by
  ext v w
  let v1 := ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y.1) ℝ v
  let w1 := ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y.1) ℝ w
  have hlhs : blockRescaledTensor (Real.sqrt lam) (sphericalPerturb lam) y v w =
      (Real.sqrt lam ^ 2)⁻¹ * (lam * sphereGS y.1 v1 w1) := rfl
  have hrhs : ((sphereGS y.1).bilinearComp
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y.1) ℝ)
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y.1) ℝ)) v w = sphereGS y.1 v1 w1 := rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  rw [Real.sq_sqrt hlam.le, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

/-- Consequently, for any `η < 1` and any `λ ∈ (0, 1]`, a pullback metric differing from `g_*`
by `λ g_S` at `(p, 0)` fails BOTH `MetricRelC0CloseToReference` and
`MetricBlockCkCloseToReference` (for every derivative order `m`). -/
theorem sphericalPerturb_not_close_as_lam_decreases
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold I3 ∞ M]
    {quot : CylinderQuotient}
    (g : SmoothRiemannianMetric I3 M) (Φ : CylQuotientChart M quot)
    (a lam η : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : η < 1) (m : ℕ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hdiff : pullbackCoeff (g := g) (Φ : Cyl → M) (p, (0 : ℝ)) -
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1).inner (p, (0 : ℝ)) =
      sphericalPerturb lam (p, (0 : ℝ))) :
    ¬ MetricRelC0CloseToReference g Φ
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) {(p, (0 : ℝ))} η ∧
    ¬ MetricBlockCkCloseToReference g Φ
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1)
        (Real.sqrt lam) m {(p, (0 : ℝ))} η := by
  have hnot : ¬ MetricRelC0CloseToReference g Φ
      (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) {(p, (0 : ℝ))} η := by
    intro hclose
    have hpt := hclose.2 (p, (0 : ℝ)) rfl
    rw [hdiff, sphericalPerturb_relMetricNormSq_eq a lam ha ha' hlam hlam1 p] at hpt
    have h12a : 0 < 1 - 2 * a := by linarith
    have hgt1 : (1 : ℝ) < 2 / (1 - 2 * a) ^ 2 := by
      rw [one_lt_div (sq_pos_of_pos h12a)]
      nlinarith
    have hsqrt : (1 : ℝ) < Real.sqrt (2 / (1 - 2 * a) ^ 2) := by
      simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hgt1
    linarith
  exact ⟨hnot, fun h => hnot h.1⟩

/-- Regression test exercising `LemSlowOneBlockStatement` DIRECTLY at the first restart
`k = 1 < nbl`: given ONLY `hone : LemSlowOneBlockStatement`, `hacc : LemSlowAccumulatedStatement`,
and the initial threshold `InitialC16Threshold` for `Φ₀`, we invoke `hone` at `j = 0` to obtain
the block-1 comparison map `Φ₁` (which agrees with `Φ₀` on `{|z.2| < R 0}`) and pass that exact
`Φ₁` directly into `hacc` at `k = 1 < nbl` (`2 ≤ nbl`) without constructing or assuming any second
block map. -/
theorem lemSlowAccumulated_first_restart_from_oneBlock
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold I3 ∞ M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold I3 M]
    (hone : LemSlowOneBlockStatement (M := M))
    (hacc : LemSlowAccumulatedStatement (M := M))
    (g0 : SmoothRiemannianMetric I3 M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ)
    (Czeta C20 B₀ d qm qp p C₁ : ℝ)
    (hCz : 0 < Czeta) (hC20 : 0 < C20) (hB0 : 0 ≤ B₀) (hd : 0 < d)
    (hqm : 0 < qm) (hqq : qm ≤ qp) (hqp : qp < 1) (hp : 0 < p) :
    ∃ (σ C η0 ε0 δratio tstar : ℝ),
      0 < σ ∧ σ / p < 1 ∧ 0 < C ∧ 0 < η0 ∧ 0 < ε0 ∧ 0 < δratio ∧ tstar < T ∧
      ∀ (t0 a ε q : ℝ) (nbl : ℕ) (lam l R t : ℕ → ℝ)
        (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
        (quot : CylinderQuotient) (Φ₀ : CylQuotientChart M quot),
        2 ≤ nbl → tstar ≤ t0 → 0 < ε → ε < ε0 → 0 < R 0 → R 0 < l 0 →
        HasStandingSlowInitialSlice F t0 a ε Czeta C20 B₀ δratio Φ₀ →
        IsSlowBlockSchedule a ε qm qp q B₀ d nbl lam l R t →
        (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ (p_cyl : Cyl) (v w : TangentSpace CylModel p_cyl),
          (gstar s).inner p_cyl v w = slowReferenceCoeff a (1 - s) p_cyl v w) →
        InitialC16Threshold (sliceRescaledMetric F t0 (t 0)) Φ₀ (gstar (t 0))
          (lam 0) (l 0) η0 →
        ∃ Φ₁ : ℝ → CylQuotientChart M quot,
          (∀ z : Cyl, |z.2| < R 0 → Φ₁ (t 0) z = Φ₀ z) ∧
          ∀ t' : ℝ, t' ∈ Set.Icc (t 0) (t 1) →
            MetricRelC0CloseToReference (sliceRescaledMetric F t0 t')
              (Φ₁ t') (gstar t')
              {w : Cyl | |w.2| ≤ l 1 + C₁ * Real.sqrt (lam 0)}
              (C * ε ^ (σ / p)) := by
  obtain ⟨σ, C, η, ε_acc, δ_acc, t_acc, hσ, hσp, hC, hη, hε_acc, hδ_acc, ht_acc, hmain⟩ :=
    hacc g0 T F K Czeta C20 B₀ d qm qp p C₁ hCz hC20 hB0 hd hqm hqq hqp hp
  obtain ⟨η0, ε_one, δ_one, t_one, hη0, hε_one, hδ_one, ht_one, hblock⟩ :=
    hone g0 T F K B₀ d qm qp η hB0 hd hqm hqq hqp hη
  refine ⟨σ, C, η0, min ε_acc ε_one, min δ_acc δ_one, max t_acc t_one,
    hσ, hσp, hC, hη0, lt_min hε_acc hε_one, lt_min hδ_acc hδ_one, max_lt ht_acc ht_one, ?_⟩
  intro t0 a ε q nbl lam l R t gstar quot Φ₀ hnbl ht0 hε hε' hR0 hR0l0
    hslice hsched hgstar hinit16
  have ht0_acc : t_acc ≤ t0 := le_trans (le_max_left _ _) ht0
  have ht0_one : t_one ≤ t0 := le_trans (le_max_right _ _) ht0
  have hε_acc' : ε < ε_acc := lt_of_lt_of_le hε' (min_le_left _ _)
  have hε_one' : ε < ε_one := lt_of_lt_of_le hε' (min_le_right _ _)
  have hratio_one : |a / ε - 1 / 4| ≤ δ_one :=
    le_trans hslice.2.2.2.2.2.2.2.2.2.1 (min_le_right _ _)
  have hslice_acc : HasStandingSlowInitialSlice F t0 a ε Czeta C20 B₀ δ_acc Φ₀ := by
    refine ⟨hslice.1, hslice.2.1, hslice.2.2.1, hslice.2.2.2.1, hslice.2.2.2.2.1,
      hslice.2.2.2.2.2.1, hslice.2.2.2.2.2.2.1, hslice.2.2.2.2.2.2.2.1, hδ_acc,
      le_trans hslice.2.2.2.2.2.2.2.2.2.1 (min_le_left _ _), hslice.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨Φ₁, hΦ₁_close, hΦ₁_hmhf, hΦ₁_init⟩ :=
    hblock t0 a ε q nbl 0 lam l R t gstar quot Φ₀ hslice.1 ht0_one hε hε_one' hratio_one
      hsched (by omega) hR0 hR0l0 hgstar hinit16
  have hlam0 : lam 0 = 1 := by rw [hsched.2.2.2.2.2.2.2.2.2.2.2.1 0, pow_zero]
  have hlam1 : lam 1 = q := by rw [hsched.2.2.2.2.2.2.2.2.2.2.2.1 1, pow_one]
  have ht0_eq : t 0 = 0 := by rw [hsched.2.2.2.2.2.2.2.2.2.2.2.2.1 0, hlam0, sub_self]
  have ht1_eq : (1 - q) * lam 0 = t 1 := by
    rw [hsched.2.2.2.2.2.2.2.2.2.2.2.2.1 1, hlam0, hlam1, mul_one]
  have hΦ₁_init' : ∀ z : Cyl, |z.2| < R 0 → Φ₁ (t 0) z = Φ₀ z := by
    simpa only [ht0_eq] using hΦ₁_init
  have hΦ₁_hmhf' : IsQuotientHarmonicMapHeatFlowOn
      (fun s : ℝ => sliceRescaledMetric F t0 s) gstar Φ₁
      (Set.Icc (t 0) (t 1)) {w : Cyl | |w.2| < R 0} := by
    simpa only [ht0_eq, zero_add, ht1_eq] using hΦ₁_hmhf
  have hΦ₁_close' : ∀ t' : ℝ, t' ∈ Set.Icc (t 0) (t 1) →
      MetricRelC0CloseToReference (sliceRescaledMetric F t0 t') (Φ₁ t') (gstar t')
        {w : Cyl | |w.2| < R 0} η := by
    simpa only [ht0_eq, zero_add, ht1_eq] using hΦ₁_close
  refine ⟨Φ₁, hΦ₁_init', ?_⟩
  exact hmain t0 a ε q nbl lam l R t gstar quot Φ₀ ht0_acc hε hε_acc' hslice_acc hsched hgstar
    1 le_rfl (by omega) (fun _ => Φ₁) hΦ₁_init'
    (fun j hj1 hjlt => by omega)
    (fun j hj1 hjle => by
      have hj : j = 1 := by omega
      subst hj
      exact hΦ₁_hmhf')
    (fun j hj1 hjle => by
      have hj : j = 1 := by omega
      subst hj
      exact hΦ₁_close')

open scoped Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Non-vacuity regression for the repaired `IsSpatialDeltaNeckMetric`: on the exact product
cylinder `(Cyl, ρ² (dx² + 2 g_{S²}))` with the identity chart `PartialDiffeomorph.refl` and neck
half-length `L = 60 > 50`, every central point `p = (y, 0)` is a centered spatial `δ`-neck of
scale `ρ` for every `δ > 0` and `ρ > 0` (the central sphere has diameter `≤ π √2 ρ < 6 ρ`, every
point of `B(p, 50 ρ)` satisfies `|x| < 50 ≤ 60`, and the scalar-normalized `C⁴` error vanishes
identically). -/
theorem exactCylinder_isSpatialDeltaNeckMetric (p : Cyl) (hp : p.2 = 0)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    let g_cyl : SmoothRiemannianMetric CylModel Cyl :=
      DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    let gρ : SmoothRiemannianMetric CylModel Cyl :=
      scaleMetric (ρ ^ 2) (sq_pos_of_pos hρ) g_cyl
    IsSpatialDeltaNeckMetric gρ p δ ρ := by
  intro g_cyl gρ
  refine ⟨hδ, hρ, 60, PartialDiffeomorph.refl (I := CylModel) Cyl, p, by norm_num, hp, rfl,
    fun _ _ => Set.mem_univ _, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw0, rfl⟩
    rw [inducedMetricSpace_ball gρ p (6 * ρ)]
    change riemannianEDistOf gρ p w < ENNReal.ofReal (6 * ρ)
    rw [DifferentialGeometry.edistOf_scale (ρ ^ 2) (sq_pos_of_pos hρ) g_cyl p w,
      Real.sqrt_sq hρ.le, mul_comm (6 : ℝ) ρ, ENNReal.ofReal_mul hρ.le]
    have hρ_ne0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
    have hρ_top : ENNReal.ofReal ρ ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_lt_mul_iff_right hρ_ne0 hρ_top]
    obtain ⟨Ls, γ, hLs, hγ_smooth, hγ0, hγ1, hγ_speed⟩ :=
      DifferentialGeometry.Geometry.Metric.sphere2_exists_short_constant_speed_curve p.1 w.1
    let η : ℝ → Cyl := fun t => (γ t, (0 : ℝ))
    have hη_smooth : ContMDiff 𝓘(ℝ, ℝ) CylModel 1 η :=
      (hγ_smooth.of_le (by simp)).prodMk contMDiff_const
    let : Bundle.RiemannianBundle (fun x : Cyl => TangentSpace CylModel x) :=
      ⟨g_cyl.toRiemannianMetric⟩
    have hη_speed : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)‖ₑ = ENNReal.ofReal (Real.sqrt 2 * Ls) := by
      intro t _
      have hv1 : (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)).1 =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) := by
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := CylModel) (I'' := 𝓡 2)
          t mdifferentiableAt_fst (hη_smooth.mdifferentiable (by simp) t)
        have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) =
            mfderiv CylModel (𝓡 2) Prod.fst (η t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)) :=
          congrArg (fun L => L (1 : ℝ)) hcomp
        rw [mfderiv_fst] at h1
        exact h1.symm
      have hv2 : (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)).2 = 0 := by
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := CylModel) (I'' := 𝓘(ℝ, ℝ))
          t mdifferentiableAt_snd (hη_smooth.mdifferentiable (by simp) t)
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) t (1 : ℝ) =
            mfderiv CylModel 𝓘(ℝ, ℝ) Prod.snd (η t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)) :=
          congrArg (fun L => L (1 : ℝ)) hcomp
        rw [mfderiv_snd, mfderiv_const] at h1
        exact h1.symm
      have hinner : g_cyl.inner (η t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)) = (Real.sqrt 2 * Ls) ^ 2 := by
        have hstep := DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (η t)
          (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ))
        have hrm := DifferentialGeometry.Geometry.roundMetric_inner (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))
        have h0 : g_cyl.inner (η t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)) = 2 * Ls ^ 2 := by
          have h1 : g_cyl.inner (η t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)) =
              2 * inner ℝ (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)))
                (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) + 0 * 0 := by
            have hstep' : g_cyl.inner (η t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)) =
                2 * inner ℝ (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)).1)
                  (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)).1) +
                (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)).2 *
                  (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ)).2 := hstep
            rw [hv1, hv2] at hstep'
            exact hstep'
          have h2 : roundMetric.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) = Ls ^ 2 := hγ_speed t
          have h3 : inner ℝ (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)))
              (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) = Ls ^ 2 := hrm.symm.trans h2
          calc g_cyl.inner (η t) (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) CylModel η t (1 : ℝ))
              = 2 * inner ℝ (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)))
                  (dIncl (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) + 0 * 0 := h1
            _ = 2 * Ls ^ 2 + 0 * 0 := congrArg (fun a : ℝ => 2 * a + 0 * 0) h3
            _ = 2 * Ls ^ 2 := by ring
        rw [h0, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hnn : 0 ≤ Real.sqrt 2 * Ls := mul_nonneg (Real.sqrt_nonneg _) hLs.1
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      change ENNReal.ofReal (Real.sqrt (g_cyl.inner (η t) _ _)) = _
      rw [hinner, Real.sqrt_sq hnn]
    have hlen :=
      DifferentialGeometry.Geometry.Metric.pathELength_eq_of_const_speed
        (mul_nonneg (Real.sqrt_nonneg _) hLs.1) hη_speed
    have hη0 : η 0 = p := Prod.ext hγ0 hp.symm
    have hη1 : η 1 = w := Prod.ext hγ1 hw0.symm
    have hed : riemannianEDistOf g_cyl p w ≤ ENNReal.ofReal (Real.sqrt 2 * Ls) := by
      change Manifold.riemannianEDist CylModel p w ≤ ENNReal.ofReal (Real.sqrt 2 * Ls)
      have h := Manifold.riemannianEDist_le_pathELength hη_smooth.contMDiffOn hη0 hη1 zero_le_one
      simpa only [sub_zero, mul_one] using h.trans_eq hlen
    have hlt_real : Real.sqrt 2 * Ls < 6 := by
      have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [hLs.1, hLs.2, Real.sqrt_nonneg 2]
    exact lt_of_le_of_lt hed (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hlt_real)
  · intro w hw
    refine ⟨w, ?_, rfl⟩
    rw [inducedMetricSpace_ball gρ p (50 * ρ)] at hw
    change riemannianEDistOf gρ p w < ENNReal.ofReal (50 * ρ) at hw
    rw [DifferentialGeometry.edistOf_scale (ρ ^ 2) (sq_pos_of_pos hρ) g_cyl p w,
      Real.sqrt_sq hρ.le, mul_comm (50 : ℝ) ρ, ENNReal.ofReal_mul hρ.le] at hw
    have hρ_ne0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
    have hρ_top : ENNReal.ofReal ρ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hlt50 : riemannianEDistOf g_cyl p w < ENNReal.ofReal 50 :=
      (ENNReal.mul_lt_mul_iff_right hρ_ne0 hρ_top).mp hw
    have hsnd : edist p.2 w.2 ≤ riemannianEDistOf g_cyl p w :=
      DifferentialGeometry.Geometry.Metric.edist_snd_le_riemannianEDist_cylinderMetric _ p w
    have hlt_snd : edist p.2 w.2 < ENNReal.ofReal 50 := lt_of_le_of_lt hsnd hlt50
    rw [edist_lt_ofReal, Real.dist_eq, hp, zero_sub, abs_neg] at hlt_snd
    exact le_trans hlt_snd.le (by norm_num)
  · have hzero : (fun w : Cyl =>
        (ρ ^ 2)⁻¹ • pullbackCoeff (g := gρ)
            (PartialDiffeomorph.refl (I := CylModel) Cyl : Cyl → Cyl) w -
          slowModelCoeff 0 1 (by norm_num : (0 : ℝ) < 1) w) =
        (0 : (w : Cyl) → TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ) := by
      funext w
      ext v u
      have hρ2 : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
      have hmf : mfderiv CylModel CylModel
          (PartialDiffeomorph.refl (I := CylModel) Cyl : Cyl → Cyl) w =
          ContinuousLinearMap.id ℝ (TangentSpace CylModel w) := by
        change mfderiv CylModel CylModel (fun z : Cyl => z) w = _
        exact mfderiv_id
      change (ρ ^ 2)⁻¹ * gρ.inner w
          (mfderiv CylModel CylModel
            (PartialDiffeomorph.refl (I := CylModel) Cyl : Cyl → Cyl) w v)
          (mfderiv CylModel CylModel
            (PartialDiffeomorph.refl (I := CylModel) Cyl : Cyl → Cyl) w u) -
        slowModelCoeff 0 1 (by norm_num) w v u = 0
      rw [hmf]
      have hinner : gρ.inner w v u = ρ ^ 2 * slowModelCoeff 0 1 (by norm_num) w v u := by
        have hsp : sphereGS w.1 v.1 u.1 =
            2 * inner ℝ (dIncl w.1 v.1) (dIncl w.1 u.1) := by
          have h1 := sphereGS_apply w.1 v.1 u.1
          have h2 := DifferentialGeometry.Geometry.roundMetric_inner w.1 v.1 u.1
          linarith
        have hsm : slowModelCoeff 0 1 (by norm_num) w v u =
            2 * inner ℝ (dIncl w.1 v.1) (dIncl w.1 u.1) + v.2 * u.2 := by
          have h0 : slowModelCoeff 0 1 (by norm_num) w v u =
              (1 + 0 * (w.2 ^ 2 - 2) * axialCutoff 1 (by norm_num) w.2) *
                sphereGS w.1 v.1 u.1 + v.2 * u.2 := rfl
          linarith
        change (scaleMetric (ρ ^ 2) (sq_pos_of_pos hρ) g_cyl).inner w v u = _
        rw [scaleMetric_inner,
          DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner, hsm]
      change (ρ ^ 2)⁻¹ * gρ.inner w v u - slowModelCoeff 0 1 (by norm_num) w v u = 0
      rw [hinner, inv_mul_cancel_left₀ hρ2, sub_self]
    rw [hzero]
    have hck0 : coeffCkNorm 4
        (0 : (w : Cyl) → TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ)
        {w : Cyl | |w.2| ≤ 60} = 0 := by
      have hiter : ∀ z i j k u,
          iteratedFDeriv ℝ k
            (coeffChartFun
              (0 : (w : Cyl) → TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ)
              z i j) u = 0 := by
        intro z i j k u
        have hfun : coeffChartFun
            (0 : (w : Cyl) → TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ)
            z i j = fun _ => (0 : ℝ) := funext fun _ => rfl
        rw [hfun, iteratedFDeriv_fun_zero]
        rfl
      unfold coeffCkNorm ckNormOnChart
      simp [hiter]
    rw [hck0]
    exact zero_le

/-! ## Escape-distance regressions for `rayLength` / `properEscapeDistance` -/

private lemma fin_sum_sub_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc) =
        g (Fin.last m).castSucc - g 0 := by
      have h1 := ih (fun i => g i.castSucc)
      have h2 : ∀ i : Fin m, g i.castSucc.succ = g i.succ.castSucc := fun i => by
        rw [Fin.castSucc_succ]
      simp_rw [h2]
      exact h1
    rw [hstep]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast]
    ring

/-- Regression 3a: in Euclidean three-space `(ℝ³, euclideanMetric)`, every continuous escaping
ray starting at the origin has infinite total length on `[0, ∞)`, so
`properEscapeDistance euclideanMetric 0 = ⊤`. -/
theorem properEscapeDistance_euclidean_eq_top :
    properEscapeDistance (I := I3) (U := EuclideanSpace ℝ (Fin 3))
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) 0 = ⊤ := by
  unfold properEscapeDistance
  rw [iInf_eq_top]
  rintro ⟨L, γ, hγ_cont, hγ0, hγ_esc, hlen⟩
  by_contra hne
  have hL : ENNReal.ofReal L.toReal = L := ENNReal.ofReal_toReal hne
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (L.toReal + 1)) :=
    isCompact_closedBall 0 (L.toReal + 1)
  have hmem : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (L.toReal + 1))ᶜ ∈
      Filter.cocompact (EuclideanSpace ℝ (Fin 3)) :=
    hcomp.compl_mem_cocompact
  have hev := hγ_esc.eventually hmem
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  let T : ℝ := max 0 T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  have hT_out : γ T ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (L.toReal + 1) :=
    hT₀ T (le_max_right 0 T₀)
  rw [Metric.mem_closedBall, not_le] at hT_out
  let a : Fin 2 → ℝ := ![0, T]
  have ha_mono : Monotone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a, hT_nonneg] at hij ⊢
  have ha0 : a 0 = 0 := rfl
  have hstep : riemannianEDistOf (I := I3) (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
      (γ 0) (γ T) ≤ rayLength (I := I3) (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ := by
    unfold rayLength
    refine le_trans ?_ (le_iSup (fun n : ℕ =>
      ⨆ (a : Fin (n + 1) → ℝ) (_ : Monotone a ∧ a 0 = 0),
        ∑ i : Fin n, riemannianEDistOf (I := I3)
          (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
          (γ (a i.castSucc)) (γ (a i.succ))) 1)
    refine le_trans ?_ (le_iSup (fun a : Fin 2 → ℝ =>
      ⨆ (_ : Monotone a ∧ a 0 = 0),
        ∑ i : Fin 1, riemannianEDistOf (I := I3)
          (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
          (γ (a i.castSucc)) (γ (a i.succ))) a)
    refine le_trans ?_ (le_iSup (fun _ : Monotone a ∧ a 0 = 0 =>
      ∑ i : Fin 1, riemannianEDistOf (I := I3)
        (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (γ (a i.castSucc)) (γ (a i.succ))) ⟨ha_mono, ha0⟩)
    simp [a]
  have hdist_le : edist (0 : EuclideanSpace ℝ (Fin 3)) (γ T) ≤ L := by
    rw [← hγ0, ← DifferentialGeometry.riemannianEDistOf_euclideanMetric]
    exact hstep.trans hlen
  have hlt : L < edist (0 : EuclideanSpace ℝ (Fin 3)) (γ T) := by
    rw [← hL, edist_dist, dist_comm]
    have hpos : 0 < dist (γ T) 0 := lt_of_le_of_lt (by linarith [ENNReal.toReal_nonneg (a := L)])
      hT_out
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  exact not_lt_of_ge hdist_le hlt

/-- The open unit ball in `ℝ³` as a smooth open submanifold. -/
abbrev UnitOpenBall3 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The origin in the open unit ball `UnitOpenBall3`. -/
def unitBallOrigin : UnitOpenBall3 :=
  ⟨0, by simp [UnitOpenBall3]⟩

lemma unitBall_val_smooth :
    ContMDiff I3 I3 ∞ (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) :=
  contMDiff_subtype_val

lemma unitBall_val_immersion (p : UnitOpenBall3) :
    Function.Injective
      (mfderiv I3 I3 (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) p) := by
  classical
  let inv : EuclideanSpace ℝ (Fin 3) → UnitOpenBall3 := fun x =>
    if h : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then ⟨x, h⟩ else unitBallOrigin
  have hcomp_id : inv ∘ (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) = id := by
    funext q
    apply Subtype.ext
    change (if h : q.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then
      (⟨q.1, h⟩ : UnitOpenBall3) else unitBallOrigin).1 = q.1
    split_ifs with h
    · rfl
    · exact absurd q.2 h
  have hval_inv : (Subtype.val ∘ inv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᶠ[
      𝓝 p.1] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds p.2] with x hx
    change (if h : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then
      (⟨x, h⟩ : UnitOpenBall3) else unitBallOrigin).1 = x
    split_ifs
    rfl
  have hinv_smooth : ContMDiffAt I3 I3 ∞ inv p.1 := by
    rw [← ContMDiffAt.subtypeVal_comp_iff UnitOpenBall3]
    exact contMDiffAt_id.congr_of_eventuallyEq hval_inv
  have hchain := mfderiv_comp (I := I3) (I' := I3) (I'' := I3) p
    (hinv_smooth.mdifferentiableAt (by simp))
    (unitBall_val_smooth.mdifferentiable (by simp) p)
  rw [hcomp_id, mfderiv_id] at hchain
  intro v w hvw
  have hv : v = (mfderiv I3 I3 inv p.1)
      ((mfderiv I3 I3 (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) p) v) :=
    congrArg (fun L => L v) hchain
  have hw : w = (mfderiv I3 I3 inv p.1)
      ((mfderiv I3 I3 (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) p) w) :=
    congrArg (fun L => L w) hchain
  exact hv.trans ((congrArg (mfderiv I3 I3 inv p.1) hvw).trans hw.symm)

/-- The restricted Euclidean metric on the open unit ball `UnitOpenBall3`. -/
noncomputable def unitBallEuclideanMetric : SmoothRiemannianMetric I3 UnitOpenBall3 :=
  Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞)
    (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
    (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3))
    unitBall_val_smooth unitBall_val_immersion le_rfl (by rw [ENat.coe_top_add_one])

open scoped Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Intrinsic Riemannian distance on the convex open unit ball equals ambient Euclidean
distance. -/
lemma riemannianEDistOf_unitBallEuclideanMetric (x y : UnitOpenBall3) :
    riemannianEDistOf (I := I3) unitBallEuclideanMetric x y = edist x.1 y.1 := by
  classical
  apply le_antisymm
  · let seg : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (1 - t) • x.1 + t • y.1
    have hseg_mem :
        ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      intro t ht
      exact convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1 x.2 y.2
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let η : ℝ → UnitOpenBall3 := fun t =>
      if h : seg t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then ⟨seg t, h⟩
      else unitBallOrigin
    have hseg_cont : Continuous seg := by fun_prop
    have hη_val_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (Subtype.val ∘ η : ℝ → EuclideanSpace ℝ (Fin 3)) =ᶠ[𝓝 t] seg := by
      intro t ht
      have hopen : IsOpen (seg ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        Metric.isOpen_ball.preimage hseg_cont
      filter_upwards [hopen.mem_nhds (hseg_mem t ht)] with s hs
      change (if h : seg s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then
        (⟨seg s, h⟩ : UnitOpenBall3) else unitBallOrigin).1 = seg s
      split_ifs with h
      · rfl
      · exact absurd hs h
    have hseg_smooth : ContMDiff 𝓘(ℝ, ℝ) I3 ∞ seg :=
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).contMDiff
    have hη_at_inf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I3 ∞ η t := by
      intro t ht
      rw [← ContMDiffAt.subtypeVal_comp_iff UnitOpenBall3]
      exact (hseg_smooth.contMDiffAt).congr_of_eventuallyEq (hη_val_eq t ht)
    have hη_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I3 1 η (Set.Icc 0 1) :=
      fun t ht => ((hη_at_inf t ht).of_le (by simp)).contMDiffWithinAt
    let : Bundle.RiemannianBundle (fun q : UnitOpenBall3 => TangentSpace I3 q) :=
      ⟨unitBallEuclideanMetric.toRiemannianMetric⟩
    have hη_speed : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖mfderiv 𝓘(ℝ, ℝ) I3 η t (1 : ℝ)‖ₑ = ENNReal.ofReal ‖y.1 - x.1‖ := by
      intro t ht
      have hval_deriv : HasDerivAt seg (y.1 - x.1) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) • x.1) ((0 - 1 : ℝ) • x.1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x.1
        have h2 : HasDerivAt (fun s : ℝ => s • y.1) ((1 : ℝ) • y.1) t :=
          (hasDerivAt_id t).smul_const y.1
        convert h1.add h2 using 1
        simp [sub_eq_add_neg, add_comm]
      have hval_mf : mfderiv 𝓘(ℝ, ℝ) I3 (Subtype.val ∘ η) t (1 : ℝ) = y.1 - x.1 := by
        have hfeq : mfderiv 𝓘(ℝ, ℝ) I3 (Subtype.val ∘ η) t = mfderiv 𝓘(ℝ, ℝ) I3 seg t :=
          Filter.EventuallyEq.mfderiv_eq (hη_val_eq t ht)
        rw [hfeq]
        have hmd := hval_deriv.hasFDerivAt.hasMFDerivAt
        rw [hmd.mfderiv]
        exact one_smul ℝ (y.1 - x.1)
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I3) (I'' := I3) t
        (unitBall_val_smooth.mdifferentiable (by simp) (η t))
        ((hη_at_inf t ht).mdifferentiableAt (by simp))
      have hpush : mfderiv I3 I3 (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) (η t)
          (mfderiv 𝓘(ℝ, ℝ) I3 η t (1 : ℝ)) = y.1 - x.1 := by
        have h1 := congrArg (fun L => L (1 : ℝ)) hcomp
        exact h1.symm.trans hval_mf
      have hinner : unitBallEuclideanMetric.inner (η t)
          (mfderiv 𝓘(ℝ, ℝ) I3 η t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I3 η t (1 : ℝ)) =
          ‖y.1 - x.1‖ ^ 2 := by
        change inner ℝ
          (mfderiv I3 I3 (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) (η t)
            (mfderiv 𝓘(ℝ, ℝ) I3 η t (1 : ℝ)))
          (mfderiv I3 I3 (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) (η t)
            (mfderiv 𝓘(ℝ, ℝ) I3 η t (1 : ℝ))) = ‖y.1 - x.1‖ ^ 2
        exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => inner ℝ v v) hpush).trans
          (real_inner_self_eq_norm_sq (y.1 - x.1))
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      change ENNReal.ofReal (Real.sqrt (unitBallEuclideanMetric.inner (η t) _ _)) = _
      rw [hinner, Real.sqrt_sq (norm_nonneg _)]
    have hlen :=
      DifferentialGeometry.Geometry.Metric.pathELength_eq_of_const_speed (norm_nonneg _) hη_speed
    have hη0 : η 0 = x := by
      have h0 : seg 0 = x.1 := by simp [seg]
      apply Subtype.ext
      have _hmem0 : seg 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := h0 ▸ x.2
      change (if h : seg 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then
        (⟨seg 0, h⟩ : UnitOpenBall3) else unitBallOrigin).1 = x.1
      split_ifs
      exact h0
    have hη1 : η 1 = y := by
      have h1 : seg 1 = y.1 := by simp [seg]
      apply Subtype.ext
      have _hmem1 : seg 1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := h1 ▸ y.2
      change (if h : seg 1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then
        (⟨seg 1, h⟩ : UnitOpenBall3) else unitBallOrigin).1 = y.1
      split_ifs
      exact h1
    have hle : riemannianEDistOf (I := I3) unitBallEuclideanMetric x y ≤
        ENNReal.ofReal ‖y.1 - x.1‖ := by
      change Manifold.riemannianEDist I3 x y ≤ ENNReal.ofReal ‖y.1 - x.1‖
      have h := Manifold.riemannianEDist_le_pathELength hη_smooth hη0 hη1 zero_le_one
      simpa only [sub_zero, mul_one] using h.trans_eq hlen
    rwa [← dist_eq_norm, dist_comm, ← edist_dist] at hle
  · let : Bundle.RiemannianBundle (fun q : UnitOpenBall3 => TangentSpace I3 q) :=
      ⟨unitBallEuclideanMetric.toRiemannianMetric⟩
    change edist x.1 y.1 ≤ Manifold.riemannianEDist I3 x y
    by_contra hlt
    obtain ⟨γ, hγ0, hγ1, hγ_smooth, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (lt_of_not_ge hlt)
        (a := (0 : ℝ)) (b := 1) zero_lt_one
    have hγval_smooth : ContMDiff 𝓘(ℝ, ℝ) I3 1 (Subtype.val ∘ γ) :=
      (unitBall_val_smooth.of_le (by simp)).comp hγ_smooth
    have hspeed_eq : ∀ t : ℝ,
        ‖mfderiv 𝓘(ℝ, ℝ) I3 (Subtype.val ∘ γ) t (1 : ℝ)‖ₑ =
          ‖mfderiv 𝓘(ℝ, ℝ) I3 γ t (1 : ℝ)‖ₑ := by
      intro t
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I3) (I'' := I3) t
        (unitBall_val_smooth.mdifferentiable (by simp) (γ t))
        (hγ_smooth.mdifferentiable (by simp) t)
      have hpush : mfderiv 𝓘(ℝ, ℝ) I3 (Subtype.val ∘ γ) t (1 : ℝ) =
          mfderiv I3 I3 (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) (γ t)
            (mfderiv 𝓘(ℝ, ℝ) I3 γ t (1 : ℝ)) := congrArg (fun L => L (1 : ℝ)) hcomp
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      have h1 : ‖mfderiv 𝓘(ℝ, ℝ) I3 (Subtype.val ∘ γ) t (1 : ℝ)‖ =
          Real.sqrt (inner ℝ (mfderiv 𝓘(ℝ, ℝ) I3 (Subtype.val ∘ γ) t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I3 (Subtype.val ∘ γ) t (1 : ℝ))) := by
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [h1, hpush, norm_eq_sqrt_real_inner]
      rfl
    have hpath_eq :
        Manifold.pathELength I3 (Subtype.val ∘ γ) 0 1 = Manifold.pathELength I3 γ 0 1 := by
      simp only [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      congr 1
      funext t
      exact hspeed_eq t
    have hdist : edist x.1 y.1 ≤ Manifold.pathELength I3 (Subtype.val ∘ γ) 0 1 := by
      rw [← DifferentialGeometry.riemannianEDistOf_euclideanMetric]
      change Manifold.riemannianEDist I3 x.1 y.1 ≤ _
      exact Manifold.riemannianEDist_le_pathELength hγval_smooth.contMDiffOn
        (congrArg Subtype.val hγ0) (congrArg Subtype.val hγ1) zero_le_one
    exact not_lt_of_ge (hdist.trans_eq hpath_eq) hlen

/-- Regression 3b: the open unit ball in `ℝ³` with the restricted Euclidean metric has escape
distance exactly `1` from its center (`properEscapeDistance unitBallEuclideanMetric 0 = 1`). -/
theorem properEscapeDistance_unitBall_eq_one :
    properEscapeDistance (I := I3) (U := UnitOpenBall3)
      unitBallEuclideanMetric unitBallOrigin = 1 := by
  apply le_antisymm
  · let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let f : ℝ → ℝ := fun t => max 0 t / (max 0 t + 1)
    have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun t => by
      dsimp [f]; positivity
    have hf_lt_one : ∀ t : ℝ, f t < 1 := fun t => by
      dsimp [f]
      rw [div_lt_one (by linarith [le_max_left 0 t])]
      linarith
    have hf_mono : Monotone f := by
      intro s t hst
      dsimp [f]
      have hle : max 0 s ≤ max 0 t := max_le_max_left 0 hst
      rw [div_le_div_iff₀ (by linarith [le_max_left 0 s]) (by linarith [le_max_left 0 t])]
      nlinarith
    let γ : ℝ → UnitOpenBall3 := fun t =>
      ⟨f t • e0, by
        change f t • e0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hf_nonneg t), he0, mul_one]
        exact hf_lt_one t⟩
    have hγ_cont : Continuous γ := by
      apply Continuous.subtype_mk
      have hf_cont : Continuous f :=
        (continuous_const.max continuous_id).div
          ((continuous_const.max continuous_id).add continuous_const)
          (fun t => by linarith [le_max_left 0 t])
      exact hf_cont.smul continuous_const
    have hγ0 : γ 0 = unitBallOrigin := by
      apply Subtype.ext
      simp [γ, f, unitBallOrigin]
    have hf_tendsto : Tendsto f atTop (𝓝 1) := by
      have h1 : ∀ᶠ t : ℝ in atTop, f t = 1 - (t + 1)⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp [f]
        rw [max_eq_right ht]
        have hpos : t + 1 ≠ 0 := by linarith
        field_simp [hpos]
        ring
      have h2 : Tendsto (fun t : ℝ => 1 - (t + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h2
      exact h2.congr' (h1.mono fun t ht => ht.symm)
    have hγ_esc : Tendsto γ atTop (Filter.cocompact UnitOpenBall3) := by
      rw [Filter.hasBasis_cocompact.tendsto_right_iff]
      intro K hK
      have hKval : IsCompact ((Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) '' K) :=
        hK.image continuous_subtype_val
      by_cases hKne : K.Nonempty
      · obtain ⟨x0, hx0, hmax⟩ :=
          hKval.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
        obtain ⟨q0, _, rfl⟩ := hx0
        have hr_lt : ‖q0.1‖ < 1 := by
          have hq : q0.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := q0.2
          rw [Metric.mem_ball, dist_zero_right] at hq
          exact hq
        have hev := hf_tendsto.eventually (isOpen_Ioi.mem_nhds hr_lt)
        filter_upwards [hev] with t ht hmem
        have hle : ‖(γ t).1‖ ≤ ‖q0.1‖ := hmax ⟨γ t, hmem, rfl⟩
        have hnorm : ‖(γ t).1‖ = f t := by
          simp [γ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg t), he0]
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        filter_upwards with t
        simp [hKne]
    have hray_le : rayLength (I := I3) unitBallEuclideanMetric γ ≤ 1 := by
      unfold rayLength
      refine iSup_le fun n => iSup_le fun a => iSup_le fun ⟨ha_mono, ha0⟩ => ?_
      have hterm : ∀ i : Fin n,
          riemannianEDistOf (I := I3) unitBallEuclideanMetric (γ (a i.castSucc)) (γ (a i.succ)) =
            ENNReal.ofReal (f (a i.succ) - f (a i.castSucc)) := by
        intro i
        rw [riemannianEDistOf_unitBallEuclideanMetric, edist_dist, dist_eq_norm]
        have hdiff : (γ (a i.castSucc)).1 - (γ (a i.succ)).1 =
            (f (a i.castSucc) - f (a i.succ)) • e0 := by
          simp [γ, sub_smul]
        rw [hdiff, norm_smul, he0, mul_one, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hf_mono (ha_mono i.castSucc_le_succ))), neg_sub]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => sub_nonneg.mpr (hf_mono (ha_mono i.castSucc_le_succ)))]
      have htele : ∑ i : Fin n, (f (a i.succ) - f (a i.castSucc)) =
          f (a (Fin.last n)) - f (a 0) :=
        fin_sum_sub_telescope (fun i : Fin (n + 1) => f (a i))
      rw [htele, ha0]
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero]
      exact (ENNReal.ofReal_le_ofReal (hf_lt_one _).le).trans_eq ENNReal.ofReal_one
    unfold properEscapeDistance
    exact iInf_le (fun L : {L : ℝ≥0∞ | ∃ γ : ℝ → UnitOpenBall3, Continuous γ ∧
        γ 0 = unitBallOrigin ∧ Tendsto γ atTop (Filter.cocompact UnitOpenBall3) ∧
        rayLength (I := I3) unitBallEuclideanMetric γ ≤ L} => L.1)
      ⟨1, γ, hγ_cont, hγ0, hγ_esc, hray_le⟩
  · unfold properEscapeDistance
    refine le_iInf fun ⟨L, γ, _hγ_cont, hγ0, hγ_esc, hlen⟩ => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    by_cases hε_ge : (1 : ℝ) ≤ (ε : ℝ)
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hε_ge
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ ≤ L + (ε : ℝ≥0∞) := le_add_self
    · push Not at hε_ge
      let r : ℝ := 1 - (ε : ℝ)
      have hr0 : 0 < r := by dsimp [r]; linarith
      have hr1 : r < 1 := by
        dsimp [r]
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        linarith
      let Kr : Set UnitOpenBall3 := (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        Metric.closedBall 0 r
      have hKr_comp : IsCompact Kr := by
        have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ⊆
            Set.range (Subtype.val : UnitOpenBall3 → EuclideanSpace ℝ (Fin 3)) := by
          rw [Subtype.range_coe_subtype]
          exact Metric.closedBall_subset_ball hr1
        exact (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isCompact_preimage_iff hsub).mpr
          (isCompact_closedBall 0 r)
      have hev := hγ_esc.eventually hKr_comp.compl_mem_cocompact
      rw [Filter.eventually_atTop] at hev
      obtain ⟨T₀, hT₀⟩ := hev
      let T : ℝ := max 0 T₀
      have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
      have hT_out : γ T ∉ Kr := hT₀ T (le_max_right 0 T₀)
      have hdist_gt : r < dist (0 : EuclideanSpace ℝ (Fin 3)) (γ T).1 := by
        simp only [Kr, Set.mem_preimage, Metric.mem_closedBall, not_le] at hT_out
        rwa [dist_comm]
      let a : Fin 2 → ℝ := ![0, T]
      have ha_mono : Monotone a := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [a, hT_nonneg] at hij ⊢
      have hstep : riemannianEDistOf (I := I3) unitBallEuclideanMetric (γ 0) (γ T) ≤
          rayLength (I := I3) unitBallEuclideanMetric γ := by
        unfold rayLength
        refine le_trans ?_ (le_iSup (fun n : ℕ =>
          ⨆ (a : Fin (n + 1) → ℝ) (_ : Monotone a ∧ a 0 = 0),
            ∑ i : Fin n, riemannianEDistOf (I := I3) unitBallEuclideanMetric
              (γ (a i.castSucc)) (γ (a i.succ))) 1)
        refine le_trans ?_ (le_iSup (fun a : Fin 2 → ℝ =>
          ⨆ (_ : Monotone a ∧ a 0 = 0),
            ∑ i : Fin 1, riemannianEDistOf (I := I3) unitBallEuclideanMetric
              (γ (a i.castSucc)) (γ (a i.succ))) a)
        refine le_trans ?_ (le_iSup (fun _ : Monotone a ∧ a 0 = 0 =>
          ∑ i : Fin 1, riemannianEDistOf (I := I3) unitBallEuclideanMetric
            (γ (a i.castSucc)) (γ (a i.succ))) ⟨ha_mono, rfl⟩)
        simp [a]
      have hr_le_L : ENNReal.ofReal r ≤ L := by
        calc ENNReal.ofReal r ≤ edist (0 : EuclideanSpace ℝ (Fin 3)) (γ T).1 := by
              rw [edist_dist]
              exact ENNReal.ofReal_le_ofReal hdist_gt.le
          _ = riemannianEDistOf (I := I3) unitBallEuclideanMetric (γ 0) (γ T) := by
              rw [riemannianEDistOf_unitBallEuclideanMetric, hγ0]; rfl
          _ ≤ L := hstep.trans hlen
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (r + (ε : ℝ)) := by
            dsimp [r]; rw [sub_add_cancel, ENNReal.ofReal_one]
        _ = ENNReal.ofReal r + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add hr0.le (NNReal.coe_nonneg ε)
        _ = ENNReal.ofReal r + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
        _ ≤ L + (ε : ℝ≥0∞) := add_le_add hr_le_L le_rfl

end Sec09QuotientWitness

end GenericTypeI
