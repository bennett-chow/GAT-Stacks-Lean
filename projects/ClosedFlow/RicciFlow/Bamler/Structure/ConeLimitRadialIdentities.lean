/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone

/-! # The radial identities of a static split limit, closed over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). For `q∞ = 4τ∞(f∞ - W∞) - |y∞|²`
on a static split limit `L` of split static selfsimilar rows, the sub-child
`RadialIdentitiesStatement` asks for `q∞ ≥ 0`, `∇²q∞ = 2(g∞ - Σ dyₐ ⊗ dyₐ)`,
`|∇q∞|² = 4q∞` and `|∇(q∞ + c yₐ)|² = |∇q∞|² + c²`.

The closure `radialIdentities_of_children` derives these from four pointwise
limit identities:

* `RadialHessianLimitStatement`: the Hessian identity;
* `RadialEnergyLimitStatement`: `|∇q∞|² = 4q∞`;
* `RadialPairingLimitStatement`: `⟨∇q∞, ∇yₐ⟩ = 0`;
* `CoordinateUnitGradientStatement`: `|∇yₐ|² = 1`.

The first three are the limits of the row bounds
`IsStrongSplittingMap.almostRadial_hessian_energy_small`,
`IsStrongSplittingMap.almostRadial_energy_defect_small` and
`IsStrongSplittingMap.almostRadial_pairing_l1_small` (time integrated against the
conjugate kernel on the splitting band, which contains the slices since
`δ i ≤ 1/4`), passed to the slice by parabolic smooth convergence and the
positivity of the limit Gaussian density. Nonnegativity `q∞ ≥ 0` is then
`4q∞ = |∇q∞|²`, and the last identity is the expansion of `|∇q∞ + c∇yₐ|²`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (Hessian identity).** On every static split limit of split static,
selfsimilar rows at slices of age in `[1, 2]`, `∇²q∞ = 2(g∞ - Σ dyₐ ⊗ dyₐ)`. -/
def RadialHessianLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (x : L.Limit),
    hessTensorAt L.metric L.radialPotential x =
      (2 : ℝ) • (metricTensor0S L.metric x - ∑ a : Fin k,
        (differential1FormFun (I := 𝓡 4) (L.coordinate a) x).product
          (differential1FormFun (I := 𝓡 4) (L.coordinate a) x))

/-- **Child (energy identity).** On every such limit, `|∇q∞|² = 4q∞`. -/
def RadialEnergyLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (x : L.Limit),
    normGradSqFun L.metric L.radialPotential x = 4 * L.radialPotential x

/-- **Child (pairing identity).** On every such limit, `⟨∇q∞, ∇yₐ⟩ = 0`. -/
def RadialPairingLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (x : L.Limit) (a : Fin k),
    L.metric.inner x (gradFun L.metric L.radialPotential x)
      (gradFun L.metric (L.coordinate a) x) = 0

/-- **Child (unit coordinate gradients).** On every static split limit the limit
coordinates have unit gradient. This is a consequence of the local isometric
splitting `SplitStaticLimit.local_split` alone. -/
def CoordinateUnitGradientStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t) (x : L.Limit) (a : Fin k),
    normGradSqFun L.metric (L.coordinate a) x = 1

/-- **Child (energy identity, integral form).** On every static split limit of the
rows, the energy defect `|∇q∞|² - 4q∞` has vanishing integrals against compactly
supported tests for the limit Gaussian measure. This is the limit form of
`IsStrongSplittingMap.almostRadial_energy_defect_small` at the slices. -/
def RadialEnergyTestStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (h : CompactlySupportedContinuousMap L.Limit ℝ),
    0 ≤ h → (∀ x, h x ≤ 1) →
    ∫ x, h x * |normGradSqFun L.metric L.radialPotential x - 4 * L.radialPotential x|
      ∂L.gaussianMeasure = 0

/-- **Child (pairing identity, integral form).** On every such limit, the pairing
`|⟨∇q∞, ∇yₐ⟩|` has vanishing integrals against compactly supported tests for the
limit Gaussian measure: the limit form of
`IsStrongSplittingMap.almostRadial_pairing_l1_small` at the slices. -/
def RadialPairingTestStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (a : Fin k)
    (h : CompactlySupportedContinuousMap L.Limit ℝ), 0 ≤ h → (∀ x, h x ≤ 1) →
    ∫ x, h x * |L.metric.inner x (gradFun L.metric L.radialPotential x)
      (gradFun L.metric (L.coordinate a) x)| ∂L.gaussianMeasure = 0

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The limit almost radial potential is smooth. -/
theorem radialPotential_contMDiff (L : SplitStaticLimit k X y t) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ L.radialPotential := by
  unfold radialPotential
  exact (contMDiff_const.mul (L.potential_smooth.sub contMDiff_const)).sub
    (contMDiff_finsetSum fun a _ => (L.coordinate_smooth a).pow 2)

/-- Expansion of `|∇(q + c y)|²` on the limit. -/
theorem normGradSqFun_add_const_mul (L : SplitStaticLimit k X y t) {q w : L.Limit → ℝ}
    (x : L.Limit) (hq : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) q x)
    (hw : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) w x) (c : ℝ) :
    normGradSqFun L.metric (fun z => q z + c * w z) x =
      normGradSqFun L.metric q x +
        2 * c * L.metric.inner x (gradFun L.metric q x) (gradFun L.metric w x) +
        c ^ 2 * normGradSqFun L.metric w x := by
  change L.metric.inner x (gradFun L.metric (q + c • w) x) (gradFun L.metric (q + c • w) x) = _
  rw [DifferentialGeometry.Geometry.Operator.gradFun_add L.metric hq (hw.const_smul c),
    DifferentialGeometry.Geometry.Operator.gradFun_const_smul L.metric c hw]
  simp only [normGradSqFun_def, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [L.metric.symm x (gradFun L.metric w x) (gradFun L.metric q x)]
  ring

/-- The limit coordinates have unit gradient: in the local isometric splitting
chart `ψ`, `∇yₐ = dψ (0, eₐ)`. -/
theorem normGradSqFun_coordinate (L : SplitStaticLimit k X y t) (x : L.Limit) (a : Fin k) :
    normGradSqFun L.metric (L.coordinate a) x = 1 := by
  obtain ⟨V, hV, ψ, hψ, -, -, ⟨z, hz, rfl⟩, hdinj, hcoord, hmetric, -⟩ := L.local_split x
  let D : (EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ψ z
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single a 1
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k))
      (𝓡 4) ψ z :=
    ((hψ z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  have hyd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) (ψ z) :=
    ((L.coordinate_smooth a) (ψ z)).mdifferentiableAt (by simp)
  let ℓ : (EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj a).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (4 - k))) (EuclideanSpace ℝ (Fin k)))
  have hev : (L.coordinate a ∘ ψ) =ᶠ[𝓝 z] ℓ :=
    Filter.eventually_of_mem (hV.mem_nhds hz) fun p hp => hcoord p hp a
  have hℓ : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ)
      (L.coordinate a ∘ ψ) z = ℓ := by
    rw [hev.mfderiv_eq]
    exact ℓ.mfderiv_eq
  have hderiv (w : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) :
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) (ψ z) (D w) = w.2 a := by
    have hc := mfderiv_comp z hyd hψd
    rw [hℓ] at hc
    have := congrArg (fun T => T w) hc
    exact this.symm
  have hsurj : Function.Surjective D := by
    have hinj := hdinj z hz
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (D : (EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4))) hinj
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin] at hle
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]; omega)).mp
      hinj
  have hgrad : D (0, e) = gradFun L.metric (L.coordinate a) (ψ z) := by
    refine gradFun_unique L.metric (L.coordinate a) fun v => ?_
    obtain ⟨w, rfl⟩ := hsurj v
    have hw : D w = D (w.1, 0) + D (0, w.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hadd : L.metric.inner (ψ z) (D (0, e)) (D (w.1, 0) + D (0, w.2)) =
        L.metric.inner (ψ z) (D (0, e)) (D (w.1, 0)) +
          L.metric.inner (ψ z) (D (0, e)) (D (0, w.2)) := map_add _ _ _
    rw [hderiv w, hw, hadd]
    have h1 := (hmetric z hz (w.1, 0) (0, e)).2
    have h2 := (hmetric z hz (0, e) (0, w.2)).1
    rw [L.metric.symm] at h1
    change L.metric.inner (ψ z) (D (0, e)) (D (w.1, 0)) = 0 at h1
    change L.metric.inner (ψ z) (D (0, e)) (D (0, w.2)) = inner ℝ e w.2 at h2
    rw [h1, h2, EuclideanSpace.inner_single_left]
    simp
  rw [normGradSqFun_def, ← hgrad]
  have h2 := (hmetric z hz (0, e) (0, e)).1
  change L.metric.inner (ψ z) (D (0, e)) (D (0, e)) = inner ℝ e e at h2
  rw [h2, EuclideanSpace.inner_single_left]
  simp [e]

/-- **Positive density detects zeros.** A continuous nonnegative function whose
integrals against every compactly supported test `0 ≤ h ≤ 1` vanish for the limit
Gaussian measure (which has an everywhere positive density) is identically zero. -/
theorem eq_zero_of_gaussian_tests (L : SplitStaticLimit k X y t) {D : L.Limit → ℝ}
    (hD : Continuous D) (h0 : ∀ x, 0 ≤ D x)
    (htest : ∀ h : CompactlySupportedContinuousMap L.Limit ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
      ∫ x, h x * D x ∂L.gaussianMeasure = 0) (x : L.Limit) : D x = 0 := by
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have _ : LocallyCompactSpace L.Limit :=
    locallyCompactSpace_of_chartedSpace (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) (𝓡 4) L.Limit
  obtain ⟨f, hf1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) isClosed_empty (disjoint_empty _)
  let h : CompactlySupportedContinuousMap L.Limit ℝ := ⟨f, hfc⟩
  have hint := htest h (fun z => (hf01 z).1) (fun z => (hf01 z).2)
  let c : L.Limit → ℝ := fun z => (4 * Real.pi * L.age)⁻¹ ^ 2 * Real.exp (-L.potential z)
  have hcc : Continuous c :=
    continuous_const.mul (Real.continuous_exp.comp L.potential_smooth.continuous.neg)
  have hc0 (z : L.Limit) : 0 < c z := by
    have := L.age_pos
    positivity
  have hfx : f x = 1 := hf1 (mem_singleton x)
  unfold gaussianMeasure at hint
  rw [integral_withDensity_eq_integral_toReal_smul hcc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  simp only [ENNReal.toReal_ofReal (hc0 _).le, smul_eq_mul] at hint
  have _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 4) L.metric
  have _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 4) L.metric
  by_contra hne
  have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := riemannianVolumeMeasure (𝓡 4) L.Limit L.metric) (x := x)
    (f := fun z => c z * (f z * D z)) (hcc.mul (f.continuous.mul hD))
    ((hfc.mul_right (f' := D)).mul_left)
    (fun z => mul_nonneg (hc0 z).le (mul_nonneg (hf01 z).1 (h0 z)))
    (by rw [hfx, one_mul]; exact mul_ne_zero (hc0 x).ne' hne)
  change 0 < ∫ z, c z * (h z * D z) ∂riemannianVolumeMeasure (𝓡 4) L.Limit L.metric at hpos
  linarith

end SplitStaticLimit

/-- The integral form of the energy identity gives the pointwise form. -/
theorem radialEnergyLimit_of_tests {k : ℕ} (hE : RadialEnergyTestStatement.{u} E k) :
    RadialEnergyLimitStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L x
  have hq := L.radialPotential_contMDiff
  have hc : Continuous fun z =>
      |normGradSqFun L.metric L.radialPotential z - 4 * L.radialPotential z| :=
    ((normGradSqFun_continuous L.metric hq).sub (continuous_const.mul hq.continuous)).abs
  have h0 := L.eq_zero_of_gaussian_tests hc (fun z => abs_nonneg _)
    (hE hdim A X δ y hrows hself t hage L) x
  linarith [abs_eq_zero.mp h0]

/-- The integral form of the pairing identity gives the pointwise form. The
pairing is continuous by polarization. -/
theorem radialPairingLimit_of_tests {k : ℕ} (hP : RadialPairingTestStatement.{u} E k) :
    RadialPairingLimitStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L x a
  have hq := L.radialPotential_contMDiff
  have hw := L.coordinate_smooth a
  have hqw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun z => L.radialPotential z + 1 * L.coordinate a z :=
    hq.add (contMDiff_const.mul hw)
  have hpol (z : L.Limit) : L.metric.inner z (gradFun L.metric L.radialPotential z)
      (gradFun L.metric (L.coordinate a) z) =
      (normGradSqFun L.metric (fun z => L.radialPotential z + 1 * L.coordinate a z) z -
        normGradSqFun L.metric L.radialPotential z -
          normGradSqFun L.metric (L.coordinate a) z) / 2 := by
    rw [L.normGradSqFun_add_const_mul z ((hq z).mdifferentiableAt (by simp))
      ((hw z).mdifferentiableAt (by simp)) 1]
    ring
  have hc : Continuous fun z => |L.metric.inner z (gradFun L.metric L.radialPotential z)
      (gradFun L.metric (L.coordinate a) z)| := by
    refine Continuous.abs ?_
    refine Continuous.congr ?_ (fun z => (hpol z).symm)
    exact (((normGradSqFun_continuous L.metric hqw).sub
      (normGradSqFun_continuous L.metric hq)).sub
        (normGradSqFun_continuous L.metric hw)).div_const 2
  exact abs_eq_zero.mp (L.eq_zero_of_gaussian_tests hc (fun z => abs_nonneg _)
    (hP hdim A X δ y hrows hself t hage L a) x)

/-- **Child (unit coordinate gradients), proved** from the local splitting. -/
theorem coordinateUnitGradient {k : ℕ} : CoordinateUnitGradientStatement.{u} E k :=
  fun _ _ _ L x a => L.normGradSqFun_coordinate x a

/-- **The radial identities closed over the three pointwise limit children**
(the fourth child, `coordinateUnitGradient`, is proved). -/
theorem radialIdentities_of_pointwise {k : ℕ}
    (hH : RadialHessianLimitStatement.{u} E k)
    (hE : RadialEnergyLimitStatement.{u} E k)
    (hP : RadialPairingLimitStatement.{u} E k) :
    RadialIdentitiesStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L x
  have hEx := hE hdim A X δ y hrows hself t hage L x
  refine ⟨?_, hH hdim A X δ y hrows hself t hage L x, hEx, ?_⟩
  · have h0 := normGradSqFun_nonneg L.metric L.radialPotential x
    linarith
  · intro a c
    have hq := (L.radialPotential_contMDiff x).mdifferentiableAt (by simp)
    have hw := ((L.coordinate_smooth a) x).mdifferentiableAt (by simp)
    rw [L.normGradSqFun_add_const_mul x hq hw c, hP hdim A X δ y hrows hself t hage L x a,
      coordinateUnitGradient X y t L x a]
    ring

/-- **The radial identities closed over three open children**: the pointwise
Hessian identity and the integral (test) forms of the energy and pairing
identities. The positive Gaussian density turns the tests into pointwise zeros,
and `coordinateUnitGradient` is proved from the local splitting. -/
theorem radialIdentities_of_children {k : ℕ}
    (hH : RadialHessianLimitStatement.{u} E k)
    (hE : RadialEnergyTestStatement.{u} E k)
    (hP : RadialPairingTestStatement.{u} E k) :
    RadialIdentitiesStatement.{u} E k :=
  radialIdentities_of_pointwise hH (radialEnergyLimit_of_tests hE)
    (radialPairingLimit_of_tests hP)

end RicciFlow.Bamler.Structure
