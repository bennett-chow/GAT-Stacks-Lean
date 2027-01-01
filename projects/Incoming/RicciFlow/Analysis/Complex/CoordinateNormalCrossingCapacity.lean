/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CoordinateLogMass
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-! Native local coordinate-union energy and divisor-avoiding cutoffs. -/

noncomputable section
open Set MeasureTheory Filter Manifold Bundle ContinuousAlternatingMap
open scoped ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.ComplexDifferential.CoordinateCrossing

/-- The original coordinate projection, not a chart supplied by the caller. -/
def coord (n : ℕ) (i : Fin (n + 2)) : Model (n + 2) →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Fin (n + 2) => ℂ) i

/-- The actual complex unitary transposition of coordinate zero and coordinate i. -/
def swapCoord (n : ℕ) (i : Fin (n + 2)) : Model (n + 2) ≃ₗᵢ[ℂ] Model (n + 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap 0 i)

/-- The same ambient field in the transposed original coordinates. -/
def swappedField {n : ℕ} (B : Semipositive.Field (n + 1)) (i : Fin (n + 2)) :
    Semipositive.Field (n + 1) := fun x =>
  (B (swapCoord n i x)).bilinearComp
    ((swapCoord n i).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
    ((swapCoord n i).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

/-- A literal defining function for the finite coordinate union. -/
def definingFunction (n : ℕ) (s : Finset (Fin (n + 2))) (x : Model (n + 2)) : ℂ :=
  ∏ i ∈ s, coord n i x

/-- The common regular domain, with the original induced topology and measurable structure. -/
def regularSet (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) : TopologicalSpace.Opens (Model (n + 2)) :=
  regularDomain Ω (definingFunction n s)
    ((contDiff_prod fun i _ => (coord n i).contDiff).contDiffOn)

/-- The literal sum of the same negative logarithms used in #640. -/
def totalLog (n : ℕ) (s : Finset (Fin (n + 2))) (x : Model (n + 2)) : ℝ :=
  ∑ i ∈ s, logLimit (coord n i) (fun _ => 0) x

/-- The fixed product of native divisor profiles, not an assumed approximation. -/
def crossingCut (n : ℕ) (s : Finset (Fin (n + 2))) (χ : Model (n + 2) → ℝ)
    (k : ℕ) (x : Model (n + 2)) : ℝ :=
  χ x * ∏ i ∈ s, divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x

/-- Literal physical cross pairing in the one common produced metric. -/
def physicalPair {n : ℕ} {U : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n U) (u v : Model (n + 1) → ℝ) (x : U) : ℝ :=
  (metricOnOpen g).inner x
    (gradFun (metricOnOpen g) (fun y : U => u y) x)
    (gradFun (metricOnOpen g) (fun y : U => v y) x)


/-- Evaluation of the original coordinate permutation. -/
@[simp] theorem swapCoord_apply {n : ℕ} (i j : Fin (n + 2)) (x : Model (n + 2)) :
    swapCoord n i x j = x (Equiv.swap 0 i j) := by
  simp [swapCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- The coordinate transposition is involutive on the original model. -/
@[simp] theorem swapCoord_involutive {n : ℕ} (i : Fin (n + 2)) (x : Model (n + 2)) :
    swapCoord n i (swapCoord n i x) = x := by
  ext j
  simp

/-- The selected coordinate is the original coordinate zero after transposition. -/
@[simp] theorem coord_swapCoord {n : ℕ} (i : Fin (n + 2)) (x : Model (n + 2)) :
    coord n i (swapCoord n i x) = coordinate n x := by
  simp [coord, coordinate]

/-- The actual coordinate transposition preserves the original Euclidean volume. -/
theorem swapCoord_measurePreserving {n : ℕ} (i : Fin (n + 2)) :
    MeasurePreserving (swapCoord n i) volume volume :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Equiv.swap 0 i)).measurePreserving

/-- Complex multiplication commutes with the same coordinate permutation. -/
theorem swapCoord_complexJ {n : ℕ} (i : Fin (n + 2)) (v : Model (n + 2)) :
    swapCoord n i (complexJ (n + 2) v) = complexJ (n + 2) (swapCoord n i v) := by
  simp only [complexJ_apply, map_smul]


private abbrev swapReal (n : ℕ) (i : Fin (n + 2)) :
    Model (n + 2) →L[ℝ] Model (n + 2) :=
  (swapCoord n i).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem det_swapReal {n : ℕ} (i : Fin (n + 2)) :
    LinearMap.det (swapReal n i).toLinearMap = 1 := by
  let A := (swapCoord n i).toLinearEquiv.toLinearMap
  have hA : A.comp A = LinearMap.id := by
    ext x : 1
    exact swapCoord_involutive i x
  have hh : LinearMap.det A * LinearMap.det A = 1 := by
    simpa only [LinearMap.det_comp, LinearMap.det_id] using congrArg LinearMap.det hA
  have hn := congrArg Complex.normSq hh
  simp only [map_mul, map_one] at hn
  have hsq : Complex.normSq (LinearMap.det A) = 1 := by
    nlinarith [Complex.normSq_nonneg (LinearMap.det A)]
  change LinearMap.det (A.restrictScalars ℝ) = 1
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact hsq

private theorem topCoeff_swap {n k : ℕ} (i : Fin (n + 2))
    (hk : k = 2 * ((n + 1) + 1)) (α : RealForm (n + 2) k) :
    topCoeff hk (α.compContinuousLinearMap (swapReal n i)) = topCoeff hk α := by
  classical
  have hd : Module.finrank ℝ (Model (n + 2)) = k := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  let b : Module.Basis (Fin k) ℝ (Model (n + 2)) :=
    (Module.finBasis ℝ (Model (n + 2))).reindex (finCongr hd)
  have he (v : Fin k → Model (n + 2)) : α v = α b * b.det v := by
    simpa using DFunLike.congr_fun (α.toAlternatingMap.eq_smul_basis_det b) v
  change α ((swapReal n i) ∘ realFrame (n + 1) k hk) = α (realFrame (n + 1) k hk)
  calc
    _ = α b * b.det ((swapReal n i).toLinearMap ∘ realFrame (n + 1) k hk) := he _
    _ = α b * b.det (realFrame (n + 1) k hk) := by
      rw [b.det_comp, det_swapReal, one_mul]
    _ = _ := (he _).symm

private theorem fieldForm_swap {n : ℕ} (B : Semipositive.Field (n + 1))
    (i : Fin (n + 2)) (x : Model (n + 2)) :
    fieldForm (swappedField B i) x =
      (fieldForm B (swapCoord n i x)).compContinuousLinearMap (swapReal n i) := by
  ext v
  simp [fieldForm, alternatizeUncurryFin_apply, Fin.sum_univ_two,
    swappedField, ContinuousLinearMap.bilinearComp_apply,
    Function.comp_def, swapReal, Fin.removeNth]

private theorem wedgePower_pullback {d : ℕ} (a : RealForm d 2)
    (A : Model d →L[ℝ] Model d) (k : ℕ) :
    wedgePower (a.compContinuousLinearMap A) k =
      (wedgePower a k).compContinuousLinearMap A := by
  induction k with
  | zero => exact (DifferentialForm.constOfIsEmpty_compContinuousLinearMap _ _).symm
  | succ k ih =>
    rw [wedgePower, wedgePower, DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, ih]

private theorem fieldWeight_swap {n : ℕ} (B : Semipositive.Field (n + 1))
    (i : Fin (n + 2)) (x : Model (n + 2)) :
    fieldWeight (swappedField B i) x =
      (fieldWeight B (swapCoord n i x)).compContinuousLinearMap (swapReal n i) := by
  unfold fieldWeight
  rw [fieldForm_swap, wedgePower_pullback]

private theorem oneForm_pullback {n : ℕ} (p : Model (n + 2) →L[ℝ] ℝ)
    (i : Fin (n + 2)) :
    ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1)
        (p.comp (swapReal n i)) =
      (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1) p :
        RealForm (n + 2) 1).compContinuousLinearMap (swapReal n i) := by
  ext v
  rfl

private theorem dCMap_pullback {n : ℕ} (p : Model (n + 2) →L[ℝ] ℝ)
    (i : Fin (n + 2)) :
    dCMap (n + 2) (p.comp (swapReal n i)) =
      (dCMap (n + 2) p).compContinuousLinearMap (swapReal n i) := by
  ext v
  simp [dCMap, swapReal]

private theorem weightedPair_swap {n : ℕ} (T : RealForm (n + 2) (2 * (n + 1)))
    (p q : Model (n + 2) →L[ℝ] ℝ) (i : Fin (n + 2)) :
    weightedPair (T.compContinuousLinearMap (swapReal n i))
      (p.comp (swapReal n i)) (q.comp (swapReal n i)) = weightedPair T p q := by
  unfold weightedPair weightedTrace
  rw [oneForm_pullback, dCMap_pullback,
    ← DifferentialForm.wedge_product_compContinuousLinearMap,
    ← DifferentialForm.wedge_product_compContinuousLinearMap, topCoeff_swap]

/-- Native weighted energy is invariant under the actual complex coordinate transposition. -/
theorem weightedEnergy_swap {n : ℕ} (B : Semipositive.Field (n + 1))
    (i : Fin (n + 2)) {u : Model (n + 2) → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Model (n + 2)) :
    weightedEnergy (fieldWeight (swappedField B i)) (u ∘ swapCoord n i) x =
      weightedEnergy (fieldWeight B) u (swapCoord n i x) := by
  have hd : fderiv ℝ (u ∘ swapCoord n i) x =
      (fderiv ℝ u (swapCoord n i x)).comp (swapReal n i) := by
    exact ((hu.differentiable (by simp) (swapCoord n i x)).hasFDerivAt.comp x
      (swapReal n i).hasFDerivAt).fderiv
  unfold weightedEnergy
  rw [hd, fieldWeight_swap, weightedPair_swap]


private theorem weightedTrace_swap {n : ℕ} (T : RealForm (n + 2) (2 * (n + 1)))
    (α : RealForm (n + 2) 2) (i : Fin (n + 2)) :
    weightedTrace (T.compContinuousLinearMap (swapReal n i))
      (α.compContinuousLinearMap (swapReal n i)) = weightedTrace T α := by
  unfold weightedTrace
  rw [← DifferentialForm.wedge_product_compContinuousLinearMap, topCoeff_swap]

private theorem semipositiveGeometry_swap {n : ℕ} {R : ℝ}
    {B : Semipositive.Field (n + 1)}
    (hB : SemipositiveGeometry ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ B)
    (i : Fin (n + 2)) :
    SemipositiveGeometry ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ (swappedField B i) := by
  have hm : MapsTo (swapCoord n i) (Metric.ball 0 R) (Metric.ball 0 R) := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hA : ContDiff ℝ ∞ (swapCoord n i) := (swapReal n i).contDiff
  have hcomp := hB.1.comp hA.contDiffOn hm
  let F := ContinuousLinearMap.flipₗᵢ ℝ (Model (n + 2)) (Model (n + 2)) ℝ
  have hflip (b : Model (n + 2) → Model (n + 2) →L[ℝ] Model (n + 2) →L[ℝ] ℝ)
      (hb : ContDiffOn ℝ ∞ b (Metric.ball 0 R)) :
      ContDiffOn ℝ ∞ (fun x => (b x).flip) (Metric.ball 0 R) :=
    F.contDiff.comp_contDiffOn hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hflip _ ((hflip _ (hcomp.clm_comp contDiffOn_const)).clm_comp contDiffOn_const)
  · intro x hx v w
    exact hB.2.1 _ (hm hx) _ _
  · intro x hx v
    exact hB.2.2.1 _ (hm hx) _
  · intro x hx v w
    simpa only [swappedField, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, swapCoord_complexJ]
      using hB.2.2.2 _ (hm hx) (swapCoord n i v) (swapCoord n i w)

private theorem regularizedCurvature_coord_swap {n : ℕ} (i : Fin (n + 2))
    {ε : ℝ} (hε : 0 < ε) (x : Model (n + 2)) :
    regularizedCurvature (coordinate n) (fun _ => 0) ε x =
      (regularizedCurvature (coord n i) (fun _ => 0) ε
        (swapCoord n i x)).compContinuousLinearMap (swapReal n i) := by
  have he : (coord n i) ∘ (swapCoord n i) = coordinate n := funext (coord_swapCoord i)
  have h := regularizedCurvature_pullback (Ω := Set.univ) (Λ := Set.univ)
    (F := swapCoord n i) (f := coord n i) (ψ := fun _ => 0)
    isOpen_univ isOpen_univ (swapCoord n i).toContinuousLinearEquiv.contDiff.contDiffOn
    (mapsTo_univ _ _) (coord n i).contDiff.contDiffOn contDiffOn_const hε (mem_univ x)
  rw [he] at h
  have hd : fderiv ℝ (swapCoord n i) x = swapReal n i :=
    (swapReal n i).hasFDerivAt.fderiv
  simpa only [Function.comp_def, hd] using h

private theorem positiveMass_swap {n : ℕ} (B : Semipositive.Field (n + 1))
    (i : Fin (n + 2)) (χ : Model (n + 2) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : Model (n + 2)) :
    ClosedForm.positiveMass (fieldWeight (swappedField B i)) (χ ∘ swapCoord n i)
        (coordinate n) (fun _ => 0) ε x =
      ClosedForm.positiveMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε
        (swapCoord n i x) := by
  unfold ClosedForm.positiveMass
  rw [fieldWeight_swap, regularizedCurvature_coord_swap i hε, weightedTrace_swap]
  simp only [logPotential, weightedNorm, coord_swapCoord, Function.comp_apply]

private theorem cutoffMass_swap {n : ℕ} (B : Semipositive.Field (n + 1))
    (i : Fin (n + 2)) {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (ε : ℝ) (x : Model (n + 2)) :
    ClosedForm.cutoffMass (fieldWeight (swappedField B i)) (χ ∘ swapCoord n i)
        (coordinate n) (fun _ => 0) ε x =
      ClosedForm.cutoffMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε
        (swapCoord n i x) := by
  unfold ClosedForm.cutoffMass
  rw [weightedEnergy_swap B i hχ]
  simp only [logPotential, weightedNorm, coord_swapCoord]


/-- Tangential rank loss supplies the actual uniform masses for any selected coordinate. -/
theorem uniform_coordinate_masses {n : ℕ} {R : ℝ} (hR : 0 < R)
    {B : Semipositive.Field (n + 1)}
    (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (i : Fin (n + 2))
    (hr : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
      (RankMass.complexGram (tangentBilinear (swappedField B i x))).rank ≤ n)
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Metric.closedBall (0 : Model (n + 2)) R) :
    ∃ C1 C3 : ℝ, 0 ≤ C1 ∧ 0 ≤ C3 ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (ClosedForm.positiveMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε) volume ∧
      Integrable (ClosedForm.cutoffMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε) volume ∧
      (∫ x, ClosedForm.positiveMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε x) ≤ C1 ∧
      (∫ x, ClosedForm.cutoffMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε x) ≤ C3 ∧
      (∀ x, ClosedForm.curvatureMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε x = 0) := by
  have hχs : ContDiff ℝ ∞ (χ ∘ swapCoord n i) := hχ.comp (swapReal n i).contDiff
  have hcs : HasCompactSupport (χ ∘ swapCoord n i) :=
    hc.comp_homeomorph (swapCoord n i).toHomeomorph
  have hss : tsupport (χ ∘ swapCoord n i) ⊆ Metric.closedBall 0 R := by
    intro x hx
    change x ∈ tsupport (χ ∘ (swapCoord n i).toHomeomorph) at hx
    rw [tsupport_comp_eq_preimage χ (swapCoord n i).toHomeomorph] at hx
    have hb := hs hx
    change swapCoord n i x ∈ Metric.closedBall 0 R at hb
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hb
  obtain ⟨C1, C3, hC1, hC3, hM⟩ := CoordinateLog.uniform_masses hR
    (semipositiveGeometry_swap hB i) hr hχs hcs hss
  have hmp := swapCoord_measurePreserving i
  have hme := (swapCoord n i).toHomeomorph.measurableEmbedding
  refine ⟨C1, C3, hC1, hC3, ?_⟩
  intro ε hε
  have hp : ClosedForm.positiveMass (fieldWeight (swappedField B i))
      (χ ∘ swapCoord n i) (coordinate n) (fun _ => 0) ε =
        ClosedForm.positiveMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε ∘ swapCoord n i :=
    funext (positiveMass_swap B i χ hε.1)
  have hc' : ClosedForm.cutoffMass (fieldWeight (swappedField B i))
      (χ ∘ swapCoord n i) (coordinate n) (fun _ => 0) ε =
        ClosedForm.cutoffMass (fieldWeight B) χ (coord n i) (fun _ => 0) ε ∘ swapCoord n i :=
    funext (cutoffMass_swap B i hχ ε)
  have h := hM ε hε
  rw [hp, hc'] at h
  refine ⟨(hmp.integrable_comp_emb hme).mp h.1, (hmp.integrable_comp_emb hme).mp h.2.1,
    ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, hmp.integral_comp hme] using h.2.2.1
  · simpa only [Function.comp_apply, hmp.integral_comp hme] using h.2.2.2.1
  · intro x
    have hz : weightedTrace (fieldWeight B x) 0 = 0 := by
      simpa only [zero_smul, zero_mul] using weightedTrace_smul (fieldWeight B x) 0 0
    simp [ClosedForm.curvatureMass, hz]


/-- Membership in the common regular domain retains every selected nonvanishing condition. -/
theorem mem_regularSet_iff {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (x : Model (n + 2)) :
    x ∈ (regularSet n Ω s : Set (Model (n + 2))) ↔
      x ∈ (Ω : Set (Model (n + 2))) ∧ ∀ i ∈ s, coord n i x ≠ 0 := by
  simp only [regularSet, regularDomain, TopologicalSpace.Opens.coe_mk,
    Set.mem_inter_iff, Set.mem_ofPred_eq, definingFunction, Finset.prod_ne_zero_iff]

/-- The literal sum of negative coordinate logs equals the negative log of their product. -/
theorem totalLog_eq_product {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (x : regularSet n Ω s) :
    totalLog n s x = logLimit (definingFunction n s) (fun _ => 0) x := by
  have hn := (mem_regularSet_iff Ω s x).mp x.property
  have he := Real.log_prod (fun i hi => (Complex.normSq_pos.mpr (hn.2 i hi)).ne')
  simpa only [totalLog, logLimit, weightedNorm, neg_zero, Real.exp_zero,
    one_mul, definingFunction, map_prod, Finset.sum_neg_distrib] using congrArg Neg.neg he.symm

private theorem contDiffOn_coordinate_log {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 2))} (i : Fin (n + 2))
    (hn : ∀ x ∈ (U : Set (Model (n + 2))), coord n i x ≠ 0) :
    ContDiffOn ℝ ∞ (logLimit (coord n i) (fun _ => 0)) U :=
  ((contDiffOn_weightedNorm (coord n i).contDiff.contDiffOn contDiffOn_const).log
    (fun x hx => mt (weightedNorm_eq_zero (coord n i) (fun _ => 0) x).mp (hn x hx))).neg

/-- Every factor has finite physical energy on any common positive locus of the same field.
No positivity on an individual-coordinate complement is required. -/
theorem coordinate_physical_energy {n : ℕ} {R : ℝ} (hR : 0 < R)
    {B : Semipositive.Field (n + 1)}
    (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (hclosed : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R),
      _root_.extDeriv (fieldForm B) x = 0)
    (i : Fin (n + 2))
    (hr : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
      (RankMass.complexGram (tangentBilinear (swappedField B i x))).rank ≤ n)
    {U : TopologicalSpace.Opens (Model (n + 2))}
    (hU : (U : Set (Model (n + 2))) ⊆ Metric.ball 0 (2 * R))
    (hn : ∀ x ∈ (U : Set (Model (n + 2))), coord n i x ≠ 0)
    {g : LocalMetric (n + 1) U} (hg : Hermitian g)
    (hw : ∀ x, Kahler.weight g x = fieldWeight B x)
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Metric.closedBall (0 : Model (n + 2)) R) :
    Integrable (fun x : U => χ x ^ 2 *
      physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) (physicalMeasure g) := by
  have hsΩ : tsupport χ ⊆ Metric.ball 0 (2 * R) := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hs hx)).trans_lt (by linarith))
  obtain ⟨C1, C3, hC1, hC3, hM⟩ := uniform_coordinate_masses hR hB i hr hχ hc hs
  have hweighted := ClosedForm.uniform_energy Metric.isOpen_ball (contDiffOn_fieldWeight hB.1)
    (fun x hx => extDeriv_fieldWeight_eq_zero Metric.isOpen_ball hB.1 hclosed hx)
    (fun x hx => positiveWeight_field (hB.2.1 x hx) (hB.2.2.1 x hx) (hB.2.2.2 x hx))
    (coord n i).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const hχ hc hsΩ
    (ε₀ := 1) (C₂ := 0) one_pos hC1 le_rfl hC3 (fun ε hε => by
      have h := hM ε hε
      refine ⟨h.2.2.1, ?_, h.2.2.2.1⟩
      simp only [h.2.2.2.2, integral_zero, le_refl])
  have hsub : (U : Set (Model (n + 2))) ⊆
      Metric.ball 0 (2 * R) ∩ {x | coord n i x ≠ 0} := fun x hx => ⟨hU hx, hn x hx⟩
  have hF := hweighted.2.2.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hℓ := contDiffOn_coordinate_log i hn
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  exact (physical_integral_of_weighted hg
    (fun x => χ x ^ 2 * weightedEnergy (fieldWeight B) (logLimit (coord n i) (fun _ => 0)) x)
    (fun x : U => χ x ^ 2 * physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x)
    ((n + 1).factorial : ℝ) hfac (fun x => by
      rw [← show Kahler.weight g = fieldWeight B from funext hw,
        weightedEnergy_eq_physicalEnergy hg x
          ((hℓ.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp))]
      ring) hF).1


private theorem weightedPair_finset_left {n : ℕ} {ι : Type*}
    (T : RealForm (n + 1) (2 * n)) (s : Finset ι)
    (p : ι → Model (n + 1) →L[ℝ] ℝ) (q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (∑ i ∈ s, p i) q = ∑ i ∈ s, weightedPair T (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, weightedPair_add_left, ih]

private theorem weightedPair_finset_right {n : ℕ} {ι : Type*}
    (T : RealForm (n + 1) (2 * n)) (s : Finset ι)
    (p : Model (n + 1) →L[ℝ] ℝ) (q : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T p (∑ i ∈ s, q i) = ∑ i ∈ s, weightedPair T p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, weightedPair_add_right, ih]

private theorem weightedPair_abs_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    |weightedPair T p q| ≤ (weightedPair T p p + weightedPair T q q) / 2 := by
  have hm := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  have hp := weightedPair_nonneg hT (p + q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right, weightedPair_symm hT.1 q p] at hm hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem weightedPair_finset_bound {n : ℕ} {ι : Type*}
    {T : RealForm (n + 1) (2 * n)} (hT : PositiveWeight T)
    (s : Finset ι) (p : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (∑ i ∈ s, p i) (∑ i ∈ s, p i) ≤
      (s.card : ℝ) * ∑ i ∈ s, weightedPair T (p i) (p i) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, weightedPair T (p i) (p j) := by
      rw [weightedPair_finset_left]
      simp_rw [weightedPair_finset_right]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        (weightedPair T (p i) (p i) + weightedPair T (p j) (p j)) / 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (le_abs_self _).trans (weightedPair_abs_bound hT (p i) (p j))
    _ = _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

private theorem mfderiv_restriction {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {u : Model (n + 1) → ℝ}
    (x : U) (hu : DifferentiableAt ℝ u (x : Model (n + 1))) :
    mfderiv 𝓘(ℝ, Model (n + 1)) 𝓘(ℝ, ℝ) (fun y : U => u y) x = fderiv ℝ u x := by
  have h := hu.hasFDerivAt.hasMFDerivAt.comp x
    (hasMFDerivAt_subtype_val (I := 𝓘(ℝ, Model (n + 1))) U x)
  calc
    _ = (fderiv ℝ u x).comp (ContinuousLinearMap.id ℝ (Model (n + 1))) := h.mfderiv
    _ = _ := by ext v; rfl

private theorem weightedPair_eq_physicalPair {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v : Model (n + 1) → ℝ} (x : U)
    (hu : DifferentiableAt ℝ u (x : Model (n + 1)))
    (hv : DifferentiableAt ℝ v (x : Model (n + 1))) :
    weightedPair (Kahler.weight g x) (fderiv ℝ u x) (fderiv ℝ v x) =
      (n.factorial : ℝ) * density g x * physicalPair g u v x := by
  rw [weightedPair_eq_metricSharp hg x]
  unfold physicalPair gradFun
  rw [mfderiv_restriction x hu, mfderiv_restriction x hv]

private theorem contDiffOn_fderiv_local {d : ℕ} {U : TopologicalSpace.Opens (Model d)}
    {u : Model d → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fderiv ℝ u) U := by
  intro x hx
  exact ((hu.contDiffAt (U.isOpen.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt

private theorem continuous_physicalPair {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v : Model (n + 1) → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) :
    Continuous (physicalPair g u v) := by
  have hdu := contDiffOn_fderiv_local hu
  have hdv := contDiffOn_fderiv_local hv
  have hwedge {k l : ℕ} {a : Model (n + 1) → RealForm (n + 1) k}
      {b : Model (n + 1) → RealForm (n + 1) l}
      (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
      ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) U :=
    (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
      |>.comp₂_contDiffOn ha hb
  have hp := hwedge
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1))
      (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hdu)
    ((dCMap (n + 1)).contDiff.comp_contDiffOn hdv)
  have he : ContinuousOn (fun x => weightedPair (Kahler.weight g x)
      (fderiv ℝ u x) (fderiv ℝ v x)) U := by
    exact (contDiffOn_const.mul ((ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
      (realFrame n _ (by omega))).contDiff.comp_contDiffOn
        (hwedge hp (contDiffOn_weight g)))).continuousOn
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hq := he.div (continuousOn_const.mul (continuousOn_density hg))
    (fun x hx => mul_ne_zero hn (density_pos g hx).ne')
  apply (continuousOn_iff_continuous_domRestrict.mp hq).congr
  intro x
  change weightedPair (Kahler.weight g x) (fderiv ℝ u x) (fderiv ℝ v x) /
    ((n.factorial : ℝ) * density g x) = _
  rw [weightedPair_eq_physicalPair hg x
    ((hu.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp))
    ((hv.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)),
    mul_div_cancel_left₀ _ (mul_ne_zero hn (density_pos g x.property).ne')]


private theorem physicalPair_abs_bound {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v : Model (n + 1) → ℝ} (x : U)
    (hu : DifferentiableAt ℝ u (x : Model (n + 1)))
    (hv : DifferentiableAt ℝ v (x : Model (n + 1))) :
    |physicalPair g u v x| ≤ (physicalEnergy g u x + physicalEnergy g v x) / 2 := by
  have h := weightedPair_abs_bound (Kahler.positiveWeight hg x.property)
    (fderiv ℝ u x) (fderiv ℝ v x)
  have huE := weightedEnergy_eq_physicalEnergy hg x hu
  have hvE := weightedEnergy_eq_physicalEnergy hg x hv
  dsimp only [weightedEnergy] at huE hvE
  rw [weightedPair_eq_physicalPair hg x hu hv, huE, hvE] at h
  have hp : 0 < (n.factorial : ℝ) * density g x :=
    mul_pos (by exact_mod_cast n.factorial_pos) (density_pos g x.property)
  rw [abs_mul, abs_of_pos hp] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  convert h using 1
  ring

private theorem physicalPair_integrable {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v χ : Model (n + 1) → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (hχ : Continuous χ)
    (hi : Integrable (fun x : U => χ x ^ 2 * physicalEnergy g u x) (physicalMeasure g))
    (hj : Integrable (fun x : U => χ x ^ 2 * physicalEnergy g v x) (physicalMeasure g)) :
    Integrable (fun x : U => χ x ^ 2 * physicalPair g u v x) (physicalMeasure g) := by
  apply ((hi.add hj).div_const 2).mono'
    (((hχ.comp continuous_subtype_val).pow 2).mul
      (continuous_physicalPair hg hu hv)).aestronglyMeasurable
  filter_upwards [] with x
  have h := mul_le_mul_of_nonneg_left (physicalPair_abs_bound hg x
    ((hu.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp))
    ((hv.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)))
    (sq_nonneg (χ x))
  change |χ x ^ 2 * physicalPair g u v x| ≤
    (χ x ^ 2 * physicalEnergy g u x + χ x ^ 2 * physicalEnergy g v x) / 2
  simpa only [abs_mul, abs_pow, sq_abs, ← mul_div_assoc, mul_add] using h

private theorem physicalEnergy_finset_bound {n : ℕ} {ι : Type*}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) (s : Finset ι) (u : ι → Model (n + 1) → ℝ)
    (hu : ∀ i ∈ s, ContDiffOn ℝ ∞ (u i) U) (x : U) :
    physicalEnergy g (fun y => ∑ i ∈ s, u i y) x ≤
      (s.card : ℝ) * ∑ i ∈ s, physicalEnergy g (u i) x := by
  have hd (i) (hi : i ∈ s) :=
    ((hu i hi).contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)
  have hsum := HasFDerivAt.sum (fun i hi => (hd i hi).hasFDerivAt)
  have h := weightedPair_finset_bound (Kahler.positiveWeight hg x.property) s
    (fun i => fderiv ℝ (u i) x)
  have hleft := weightedEnergy_eq_physicalEnergy hg x hsum.differentiableAt
  dsimp only [weightedEnergy] at hleft
  rw [hsum.fderiv] at hleft
  rw [hleft] at h
  have hterm (i) (hi : i ∈ s) :
      weightedPair (Kahler.weight g x) (fderiv ℝ (u i) x) (fderiv ℝ (u i) x) =
        (n.factorial : ℝ) * density g x * physicalEnergy g (u i) x :=
    weightedEnergy_eq_physicalEnergy hg x (hd i hi)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h
  have hp : 0 < (n.factorial : ℝ) * density g x :=
    mul_pos (by exact_mod_cast n.factorial_pos) (density_pos g x.property)
  apply (mul_le_mul_iff_right₀ hp).mp
  have he : (∑ i ∈ s, u i) = (fun y => ∑ i ∈ s, u i y) := by
    funext y
    simp only [Finset.sum_apply]
  rw [he] at h
  nlinarith only [h]

private theorem contDiff_profile {n : ℕ} (i : Fin (n + 2)) (k : ℕ) :
    ContDiff ℝ ∞ (divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1)) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_divisorProfile isOpen_univ (coord n i).contDiff.contDiffOn
    contDiffOn_const (by positivity)

/-- The finite product cutoff is smooth on the ambient space, including all intersections. -/
theorem crossingCut_contDiff {n : ℕ} (s : Finset (Fin (n + 2)))
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : ℕ) :
    ContDiff ℝ ∞ (crossingCut n s χ k) :=
  hχ.mul (contDiff_prod fun i _ => contDiff_profile i k)

/-- The cutoff support avoids every selected coordinate divisor in the common domain. -/
theorem crossingCut_support {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) {χ : Model (n + 2) → ℝ} (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) (k : ℕ) :
    HasCompactSupport (crossingCut n s χ k) ∧
      tsupport (crossingCut n s χ k) ⊆ tsupport χ ∩ (regularSet n Ω s : Set _) := by
  classical
  have hsub : tsupport (crossingCut n s χ k) ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  intro x hx
  refine ⟨hsub hx, (mem_regularSet_iff Ω s x).mpr ⟨hs (hsub hx), ?_⟩⟩
  intro i hi
  have he : crossingCut n s χ k = fun y => divisorCut (coord n i) (fun _ => 0) χ k y *
      ∏ j ∈ s.erase i, divisorProfile (coord n j) (fun _ => 0) ((k : ℝ) + 1) y := by
    funext y
    dsimp only [crossingCut, divisorCut]
    rw [← Finset.mul_prod_erase s _ hi]
    ring
  have hsi : tsupport (crossingCut n s χ k) ⊆
      tsupport (divisorCut (coord n i) (fun _ => 0) χ k) := by
    rw [he]
    exact tsupport_mul_subset_left
  have hdiv := divisorCut_support Ω.isOpen (coord n i).contDiff.contDiffOn
    (ψ := fun _ => 0) contDiffOn_const hc hs k
  exact (hdiv.2 (hsi hx)).2.2

/-- The actual product is bounded between zero and its original nonnegative bump. -/
theorem crossingCut_bounds {n : ℕ} (s : Finset (Fin (n + 2)))
    {χ : Model (n + 2) → ℝ} (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) (x : Model (n + 2)) :
    0 ≤ crossingCut n s χ k x ∧ crossingCut n s χ k x ≤ χ x := by
  have h0 : 0 ≤ ∏ i ∈ s, divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x :=
    Finset.prod_nonneg fun i _ => (divisorProfile_mem_Icc _ _ _ _).1
  have h1 : (∏ i ∈ s, divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (divisorProfile_mem_Icc _ _ _ _).1)
      (fun i _ => (divisorProfile_mem_Icc _ _ _ _).2)
  exact ⟨mul_nonneg (hχ x) h0, mul_le_of_le_one_right (hχ x) h1⟩

/-- At every common regular point the full sequence is eventually the original bump. -/
theorem crossingCut_eventually_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (χ : Model (n + 2) → ℝ) (x : regularSet n Ω s) :
    ∀ᶠ k in atTop, crossingCut n s χ k x = χ x := by
  have hn := (mem_regularSet_iff Ω s x).mp x.property
  have h (i) (hi : i ∈ s) : ∀ᶠ (k : ℕ) in atTop,
      divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x = 1 := by
    simpa only [divisorCut, one_mul] using
      divisorCut_eventually_eq (coord n i) (fun _ => 0) (fun _ => 1) (hn.2 i hi)
  filter_upwards [(eventually_all_finset s).mpr h] with k hk
  simp only [crossingCut, Finset.prod_eq_one hk, mul_one]


private theorem profile_hasFDerivAt {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 2))} (i : Fin (n + 2))
    (hn : ∀ y ∈ (U : Set (Model (n + 2))), coord n i y ≠ 0) (k : ℕ) (x : U) :
    HasFDerivAt (divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1))
      ((deriv Analysis.CutoffProfile.value
        (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x) (x : Model (n + 2)) := by
  have hℓ := contDiffOn_coordinate_log i hn
  have hd := ((hℓ.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt
    (by simp)).hasFDerivAt
  have hdiv : HasFDerivAt
      (fun y => logLimit (coord n i) (fun _ => 0) y / ((k : ℝ) + 1))
      ((1 / ((k : ℝ) + 1)) • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)
      (x : Model (n + 2)) := by
    convert hd.const_smul (1 / ((k : ℝ) + 1)) using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm]
  have h := (Analysis.CutoffProfile.contDiff.differentiable (by simp)
    (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1))).hasDerivAt.comp_hasFDerivAt
      (x : Model (n + 2)) hdiv
  have he : divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) =ᶠ[𝓝 (x : Model (n + 2))]
      (fun y => Analysis.CutoffProfile.value
        (logLimit (coord n i) (fun _ => 0) y / ((k : ℝ) + 1))) := by
    filter_upwards [(coord n i).continuous.continuousAt.eventually_ne (hn x x.property)]
      with y hy
    simp only [divisorProfile, ite_eq_right hy]
  apply (h.congr_of_eventuallyEq he).congr_fderiv
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private theorem fderiv_crossingCut_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : ℕ) (x : regularSet n Ω s) :
    fderiv ℝ (fun y => crossingCut n s χ k y - χ y) x =
      ((∏ i ∈ s, divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x) - 1) •
        fderiv ℝ χ x +
      ∑ i ∈ s, (χ x * (∏ j ∈ s.erase i,
        divisorProfile (coord n j) (fun _ => 0) ((k : ℝ) + 1) x) *
        deriv Analysis.CutoffProfile.value
          (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x := by
  have h (i) (hi : i ∈ s) := profile_hasFDerivAt i
    (fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi) k x
  have hp := HasFDerivAt.finsetProd h
  have hc := (hχ.differentiable (by simp) (x : Model (n + 2))).hasFDerivAt
  have hd := ((hc.mul hp).sub hc).fderiv
  change fderiv ℝ (fun y => crossingCut n s χ k y - χ y) x = _ at hd
  rw [hd]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, _root_.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [add_sub_assoc, add_comm]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring


private theorem weightedPair_add_finset_bound {n : ℕ} {ι : Type*}
    {T : RealForm (n + 1) (2 * n)} (hT : PositiveWeight T)
    (s : Finset ι) (p₀ : Model (n + 1) →L[ℝ] ℝ)
    (p : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p₀ + ∑ i ∈ s, p i) (p₀ + ∑ i ∈ s, p i) ≤
      ((s.card : ℝ) + 1) *
        (weightedPair T p₀ p₀ + ∑ i ∈ s, weightedPair T (p i) (p i)) := by
  simpa only [Finset.sum_insertNone, Option.elim_none, Option.elim_some,
    Finset.card_insertNone, Nat.cast_add, Nat.cast_one] using
    weightedPair_finset_bound hT s.insertNone (fun i => i.elim p₀ p)

private theorem crossingCut_weighted_error_bound {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))}
    (k : ℕ) (x : regularSet n Ω s) (hp : PositiveWeight (T x)) :
    weightedEnergy T (fun y => crossingCut n s χ k y - χ y) x ≤
      ((s.card : ℝ) + 1) * (weightedEnergy T χ x +
        Analysis.CutoffProfile.derivBound ^ 2 *
          (χ x ^ 2 * ∑ i ∈ s, weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x)) := by
  let q (i : Fin (n + 2)) :=
    divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x
  let a := (∏ i ∈ s, q i) - 1
  let b (i : Fin (n + 2)) := χ x * (∏ j ∈ s.erase i, q j) *
    deriv Analysis.CutoffProfile.value
      (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)
  let D := Analysis.CutoffProfile.derivBound
  have hq0 i : 0 ≤ q i := (divisorProfile_mem_Icc _ _ _ _).1
  have hq1 i : q i ≤ 1 := (divisorProfile_mem_Icc _ _ _ _).2
  have hprod (t : Finset (Fin (n + 2))) : 0 ≤ ∏ i ∈ t, q i ∧ (∏ i ∈ t, q i) ≤ 1 :=
    ⟨Finset.prod_nonneg (fun i _ => hq0 i),
      Finset.prod_le_one₀ (fun i _ => hq0 i) (fun i _ => hq1 i)⟩
  have ha : a ^ 2 ≤ 1 := by
    have h := hprod s
    dsimp only [a]
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hb (i : Fin (n + 2)) : b i ^ 2 ≤ D ^ 2 * χ x ^ 2 := by
    have hd : |deriv Analysis.CutoffProfile.value
        (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)| ≤ D := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
      apply (div_le_iff₀ (by positivity)).mpr
      have hd := Analysis.CutoffProfile.abs_deriv_le_derivBound
        (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1))
      have hD := Analysis.CutoffProfile.derivBound_nonneg
      dsimp only [D]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hd2 : (deriv Analysis.CutoffProfile.value
        (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) /
          ((k : ℝ) + 1)) ^ 2 ≤ D ^ 2 := sq_le_sq.mpr (by
      simpa only [D, abs_of_nonneg Analysis.CutoffProfile.derivBound_nonneg] using hd)
    have hp' := hprod (s.erase i)
    have hp2 : (∏ j ∈ s.erase i, q j) ^ 2 ≤ 1 := by nlinarith
    calc
      b i ^ 2 = χ x ^ 2 * ((∏ j ∈ s.erase i, q j) ^ 2 *
        (deriv Analysis.CutoffProfile.value
          (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) /
            ((k : ℝ) + 1)) ^ 2) := by dsimp [b]; ring
      _ ≤ χ x ^ 2 * (1 * D ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hp2 hd2 (sq_nonneg _) zero_le_one) (sq_nonneg _)
      _ = D ^ 2 * χ x ^ 2 := by ring
  have hsum := weightedPair_add_finset_bound hp s (a • fderiv ℝ χ x)
    (fun i => b i • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)
  have hχE := weightedPair_nonneg hp (fderiv ℝ χ x)
  have hiE i := weightedPair_nonneg hp (fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)
  have h1 : weightedPair (T x) (a • fderiv ℝ χ x) (a • fderiv ℝ χ x) ≤
      weightedEnergy T χ x := by
    simp only [weightedPair_smul_left, weightedPair_smul_right, weightedEnergy]
    nlinarith [mul_le_mul_of_nonneg_right ha hχE]
  have h2 : (∑ i ∈ s, weightedPair (T x)
      (b i • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)
      (b i • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)) ≤
      D ^ 2 * (χ x ^ 2 * ∑ i ∈ s, weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [weightedPair_smul_left, weightedPair_smul_right, weightedEnergy]
    nlinarith [mul_le_mul_of_nonneg_right (hb i) (hiE i)]
  change weightedPair (T x) _ _ ≤ _
  rw [fderiv_crossingCut_sub s hχ k x]
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))

private theorem crossingCut_eventually_germ {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    (χ : Model (n + 2) → ℝ) (x : regularSet n Ω s) :
    ∀ᶠ k in atTop, crossingCut n s χ k =ᶠ[𝓝 (x : Model (n + 2))] χ := by
  have hn := (mem_regularSet_iff Ω s x).mp x.property
  have h (i) (hi : i ∈ s) : ∀ᶠ (k : ℕ) in atTop,
      divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) =ᶠ[𝓝 (x : Model (n + 2))]
        (fun _ => 1) := by
    have hℓ := contDiffOn_coordinate_log i
      (fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi)
    have hcont := (hℓ.contDiffAt ((regularSet n Ω s).isOpen.mem_nhds x.property)).continuousAt
    have hne := (coord n i).continuous.continuousAt.eventually_ne (hn.2 i hi)
    obtain ⟨K, hK⟩ := exists_nat_gt (logLimit (coord n i) (fun _ => 0) x)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    have hlt : logLimit (coord n i) (fun _ => 0) x < (k : ℝ) + 1 := by linarith
    filter_upwards [hcont.eventually (gt_mem_nhds hlt), hne] with y hy hyf
    have he : logLimit (coord n i) (fun _ => 0) y / ((k : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    simp only [divisorProfile, ite_eq_right hyf, Analysis.CutoffProfile.one_of_le_one he]
  filter_upwards [(eventually_all_finset s).mpr h] with k hk
  filter_upwards [(eventually_all_finset s).mpr hk] with y hy
  simp only [crossingCut, Finset.prod_eq_one hy, mul_one]

/-- The full product has the cardinality-sharp finite-sum energy majorant in the one metric. -/
theorem crossingCut_energy_bound {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {g : LocalMetric (n + 1) (regularSet n Ω s)} (hg : Hermitian g)
    (k : ℕ) (x : regularSet n Ω s) :
    physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x ≤
      ((s.card : ℝ) + 1) * (physicalEnergy g χ x + Analysis.CutoffProfile.derivBound ^ 2 *
        (χ x ^ 2 * ∑ i ∈ s, physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x)) := by
  have h := crossingCut_weighted_error_bound s hχ (T := Kahler.weight g) k x
    (Kahler.positiveWeight hg x.property)
  have hd := ((crossingCut_contDiff s hχ k).sub hχ).differentiable (by simp)
  rw [weightedEnergy_eq_physicalEnergy hg x (hd x),
    weightedEnergy_eq_physicalEnergy hg x (hχ.differentiable (by simp) x)] at h
  have hi (i) (hi : i ∈ s) :
      weightedEnergy (Kahler.weight g) (logLimit (coord n i) (fun _ => 0)) x =
      ((n + 1).factorial : ℝ) * density g x *
        physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x := by
    apply weightedEnergy_eq_physicalEnergy hg x
    exact ((contDiffOn_coordinate_log i
      (fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi)).contDiffAt
        ((regularSet n Ω s).isOpen.mem_nhds x.property)).differentiableAt (by simp)
  rw [Finset.sum_congr rfl hi, ← Finset.mul_sum] at h
  have hp : 0 < ((n + 1).factorial : ℝ) * density g x :=
    mul_pos (by exact_mod_cast (n + 1).factorial_pos) (density_pos g x.property)
  apply (mul_le_mul_iff_right₀ hp).mp
  convert h using 1
  ring


private theorem crossingCut_error_support {n : ℕ}
    (s : Finset (Fin (n + 2))) (χ : Model (n + 2) → ℝ) (k : ℕ) :
    tsupport (fun y => crossingCut n s χ k y - χ y) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hz := image_eq_zero_of_notMem_tsupport hn
  exact hx (by simp [crossingCut, hz])

/-- All cutoff errors have finite actual physical mass and Dirichlet energy at every index. -/
theorem crossingCut_integrable {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {B : Semipositive.Field (n + 1)} (hB : ContDiffOn ℝ ∞ B Ω)
    {g : LocalMetric (n + 1) (regularSet n Ω s)} (hg : Hermitian g)
    (hi : ∀ x v w : Model (n + 2), g.inner x v w = B x v w)
    (hw : ∀ x, Kahler.weight g x = fieldWeight B x)
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (k : ℕ) :
    Integrable (fun x : regularSet n Ω s => (crossingCut n s χ k x - χ x) ^ 2)
      (physicalMeasure g) ∧
    Integrable (fun x : regularSet n Ω s =>
      physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x) (physicalMeasure g) ∧
    Integrable (fun x : regularSet n Ω s => physicalEnergy g (crossingCut n s χ k) x)
      (physicalMeasure g) := by
  have hcut := crossingCut_contDiff s hχ k
  have hsupport := crossingCut_support s hc hs k
  have herror := (crossingCut_error_support s χ k).trans hs
  exact ⟨compact_regular_sq_integrable hB hg hi (hcut.sub hχ).continuous
      (hsupport.1.sub hc) herror,
    compact_regular_energy hB hg hw (hcut.sub hχ) (hsupport.1.sub hc) herror,
    compact_regular_energy hB hg hw hcut hsupport.1
      (fun _ hx => hs (hsupport.2 hx).1)⟩

/-- The finite product converges to the original bump in actual physical L². -/
theorem crossingCut_tendsto_L2 {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {B : Semipositive.Field (n + 1)} (hB : ContDiffOn ℝ ∞ B Ω)
    {g : LocalMetric (n + 1) (regularSet n Ω s)} (hg : Hermitian g)
    (hi : ∀ x v w : Model (n + 2), g.inner x v w = B x v w)
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hχ0 : ∀ x, 0 ≤ χ x) :
    Tendsto (fun k => ∫ x : regularSet n Ω s, (crossingCut n s χ k x - χ x) ^ 2
      ∂physicalMeasure g) atTop (𝓝 0) := by
  let U := regularSet n Ω s
  have hbound := compact_regular_sq_integrable hB hg hi hχ.continuous hc hs
  have hm (k : ℕ) : AEStronglyMeasurable
      (fun x : U => (crossingCut n s χ k x - χ x) ^ 2) (physicalMeasure g) :=
    ((((crossingCut_contDiff s hχ k).continuous.sub hχ.continuous).pow 2).comp
      continuous_subtype_val).aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ x : U ∂physicalMeasure g,
      ‖(crossingCut n s χ k x - χ x) ^ 2‖ ≤ (χ x) ^ 2 := by
    filter_upwards [] with x
    have h := crossingCut_bounds s hχ0 k x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hl : ∀ᵐ x : U ∂physicalMeasure g,
      Tendsto (fun k => (crossingCut n s χ k x - χ x) ^ 2) atTop (𝓝 0) := by
    filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [crossingCut_eventually_eq s χ x] with k hk
    simp only [hk, sub_self, zero_pow (by omega : 2 ≠ 0)]
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun x : U => (χ x) ^ 2) hm hbound hb hl

/-- Finite factor energy in the one common metric gives full-sequence Dirichlet convergence. -/
theorem crossingCut_tendsto_energy {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {B : Semipositive.Field (n + 1)} (hB : ContDiffOn ℝ ∞ B Ω)
    {g : LocalMetric (n + 1) (regularSet n Ω s)} (hg : Hermitian g)
    (hi : ∀ x v w : Model (n + 2), g.inner x v w = B x v w)
    (hw : ∀ x, Kahler.weight g x = fieldWeight B x)
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (hlog : ∀ i ∈ s, Integrable (fun x : regularSet n Ω s => χ x ^ 2 *
      physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) (physicalMeasure g)) :
    Tendsto (fun k => ∫ x : regularSet n Ω s,
      physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x
        ∂physicalMeasure g) atTop (𝓝 0) := by
  let U := regularSet n Ω s
  let bound : U → ℝ := fun x => ((s.card : ℝ) + 1) *
    (physicalEnergy g χ x + Analysis.CutoffProfile.derivBound ^ 2 *
      (χ x ^ 2 * ∑ i ∈ s, physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x))
  have hsum : Integrable (fun x : U => χ x ^ 2 * ∑ i ∈ s,
      physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) (physicalMeasure g) := by
    simpa only [Finset.mul_sum] using integrable_finsetSum s hlog
  have hbound : Integrable bound (physicalMeasure g) :=
    ((compact_regular_energy hB hg hw hχ hc hs).add
      (hsum.const_mul (Analysis.CutoffProfile.derivBound ^ 2))).const_mul ((s.card : ℝ) + 1)
  have hm (k : ℕ) := (crossingCut_integrable s hB hg hi hw hχ hc hs k).2.1
  have hb (k : ℕ) : ∀ᵐ x : U ∂physicalMeasure g,
      ‖physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x‖ ≤ bound x := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (physicalEnergy_nonneg g _ x)]
    exact crossingCut_energy_bound s hχ hg k x
  have hl : ∀ᵐ x : U ∂physicalMeasure g, Tendsto
      (fun k => physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x) atTop (𝓝 0) := by
    filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [crossingCut_eventually_germ s χ x] with k hk
    have he : (fun y => crossingCut n s χ k y - χ y) =ᶠ[𝓝 (x : Model (n + 2))]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hk] with y hy
      simp only [hy, sub_self]
    have hd : fderiv ℝ (fun y => crossingCut n s χ k y - χ y) x = 0 := by
      simpa using he.fderiv_eq (𝕜 := ℝ)
    have hE := weightedEnergy_eq_physicalEnergy hg x
      (((crossingCut_contDiff s hχ k).sub hχ).differentiable (by simp) x)
    simp only [weightedEnergy, hd, weightedPair_zero_left] at hE
    have hpos : 0 < ((n + 1).factorial : ℝ) * density g x :=
      mul_pos (by exact_mod_cast (n + 1).factorial_pos) (density_pos g x.property)
    exact ((mul_eq_zero.mp hE.symm).resolve_left (ne_of_gt hpos)).symm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence bound
    (fun k => (hm k).aestronglyMeasurable) hbound hb hl

/-- The sum of all selected logarithms has finite physical energy and the literal L² realization. -/
theorem totalLog_energy {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {g : LocalMetric (n + 1) (regularSet n Ω s)} (hg : Hermitian g)
    {χ : Model (n + 2) → ℝ} (hχ : Continuous χ)
    (hlog : ∀ i ∈ s, Integrable (fun x : regularSet n Ω s => χ x ^ 2 *
      physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) (physicalMeasure g)) :
    (∀ x : regularSet n Ω s, physicalEnergy g (totalLog n s) x ≤ (s.card : ℝ) *
      ∑ i ∈ s, physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) ∧
    MemLp (fun x : regularSet n Ω s => χ x * Real.sqrt (physicalEnergy g (totalLog n s) x))
      2 (physicalMeasure g) ∧
    Integrable (fun x : regularSet n Ω s => χ x ^ 2 * physicalEnergy g (totalLog n s) x)
      (physicalMeasure g) := by
  let U := regularSet n Ω s
  have hℓ (i) (hi : i ∈ s) : ContDiffOn ℝ ∞ (logLimit (coord n i) (fun _ => 0)) U :=
    contDiffOn_coordinate_log i (fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi)
  have htotal : ContDiffOn ℝ ∞ (totalLog n s) U := ContDiffOn.sum (fun i hi => hℓ i hi)
  have hb (x : U) := physicalEnergy_finset_bound hg s
    (fun i => logLimit (coord n i) (fun _ => 0)) hℓ x
  have hcont : Continuous (fun x : U => physicalEnergy g (totalLog n s) x) :=
    continuous_physicalPair hg htotal htotal
  have hsum : Integrable (fun x : U => (s.card : ℝ) *
      (χ x ^ 2 * ∑ i ∈ s, physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x))
      (physicalMeasure g) := by
    simpa only [Finset.mul_sum] using (integrable_finsetSum s hlog).const_mul (s.card : ℝ)
  have hInt : Integrable (fun x : U => χ x ^ 2 * physicalEnergy g (totalLog n s) x)
      (physicalMeasure g) := by
    apply hsum.mono' (((hχ.comp continuous_subtype_val).pow 2).mul hcont).aestronglyMeasurable
    filter_upwards [] with x
    change ‖χ x ^ 2 * physicalEnergy g (totalLog n s) x‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (physicalEnergy_nonneg g _ x))]
    calc
      _ ≤ χ x ^ 2 * ((s.card : ℝ) * ∑ i ∈ s,
          physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) :=
        mul_le_mul_of_nonneg_left (hb x) (sq_nonneg (χ x))
      _ = _ := by ring
  refine ⟨hb, ?_, hInt⟩
  apply (memLp_two_iff_integrable_sq_norm
    (((hχ.comp continuous_subtype_val).mul hcont.sqrt).aestronglyMeasurable)).mpr
  apply hInt.congr
  filter_upwards [] with x
  change χ x ^ 2 * physicalEnergy g (totalLog n s) x =
    ‖χ x * Real.sqrt (physicalEnergy g (totalLog n s) x)‖ ^ 2
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (physicalEnergy_nonneg g _ x)]

/-- Rank-controlled ambient semipositive geometry produces the actual common-metric
normal-crossing cutoff family, including its physical vanishing-energy limits. -/
theorem exists_crossing_cutoffs : ∀ n (R : ℝ), 0 < R →
  ∀ (s : Finset (Fin (n + 2))) (B : Semipositive.Field (n + 1)),
  let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  SemipositiveGeometry Ω B →
  (∀ x ∈ (Ω : Set (Model (n + 2))), _root_.extDeriv (fieldForm B) x = 0) →
  (∀ i ∈ s, ∀ x ∈ (Ω : Set (Model (n + 2))), coordinate n x = 0 →
    (RankMass.complexGram (tangentBilinear (swappedField B i x))).rank ≤ n) →
  let U := regularSet n Ω s
  (∀ x ∈ (U : Set (Model (n + 2))), ∀ v : Model (n + 2), v ≠ 0 → 0 < B x v v) →
  ∃ g : LocalMetric (n + 1) U,
    (∀ x v w : Model (n + 2), g.inner x v w = B x v w) ∧ Hermitian g ∧
    (∀ x : U, totalLog n s x = logLimit (definingFunction n s) (fun _ => 0) x) ∧
    ∀ χ : Model (n + 2) → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ Metric.closedBall (0 : Model (n + 2)) R →
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
    let μ := physicalMeasure g
    (∀ i ∈ s, Integrable
      (fun x : U => χ x ^ 2 * physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) μ) ∧
    (∀ i ∈ s, ∀ j ∈ s, Integrable (fun x : U => χ x ^ 2 *
      physicalPair g (logLimit (coord n i) (fun _ => 0))
        (logLimit (coord n j) (fun _ => 0)) x) μ) ∧
    (∀ x : U, physicalEnergy g (totalLog n s) x ≤ (s.card : ℝ) *
      ∑ i ∈ s, physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x) ∧
    MemLp (fun x : U => χ x * Real.sqrt (physicalEnergy g (totalLog n s) x)) 2 μ ∧
    Integrable (fun x : U => χ x ^ 2 * physicalEnergy g (totalLog n s) x) μ ∧
    Integrable (fun x : U => physicalEnergy g χ x) μ ∧
    (∀ k, ContDiff ℝ ∞ (crossingCut n s χ k) ∧ HasCompactSupport (crossingCut n s χ k) ∧
      tsupport (crossingCut n s χ k) ⊆ tsupport χ ∩ (U : Set (Model (n + 2)))) ∧
    (∀ k x, 0 ≤ crossingCut n s χ k x ∧ crossingCut n s χ k x ≤ χ x) ∧
    (∀ x : U, ∀ᶠ k in atTop, crossingCut n s χ k x = χ x) ∧
    (∀ k, Integrable (fun x : U => (crossingCut n s χ k x - χ x) ^ 2) μ ∧
      Integrable (fun x : U => physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x) μ ∧
      Integrable (fun x : U => physicalEnergy g (crossingCut n s χ k) x) μ) ∧
    (∀ k (x : U), physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x ≤
      ((s.card : ℝ) + 1) * (physicalEnergy g χ x + Analysis.CutoffProfile.derivBound ^ 2 *
        (χ x ^ 2 * ∑ i ∈ s, physicalEnergy g (logLimit (coord n i) (fun _ => 0)) x))) ∧
    Tendsto (fun k => ∫ x : U, (crossingCut n s χ k x - χ x) ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x : U,
      physicalEnergy g (fun y => crossingCut n s χ k y - χ y) x ∂μ) atTop (𝓝 0) := by
  intro n R hR s B Ω hB hclosed hr U hp
  obtain ⟨g, hi, hg, hw⟩ := exists_regularMetric hB (definingFunction n s)
    ((contDiff_prod fun i _ => (coord n i).contDiff).contDiffOn) hp
  refine ⟨g, hi, hg, totalLog_eq_product s, ?_⟩
  intro χ hχ hc hs hχ01
  dsimp only
  have hsΩ : tsupport χ ⊆ (Ω : Set (Model (n + 2))) := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hs hx)).trans_lt (by linarith))
  have hU : (U : Set (Model (n + 2))) ⊆ Metric.ball 0 (2 * R) :=
    fun x hx => ((mem_regularSet_iff Ω s x).mp hx).1
  have hn (i) (hi : i ∈ s) : ∀ y ∈ (U : Set (Model (n + 2))), coord n i y ≠ 0 :=
    fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi
  have hlog (i) (hsi : i ∈ s) := coordinate_physical_energy hR hB hclosed i
    (hr i hsi) hU (hn i hsi) hg hw hχ hc hs
  have htotal := totalLog_energy s hg hχ.continuous hlog
  refine ⟨hlog, ?_, htotal.1, htotal.2.1, htotal.2.2,
    compact_regular_energy hB.1 hg hw hχ hc hsΩ, ?_, ?_,
    crossingCut_eventually_eq s χ, crossingCut_integrable s hB.1 hg hi hw hχ hc hsΩ,
    crossingCut_energy_bound s hχ hg, crossingCut_tendsto_L2 s hB.1 hg hi hχ hc hsΩ
      (fun x => (hχ01 x).1), crossingCut_tendsto_energy s hB.1 hg hi hw hχ hc hsΩ hlog⟩
  · intro i hsi j hsj
    exact physicalPair_integrable hg (contDiffOn_coordinate_log i (hn i hsi))
      (contDiffOn_coordinate_log j (hn j hsj)) hχ.continuous (hlog i hsi) (hlog j hsj)
  · intro k
    exact ⟨crossingCut_contDiff s hχ k, crossingCut_support s hc hsΩ k⟩
  · intro k x
    exact crossingCut_bounds s (fun y => (hχ01 y).1) k x

end DifferentialGeometry.ComplexDifferential.CoordinateCrossing
