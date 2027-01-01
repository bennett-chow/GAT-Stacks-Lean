/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import LogCurvature

/-! # Zero exceptional intersection by logarithmic regularization -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.Kahler
open private diff_patch patch_J frame_reference frame_endpoint
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAdaptedPatch
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [CompactSpace G] [T2Space G] in
private theorem square_nonneg {d : ℕ} (b : Module.Basis (Fin ((d + 2) * 2)) ℝ E)
    (hb : IsComplexOriented b) (L : Sc) (h : SmoothRiemannianMetric I G)
    (hh : CanonicalKahlerPotential.IsKahler h) (Θ : Form E G 2) (ht : IsClosedReal11 Θ)
    {V : Set G} (data : nativeDiscAdaptedPatch L h Θ d V) (p : G) (hv : p ∈ V) :
    0 ≤ wedgeDensity (d := d + 1) b h Θ (differentialWedge L (manifoldDc J L L.contMDiff)) p := by
  obtain ⟨r, hr, g, F, s, q, ψ, hg, hF, _, _, _, chart, cov⟩ := data
  obtain ⟨x, hx, hs, rfl⟩ := cov p hv
  have hx' : x ∈ Metric.ball (0 : Model (d + 2)) (2 * r) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨hol, ref, endpt, _⟩ := chart x hx' hs
  let e : Model (d + 2) →L[ℝ] TangentSpace I (ψ x) := mfderiv 𝓘(ℝ, Model (d + 2)) I ψ x
  have he := patch_J ψ x hol
  have hc : IsClosedReal11 (canonicalFundamentalForm h) :=
    ⟨hh.2, (hermitian_reference h hh.1).1⟩
  have hp (y v) (hn : v ≠ 0) : 0 < canonicalFundamentalForm h y ![v,J y v] := by
    rw [canonicalFundamentalForm_apply h hh.1, hh.1]
    exact h.pos y v hn
  obtain ⟨hn, heq⟩ := native_disc_frame_energy L _ Θ hc hp (d + 1) _ g hg F (L ∘ ψ) x hx'
    (ψ x) e he (frame_reference _ g hg h hh x hx' _ e he ref)
    (frame_endpoint F x Θ ht _ e he endpt) (diff_patch L ψ _ x hol EventuallyEq.rfl) b hb
  have hw : 0 ≤ weightedEnergy (fieldWeight F) (L ∘ ψ) x :=
    weightedPair_nonneg (positiveWeight_field (B := F)
      (hF.2.1 x hx') (hF.2.2.1 x hx') (hF.2.2.2 x hx')) _
  have hd : 0 < 2 * ((d + 2).factorial : ℝ) * Kahler.density g x :=
    mul_pos (by positivity) (Kahler.density_pos g hx')
  exact div_nonneg (nonneg_of_mul_nonneg_right (heq.symm ▸ mul_nonneg hw hn) hd)
    (Real.sqrt_nonneg _)

/-- Fixed compact reference density, kept separate from the possibly
degenerate unperturbed class. -/
def referenceDensity {n : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) : G → ℝ :=
  formDensity h b (castForm (by omega) (formWedgePow (canonicalFundamentalForm h) n))

omit [CompactSpace G] [T2Space G] in
private theorem square_bound {d : ℕ} (b : Module.Basis (Fin ((d + 2) * 2)) ℝ E)
    (hb : IsComplexOriented b) (L : Sc) (h : SmoothRiemannianMetric I G)
    (hh : CanonicalKahlerPotential.IsKahler h) (Θ : Form E G 2) (ht : IsClosedReal11 Θ)
    {V : Set G} (data : nativeDiscAdaptedPatch L h Θ d V) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ V, |wedgeDensity (d := d + 1) b h Θ
      (differentialWedge L (manifoldDc J L L.contMDiff)) p| ≤ K * |referenceDensity b h p| := by
  obtain ⟨K, hk, bound⟩ := native_disc_adapted_patch L h Θ d V hh ht data
  refine ⟨K, hk, fun p hp => ?_⟩
  rw [abs_of_nonneg (square_nonneg b hb L h hh Θ ht data p hp)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le)
  unfold wedgeDensity referenceDensity formDensity
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bound b hb p hp) (Real.sqrt_nonneg _)

omit [CompactSpace G] [T2Space G] [FiniteDimensional ℂ E] in
private theorem linear_density {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (Θ R D Q : Form E G 2) (p : G)
    (a c : ℝ) (eq : R p = a • D p + c • Q p) :
    wedgeDensity b h Θ R p =
      a * wedgeDensity b h Θ D p + c * wedgeDensity b h Θ Q p := by
  let W := formWedgePow Θ d
  have point : R p = (a • D + c • Q) p := eq
  have same : wedgeDensity b h Θ R p = wedgeDensity b h Θ (a • D + c • Q) p := by
    unfold wedgeDensity formDensity
    have prod : wedge W R p = wedge W (a • D + c • Q) p :=
      congrArg (fun z => ContinuousAlternatingMap.wedgeProduct (W p) z
        (ContinuousLinearMap.mul ℝ ℝ)) point
    rw [castForm_apply, castForm_apply, prod]
  rw [same]
  unfold wedgeDensity
  rw [DifferentialForm.wedge_add, DifferentialForm.wedge_smul, DifferentialForm.wedge_smul,
    castForm_add, castForm_smul, castForm_smul, formDensity_add, formDensity_smul, formDensity_smul]

omit [CompactSpace G] [T2Space G] in
/-- A finite cover gives one majorant on the regular open for every
regularization. The constant depends only on the fixed chart data. -/
theorem patch_density {d : ℕ} (b : Module.Basis (Fin ((d + 2) * 2)) ℝ E)
    (hb : IsComplexOriented b) (L : Sc) (h : SmoothRiemannianMetric I G)
    (hh : CanonicalKahlerPotential.IsKahler h) (Θ : Form E G 2) (ht : IsClosedReal11 Θ)
    {ι : Type*} [Finite ι] (V : ι → Set G) (cover : ∀ p, ∃ i, p ∈ V i)
    (data : ∀ i, nativeDiscAdaptedPatch L h Θ d (V i)) :
    let D := manifoldDdc J L L.contMDiff
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∀ f : Sc, (∀ p, f p = Real.log (δ + Real.exp (1 - L p))) →
      ∀ p, |wedgeDensity (d := d + 1) b h Θ (D + manifoldDdc J f f.contMDiff) p| ≤
        δ / (δ + Real.exp (1 - L p)) * (|wedgeDensity (d := d + 1) b h Θ D p| +
          K * |referenceDensity b h p|) := by
  intro D
  let := Fintype.ofFinite ι
  choose C hc bound using fun i => square_bound b hb L h hh Θ ht (data i)
  refine ⟨∑ i, C i, fun δ hd f hf p => ?_⟩
  let w := δ / (δ + Real.exp (1 - L p))
  have hw : 0 ≤ w := by unfold w; positivity
  have le : w ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  let Q := differentialWedge L (manifoldDc J L L.contMDiff)
  obtain ⟨i, hi⟩ := cover p
  have bd : |wedgeDensity (d := d + 1) b h Θ Q p| ≤ (∑ j, C j) * |referenceDensity b h p| :=
    (bound i p hi).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun j _ => (hc j).le) (Finset.mem_univ i)) (abs_nonneg _))
  rw [linear_density b h Θ _ D Q p w (w * (1 - w)) (log_curvature L δ hd f hf p), mul_assoc,
    ← mul_add, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hw
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hw)).trans bd

end MMPCheck.Projective
end
