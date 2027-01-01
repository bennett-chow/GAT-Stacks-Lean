/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ExceptionalIntersectionInputs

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

open private swap from CohomologicalTrace

omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
private theorem reorder {m N r : ℕ} (h : m = N)
    (b : Module.Basis (Fin m) ℝ E) (hr : r = m) (η : Form E G r) :
    topIntegral (b.reindex (finCongr h)) (castForm (hr.trans h) η) =
      topIntegral b (castForm hr η) := by
  subst N
  simp only [finCongr_refl, Module.Basis.reindex_refl]

private theorem fixed_integral {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A χ : Form E G 2) (ha : exteriorDerivative A = 0)
    (f : Sc) :
    (∫ x, wedgeDensity b h A (χ + manifoldDdc J f f.contMDiff) x ∂vol h) =
      traceIntersection (d := d) (b.reindex (finCongr (by omega))) A χ := by
  borelize E
  let : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  let W := formWedgePow A d
  have hw : exteriorDerivative W = 0 := exteriorDerivative_formWedgePow ha d
  have zero : topIntegral b (castForm (by omega)
      (wedge (manifoldDdc J f f.contMDiff) W)) = 0 :=
    topIntegral_castForm_exteriorDerivative_wedge_eq_zero b
      (manifoldDc J f f.contMDiff) hw (by omega) isCompact_univ
      (fun x hx => (hx (mem_univ x)).elim)
  unfold wedgeDensity traceIntersection
  rw [← topIntegral_eq_integral_formDensity h b _ ⟨univ, isCompact_univ,
    fun x hx => (hx (mem_univ x)).elim⟩, reorder _ b (by omega), swap, castForm_castForm,
    add_wedge, castForm_add, topIntegral_add b _ _ isCompact_univ isCompact_univ
      (fun x hx => (hx (mem_univ x)).elim) (fun x hx => (hx (mem_univ x)).elim),
    zero, add_zero, swap, castForm_castForm]

/-- Each regularized integral has the same value by compact Stokes.
Only the integrable density estimate is needed in the limiting step. -/
theorem vanishing_intersection {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A χ : Form E G 2) (t : Sc) :
    VanishingIntersection b h A χ t := by
  intro ha ht F int bound
  let δ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have pos (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have small : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have smooth (j : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (δ j + t x)) := by
    have sm : ContMDiff I 𝓘(ℝ) ∞ (fun x => δ j + t x) := contMDiff_const.add t.contMDiff
    exact fun x => (Real.contDiffAt_log.mpr
      (add_pos_of_pos_of_nonneg (pos j) (ht x)).ne').contMDiffAt.comp x (sm x)
  let f : ℕ → Sc := fun j => ⟨_, smooth j⟩
  let D := fun j => wedgeDensity b h A (χ + manifoldDdc J (f j) (f j).contMDiff)
  have est (j : ℕ) : ∀ᵐ x ∂vol h, 0 < t x ∧ |D j x| ≤ δ j / (δ j + t x) * F x :=
    bound (δ j) (pos j) (f j) (fun _ => rfl)
  have lim : Tendsto (fun j => ∫ x, D j x ∂vol h) atTop
      (𝓝 (∫ _ : G, (0 : ℝ) ∂vol h)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |F x|) ?_ int.abs ?_ ?_
    · intro j
      exact (show Continuous (D j) from continuous_formDensity h b _).aestronglyMeasurable
    swap
    · filter_upwards [ae_all_iff.mpr est] with x hx
      have hl := (small.div (small.add_const (t x)) (by simpa using (hx 0).1.ne')).mul_const (F x)
      rw [zero_add, zero_div, zero_mul] at hl
      exact squeeze_zero_norm (fun j => (hx j).2) hl
    intro j
    filter_upwards [est j] with x hx
    rw [Real.norm_eq_abs]
    have hw : δ j / (δ j + t x) ≤ 1 := (div_le_one (by linarith [pos j, hx.1])).mpr
      (le_add_of_nonneg_right (ht x))
    exact hx.2.trans ((mul_le_mul_of_nonneg_left (le_abs_self (F x))
      (div_nonneg (pos j).le (add_nonneg (pos j).le (ht x)))).trans
        (mul_le_of_le_one_left (abs_nonneg _) hw))
  rw [integral_zero] at lim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    (Eventually.of_forall fun j => (fixed_integral b h A χ ha (f j)).symm)) lim

end MMPCheck.Projective
end
