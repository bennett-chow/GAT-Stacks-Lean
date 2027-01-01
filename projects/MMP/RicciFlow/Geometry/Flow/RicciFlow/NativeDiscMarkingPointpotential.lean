/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbarrier

/-! # The original compact potential and the two endpoint classes -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

/-- The positive-time equation with its local fixed log density.
The two changes of representative are initially independent. -/
def nativeDiscPointPotential {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (A χ B₀ B₁ : Form F Y 2)
    (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (T : ℝ) : Prop :=
  (∃ a : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯, A + manifoldDdc J a a.contMDiff = B₀) ∧
  (∃ c : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯, A + T • χ + manifoldDdc J c c.contMDiff = B₁) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × Y => φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff) ∧
  ∃ L : Y → F → ℝ,
    (∀ (x : Y) (u w : TangentSpace 𝓘(ℝ, F) x),
      χ x ![u, w] = 2 * modelDdc (L x) (extChartAt 𝓘(ℝ, F) x x) u w) ∧
    ∀ t ∈ Ioo 0 T, ∀ x, ∀ z ∈ (extChartAt 𝓘(ℝ, F) x).target,
      HasDerivAt (fun r => φ r ((extChartAt 𝓘(ℝ, F) x).symm z))
        (2 * (logDensityE (g t) x z - L x z)) t

/-- Derive the speed, joint metric regularity and the normalized
reference density with the same physical slices. -/
def nativeDiscMarkingPointpotentialContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] (T t₀ : ℝ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (A χ B₀ B₁ : Form F Y 2) (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
    t₀ ∈ Ioo 0 T → nativeDiscPointPotential g A χ B₀ B₁ φ T →
    IsSemipositive11 B₀ → IsReal11 B₁ → (∀ x, PosAt B₁ x) →
    ∃ (a b : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (u v : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
      let ξ := χ + manifoldDdc J b b.contMDiff
      A + manifoldDdc J a a.contMDiff = B₀ ∧ B₀ + T • ξ = B₁ ∧
      (∀ t x, u t x = φ t x - a x - t * b x) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => φ r x) (v t x + b x) t) ∧
      nativeDiscPointBarrier (g t₀) g B₀ ξ (fun x => Real.exp (-(v t₀ x) / 2)) u v T

open private half_shift_slots from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointshift
open private frozen_form frozen_form_add frozen_form_mul from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
local notation "II" => 𝓘(ℝ, F)
local notation "Sc" => C^∞⟮II, Y; ℝ⟯

private lemma compact_shift (A χ : Form F Y 2) (a b : Sc) (t : ℝ) :
    A + t • χ + frozen_form (a + t • b) =
      A + frozen_form a + t • (χ + frozen_form b) := by
  rw [frozen_form_add, frozen_form_mul, smul_add]
  abel

private lemma compact_velocity (T : ℝ) (φ : ℝ → Sc)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => φ p.1 p.2) (Ioo 0 T ×ˢ univ))
    (g : ℝ → SmoothRiemannianMetric II Y) (L : Y → F → ℝ)
    (he : ∀ t ∈ Ioo 0 T, ∀ x, ∀ z ∈ (extChartAt II x).target,
      HasDerivAt (fun r => φ r ((extChartAt II x).symm z))
        (2 * (logDensityE (g t) x z - L x z)) t) :
    ∃ w : ℝ → Sc, (∀ t ∈ Ioo 0 T, ∀ y, HasDerivAt (fun r => φ r y) (w t y) t) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, ∀ z ∈ (extChartAt II x).target,
        w t ((extChartAt II x).symm z) = 2 * (logDensityE (g t) x z - L x z) := by
  have hs := DifferentialGeometry.Geometry.contMDiffOn_derivWithin_fst isOpen_Ioo.uniqueDiffOn hf
  have hw (t : ℝ) : ∃ w : Sc, t ∈ Ioo 0 T →
      ∀ y, HasDerivAt (fun r => φ r y) (w y) t := by
    by_cases ht : t ∈ Ioo 0 T
    · let W := fun y => derivWithin (fun r => φ r y) (Ioo 0 T) t
      have hW : ContMDiff II 𝓘(ℝ) ∞ W := by
        intro y
        have hp := hs.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
          (show (t, y) ∈ Ioo 0 T ×ˢ (univ : Set Y) from ⟨ht, mem_univ _⟩))
        exact hp.comp y ((contMDiffAt_const (c := t)).prodMk contMDiffAt_id)
      refine ⟨⟨W, hW⟩, fun _ y => ?_⟩
      have hh := he t ht y _ (mem_extChartAt_target y)
      simp only [(extChartAt II y).left_inv (mem_extChartAt_source y)] at hh
      exact hh.congr_deriv (hh.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn _ ht)).symm
    exact ⟨0, fun h => (ht h).elim⟩
  choose w hw' using hw
  exact ⟨w, hw', fun t ht x z hz => (hw' t ht _).unique (he t ht x z hz)⟩

private lemma compact_chart_shift (χ : Form F Y 2) (L : Y → F → ℝ)
    (b w : Sc) (g : SmoothRiemannianMetric II Y)
    (hχ : ∀ (x : Y) (u w : TangentSpace II x),
      χ x ![u, w] = 2 * modelDdc (L x) (extChartAt II x x) u w)
    (he : ∀ x, ∀ z ∈ (extChartAt II x).target,
      w ((extChartAt II x).symm z) = 2 * (logDensityE g x z - L x z))
    (x : Y) (u a : TangentSpace II x) :
    (χ + frozen_form b) x ![u, a] =
      2 * modelDdc (fun z => L x z + b ((extChartAt II x).symm z) / 2)
        (extChartAt II x x) u a := by
  let c := extChartAt II x
  have hW : ContDiffOn ℝ ∞ (fun z => w (c.symm z)) c.target :=
    (w.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun z => b (c.symm z)) c.target :=
    (b.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hl : ContDiffOn ℝ ∞ (L x) c.target := by
    apply ((logDensityE_contDiffOn g x).sub (hW.div_const 2)).congr
    intro z hz
    dsimp only [c]
    rw [he x z hz]
    ring
  have hx : c.target ∈ 𝓝 (c x) :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  change χ x ![u, a] + manifoldDdc J b b.contMDiff x ![u, a] = _
  rw [hχ, manifoldDdc_eq_modelDdc]
  exact (half_shift_slots (L x) (fun z => b (c.symm z)) _ _
    ((hl.contDiffAt hx).of_le (by simp)) ((hB.contDiffAt hx).of_le (by simp))
    (Eventually.of_forall fun _ => rfl) u a).symm

/-- Interpolate endpoint primitives and subtract that affine function
from the potential. The reference logarithm gains half the slope.
Joint metric smoothness follows before the solution equation is used. -/
theorem native_disc_marking_pointpotential : nativeDiscMarkingPointpotentialContract := by
  intro F _ _ _ Y _ _ _ _ _ T t₀ g A χ B₀ B₁ φ ht hp h₀ h₁ hpos
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩, hf, hg, L, hχ, he⟩ := hp
  obtain ⟨w, hd, hw⟩ := compact_velocity T φ hf g L he
  let b := T⁻¹ • (c - a)
  let ξ := χ + frozen_form b
  have heq : a + T • b = c := by
    unfold b
    rw [smul_smul, mul_inv_cancel₀ (ht.1.trans ht.2).ne', one_smul, add_sub_cancel]
  have hend : B₀ + T • ξ = B₁ := by
    rw [← ha]
    change A + frozen_form a + T • (χ + frozen_form b) = B₁
    rw [← compact_shift, heq]
    exact hc
  let u := fun t => φ t - (a + t • b)
  let v := fun t => w t - b
  let R := fun x => Real.exp (-(v t₀ x) / 2)
  let G := fun x z => L x z + b ((extChartAt 𝓘(ℝ, F) x).symm z) / 2
  have hG (t) (ht' : t ∈ Ioo 0 T) (x : Y) (z : F) (hz : z ∈ (extChartAt 𝓘(ℝ, F) x).target) :
      v t ((extChartAt 𝓘(ℝ, F) x).symm z) = 2 * (logDensityE (g t) x z - G x z) := by
    change w t _ - b _ = _
    rw [hw t ht' x z hz]
    dsimp only [G]
    ring
  obtain ⟨hR, hξ, hv⟩ := native_disc_clock_reference ξ T t₀ g v G ht (hg t₀ ht).1
    (compact_chart_shift χ L b (w t₀) (g t₀) hχ (hw t₀ ht)) hG
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞
      (fun p : ℝ × Y => u p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    hf.sub ((a.contMDiff.comp contMDiff_snd).add
      (contMDiff_fst.mul (b.contMDiff.comp contMDiff_snd))).contMDiffOn
  have hd' (t) (ht' : t ∈ Ioo 0 T) (x : Y) :
      HasDerivAt (fun r => u r x) (v t x) t := by
    have hh := (hd t ht' x).sub (((hasDerivAt_id' t).mul_const (b x)).const_add (a x))
    rw [one_mul] at hh
    exact hh
  have hω (t) (ht' : t ∈ Ioo 0 T) :
      canonicalFundamentalForm (g t) = B₀ + t • ξ + frozen_form (u t) := by
    have h : u t + (a + t • b) = φ t := sub_add_cancel _ _
    rw [(hg t ht').2, ← ha]
    change A + t • χ + frozen_form (φ t) =
      A + frozen_form a + t • (χ + frozen_form b) + frozen_form (u t)
    rw [← h, frozen_form_add (u t), ← compact_shift]
    abel
  obtain ⟨hj, hv'⟩ := native_disc_clock_jets B₀ ξ T g u v hu hd'
    (fun t ht' => ⟨(hg t ht').1.1, hω t ht'⟩)
  refine ⟨a, b, u, v, ha, hend, ?_, ?_, h₀, ?_, ?_, (hg t₀ ht).1,
    fun _ => Real.exp_pos _, ⟨hR, hξ⟩, hj, hu, hv'.continuousOn, hd', ?_⟩
  · intro t x
    change φ t x - (a x + t * b x) = _
    ring
  · intro t ht' x
    change HasDerivAt _ (w t x - b x + b x) _
    rw [sub_add_cancel]
    exact hd t ht' x
  · exact hend.symm ▸ h₁
  · exact hend.symm ▸ hpos
  exact fun t ht' => ⟨(hg t ht').1, hω t ht', hv t ht'⟩

end DifferentialGeometry.PDE.RicciFlow
end
