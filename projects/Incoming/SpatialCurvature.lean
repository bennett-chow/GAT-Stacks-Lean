/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCorrection

/-! # Ricci floor from the regularized equation -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℝ, ℂ)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


local notation "Sc" => C^∞⟮I, G; ℝ⟯

variable {ι : Type*} [Fintype ι]



open private fixed_ricci_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeRicci

private theorem background_lower (h : SmoothRiemannianMetric I G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x v, -(K * h.inner x v v) ≤ ricciTensorBilin h x v v := by
  cases subsingleton_or_nontrivial E with
  | inl hE =>
    refine ⟨0, le_rfl, fun x v => ?_⟩
    have hv : v = 0 := hE.elim _ _
    simp [hv]
  | inr _ =>
    obtain ⟨K, hk, bd⟩ := fixed_ricci_bound h
    exact ⟨K, hk, fun x v => (abs_le.mp (bd x v)).1⟩

/-- The same regularized volume equation supplies the lower Ricci
comparison. The fixed reference and old class enter the constant.
Only semipositivity of the old corrected step is used. -/
theorem spatial_curvature (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (D : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℕ → ℝ)
    (A A₀ : Form E G 2) (l : ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc) :
    SpatialCurvature Ω h D a q δ A A₀ l g u r := by
  intro kh laws pos small semi cl hl old kg form mass
  obtain ⟨sm, ⟨M, upper⟩, lower, B, hb, bound⟩ :=
    spatial_correction Ω h D a q δ kh laws pos small
  obtain ⟨K, hk, ref⟩ := background_lower h
  obtain ⟨C, hc, -, up⟩ := CompactFormDomination.exists_uniform_real11_domination h kh.1 _ cl.2
  let p : ℕ → Sc := fun j => ⟨_, sm j⟩
  refine ⟨p, B + K + l * C, M, by positivity, upper, lower, ?_⟩
  intro j x v H
  have hn := metric_inner_self_nonneg h x v
  obtain ⟨ok, sub⟩ := bound j x v
  have bigger : B * h.inner x v v + localDdc (p j) x v (J x v) ≤ H := by
    unfold H
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hk).trans (le_add_of_nonneg_right (mul_nonneg hl.le hc.le))) hn) _
  refine ⟨ok.trans bigger, ?_⟩
  have nn : ∀ i x, 0 ≤ D i x := fun i => (laws i).choose_spec.2.1
  obtain ⟨hs, law⟩ := smooth_exponent_ddc D a (δ j) l q (u j) (r j) (small j).1 nn
  have div := (smooth_exponent_ddc D a (δ j) 0 q 0 0 (small j).1 nn).2 x v (J x v)
  rw [div, zero_mul, zero_add] at sub
  have top := up.2 x v
  erw [form_sub_apply, form_smul_apply, canonicalFundamentalForm_apply h kh.1, kh.1] at top
  have cmp : A₀ x ![v,J x v] ≤ C * h.inner x v v := sub_nonneg.mp top
  have val : (g j).inner x v v = canonicalFundamentalForm (g j) x ![v,J x v] := by
    rw [canonicalFundamentalForm_apply _ (kg j).1, (kg j).1]
  have hr : ricciFormAt h x v (J x v) = ricciTensorBilin h x v v :=
    CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ h kh.1 kh.2 x v v
  rw [ricci_of_exponent h (g j) kh (kg j) _ hs (mass j), hr, law, val, form j,
    form_add_apply, form_add_apply, form_smul_apply, manifoldDdc_eq_localDdc]
  have prev := mul_le_mul_of_nonneg_left (old j x v) hl.le
  have gain := mul_nonneg hl.le (semi.2 x v)
  unfold H
  change _ - (_ + localDdc (spatialCorrection D a q (δ j)) x v (J x v)) ≤ _
  linarith only [ref x v, sub, prev, gain, mul_le_mul_of_nonneg_left cmp hl.le]

end MMPCheck.Projective
end
