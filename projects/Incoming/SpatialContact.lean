/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSchwarz
import CompactAffineVolume

/-! # Regular contact controls the compact trace -/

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





open private open_ddc from CompactAffineVolume
open private local_max from SectionRegularization
open private identity_energy physical_trace from SpatialSchwarz

omit [CompactSpace G] in
/-- All differential inequalities are evaluated at the same regular
maximum. Only the compact functions are traced in the compact metric. -/
theorem spatial_contact (Ω : TopologicalSpace.Opens G) (h g : SmoothRiemannianMetric I G)
    (A : Form E G 2) (u : Sc) (ℓ : C^∞⟮I, Ω; ℝ⟯)
    (F : G → ℝ) (δ K c b D : ℝ) : SpatialContact Ω h g A u ℓ F δ K c b D := by
  intro kh kg form hd hk eq sf x pole low high
  have fu : ContMDiff I 𝓘(ℝ) ∞ (fun y : Ω => F y.val) :=
    sf.comp contMDiff_subtype_val
  have su : ContMDiff I 𝓘(ℝ) ∞ (fun y : Ω => u y.val) :=
    u.contMDiff.comp contMDiff_subtype_val
  have term : ContMDiff I 𝓘(ℝ) ∞ (fun y : Ω => K * (ℓ y - u y.val)) :=
    contMDiff_const.mul (ℓ.contMDiff.sub su)
  have deriv (v : TangentSpace I x) : localDdc F x.val v (J x.val v) +
      K * (localDdc ℓ x v (J x v) - localDdc u x.val v (J x.val v)) ≤ 0 := by
    have test := local_max isOpen_univ (fu.add term).contMDiffOn (mem_univ x) high v
    change localDdc (fun y : Ω => F y.val + K * (ℓ y - u y.val)) x v (J x v) ≤ 0 at test
    rw [localDdc_add isOpen_univ fu.contMDiffOn term.contMDiffOn (mem_univ x),
      localDdc_const_mul, localDdc_sub isOpen_univ ℓ.contMDiff.contMDiffOn
        su.contMDiffOn (mem_univ x),
      open_ddc (Ω := Ω) (f := F) (fun y _ => sf y) x v,
      open_ddc (Ω := Ω) (f := u) (fun y _ => u.contMDiff y) x v] at test
    exact test
  have quad (v : TangentSpace I x.val) :
      localDdc F x.val v (J x.val v) + K * c * h.inner x.val v v ≤
        K * g.inner x.val v v := by
    have val : g.inner x.val v v = canonicalFundamentalForm g x.val ![v,J x.val v] := by
      rw [canonicalFundamentalForm_apply g kg.1, kg.1]
    rw [val, form, form_add_apply, form_add_apply, form_smul_apply,
      canonicalFundamentalForm_apply h kh.1, kh.1, manifoldDdc_eq_localDdc]
    linarith only [deriv v, mul_le_mul_of_nonneg_left (pole v) hk,
      mul_nonneg hk (mul_nonneg hd (metric_inner_self_nonneg h x.val v))]
  have tr := Finset.sum_le_sum (s := Finset.univ) fun i _ => quad (frame g x.val i)
  rw [Finset.sum_add_distrib, ← physical_trace g kg sf, ← Finset.mul_sum,
    identity_energy, ← Finset.mul_sum] at tr
  simp only [frame_orthonormal, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at tr
  linarith only [tr, low, congrArg (fun r : ℝ => r * energy g h id x.val) eq]

end MMPCheck.Projective
end
