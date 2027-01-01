/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSchwarzInputs

/-! # Trace of the corrected Schwarz inequality -/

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





open private scalar_laplacian_sum from ScalarKahler
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

omit [CompactSpace G] [T2Space G] in
private theorem identity_energy (g h : SmoothRiemannianMetric I G) (x : G) :
    ∑ i, h.inner x (frame g x i) (frame g x i) = 2 * energy g h id x := by
  have eq := marked_diagonal g h id x
  simpa only [mfderiv_id, id_eq, ContinuousLinearMap.id_apply, markedTrace] using eq

omit [CompactSpace G] in
private theorem physical_trace (g : SmoothRiemannianMetric I G)
    (kg : CanonicalKahlerPotential.IsKahler g) {f : G → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : G) : laplacian (LeviCivita g) g f x =
      ∑ i, localDdc f x (frame g x i) (J x (frame g x i)) := by
  refine ((laplacian_levi_eq g hf x).trans (scalar_laplacian_sum g kg ⟨f, hf⟩ x)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [manifoldDdc_eq_localDdc, smoothOrthoFrameBasis_apply]
  rfl

omit [CompactSpace G] in
private theorem correction_trace (g h : SmoothRiemannianMetric I G)
    (kg : CanonicalKahlerPotential.IsKahler g) (kh : CanonicalKahlerPotential.IsKahler h)
    (p : Sc) (B : ℝ) (x : G)
    (pos : ∀ v, 0 ≤ B * h.inner x v v + localDdc p x v (J x v)) :
    let t := B * (2 * energy g h id x) + laplacian (LeviCivita g) g p x
    0 ≤ t ∧ ∀ v, B * h.inner x v v + localDdc p x v (J x v) ≤ t * g.inner x v v := by
  intro t
  let L := B • raisedEndomorphism g (canonicalFundamentalForm h) x +
    raisedEndomorphism g (manifoldDdc J p p.contMDiff) x
  have value (v : TangentSpace I x) : g.inner x (L v) v =
      B * h.inner x v v + localDdc p x v (J x v) := by
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, inner_raisedEndomorphism]
    rw [canonicalFundamentalForm_apply h kh.1, kh.1, manifoldDdc_eq_localDdc]
  have eq : LinearMap.trace ℝ _ L = t := by
    unfold t
    rw [trace_eq_ortho_sum g x L (frame g x) (frame_orthonormal g x),
      ← identity_energy, physical_trace g kg p.contMDiff, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => value _
  have pair := quadratic_trace g x L (fun v => (value v).symm ▸ pos v)
  rw [eq] at pair
  exact ⟨pair.1, fun v => (value v).symm.le.trans (pair.2 v)⟩

omit [CompactSpace G] in
/-- Cancel the trace of the whole nonnegative correction at once.
The logarithm uses the half trace, the correction the real Laplacian. -/
theorem spatial_schwarz (h g : SmoothRiemannianMetric I G) (p : Sc) (l B k : ℝ) :
    SpatialSchwarz h g p l B k := by
  intro kh kg hk curv hl bound S F
  let L := fun x => Real.log (1 + S x)
  have sl : ContMDiff I 𝓘(ℝ) ∞ L := log_energy_contMDiff g h id contMDiff_id
  have sp : ContMDiff I 𝓘(ℝ) ∞ ((2 : ℝ) • (p : G → ℝ)) := contMDiff_const.mul p.contMDiff
  refine ⟨sl.add sp, ?_⟩
  intro x
  obtain ⟨ht, major⟩ := correction_trace g h kg kh p B x (fun v => (bound x v).1)
  have est := smoothing_schwarz g h id kg kh contMDiff_id hk curv x (add_nonneg hl ht)
    (le_refl 0) (fun v => by
      rw [zero_mul, sub_zero]
      exact le_trans (by linarith only [major v]) (bound x v).2)
  have sum := laplacian_add_at (LeviCivita g) g
    (Eventually.of_forall (sl.mdifferentiable (by simp)))
    (Eventually.of_forall (sp.mdifferentiable (by simp)))
    (gradientFun_mdiffAt g sl x) (gradientFun_mdiffAt g sp x)
  rw [laplacian_smul_at (LeviCivita g) g 2
    (Eventually.of_forall (p.contMDiff.mdifferentiable (by simp)))
    (gradientFun_mdiffAt g p.contMDiff x)] at sum
  refine le_trans ?_ sum.symm.le
  unfold L S
  linarith only [est]

end MMPCheck.Projective
end
