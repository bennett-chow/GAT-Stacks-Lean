/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDiskInputs

/-! # The complex disk and physical Hessian -/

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

open MeasureTheory.RegularMassChart
variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]


open DifferentialGeometry.DifferentialForm (pullback)
open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

private theorem plane_levi (f : ℂ → ℝ) (hf : ContMDiff IC 𝓘(ℝ) ∞ f) (z : ℂ) :
    manifoldDdc J f hf z ![(1 : ℂ), J z (1 : ℂ)] = 2 * Complex.diskLevi f z := by
  refine (manifoldDdc_eq_modelDdc f hf z (1 : ℂ) (J z (1 : ℂ))).trans ?_
  change modelDdc f z (1 : ℂ) (J z (1 : ℂ)) = _
  rw [FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := ℂ) z (1 : ℂ),
    modelDdc, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have sm : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf
  have one := Real.line_second_eq_hessian sm z (1 : ℂ)
  have im := Real.line_second_eq_hessian sm z Complex.I
  simp only [Complex.real_smul, mul_one] at one im
  rw [Complex.diskLevi, one, im, smul_eq_mul, mul_one]
  ring

omit [CompactSpace G] [T2Space G] in
/-- The physical Levi form pulls back along the original disk, including
at critical points. The open restriction uses no boundary derivatives. -/
theorem spatial_disk_levi (γ : ℂ → G) (u : Sc) : SpatialDiskLevi γ u := by
  intro hs diff z hz
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let x : U := ⟨z, by simpa [U, Metric.mem_ball] using hz⟩
  let inc := (Subtype.val : U → ℂ)
  let q := γ ∘ inc
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ inc := contMDiff_subtype_val
  have ri : ContMDiff IC IC ∞ inc := contMDiff_subtype_val
  have hr : ContMDiff IC I ∞ q := hs.comp ri
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) q := fun y =>
    (diff (inc y) (by simpa only [dist_zero_right] using
      Metric.mem_ball.mp (show y.val ∈ Metric.ball (0 : ℂ) 1 from y.property))).comp y
      (hi.mdifferentiable (by simp) y)
  have eq : pullback q hr (manifoldDdc J u u.contMDiff) =
      pullback inc ri (manifoldDdc J (u ∘ γ) (u.contMDiff.comp hs)) := by
    rw [pullback_manifoldDdc J J _ (fun y w => canonicalRealTangentJ_mfderiv (hol y) w),
      pullback_manifoldDdc J J _
        (fun y w => canonicalRealTangentJ_mfderiv (hi.mdifferentiable (by simp) y) w)]
    rfl
  let v := mfderiv IC I γ z (1 : ℂ)
  have first : mfderiv IC I q x (1 : ℂ) = v := by
    rw [show q = γ ∘ inc from rfl, mfderiv_comp x (hs.mdifferentiable (by simp) _)
      (ri.mdifferentiable (by simp) x)]
    exact congrArg (mfderiv IC I γ z) (mfderiv_subtype_val_apply U x (1 : ℂ))
  have pair : mfderiv IC I q x ∘ ![(1 : ℂ), J x (1 : ℂ)] = ![v, J (q x) v] := by
    funext i
    fin_cases i
    · exact first
    · exact (canonicalRealTangentJ_mfderiv (hol x) (1 : ℂ)).trans (congrArg (J (q x)) first)
  have iden : pullback q hr (manifoldDdc J u u.contMDiff) x ![(1 : ℂ), J x (1 : ℂ)] =
      manifoldDdc J (u ∘ γ) (u.contMDiff.comp hs) x.val ![(1 : ℂ), J x (1 : ℂ)] := by
    rw [eq]
    exact open_pair U _ x (1 : ℂ) (J x (1 : ℂ))
  rw [DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    pair, manifoldDdc_eq_localDdc, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen U x (1 : ℂ),
    plane_levi] at iden
  exact iden.symm

end MMPCheck.Projective
end
