/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDiskLevi
import RicciFlow.Analysis.Elliptic.DiskMeanValue

/-! # Corrected mean on the lifted carrier -/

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


variable [T2Space S] [BorelSpace S]

omit [CompactSpace G] [T2Space G] in
/-- The boundary probability is the actual pushforward. Continuity on
its compact carrier suffices, including for arbitrary extension values. -/
theorem spatial_disk_mean (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (d : Real.LeviMean S) (V : S → ℝ) (u : Sc) (c : ℝ) :
    SpatialDiskMean Ω C A R d V u c := by
  intro hi lift sub rep hc lower
  have cv : ContinuousOn V d.carrier := by
    have h : Continuous (V ∘ C.inclusion) := by
      rw [show V ∘ C.inclusion = fun x => u x.val from funext rep]
      exact u.contMDiff.continuous.comp continuous_subtype_val
    exact (hi.continuousOn_image_iff.mpr (h.continuousOn (s := univ))).mono
      (by rwa [image_univ])
  refine ⟨cv, ?_⟩
  obtain ⟨ν, γ, a, r, prob, inv, hs, cp, hol, inside, test, scale, forms⟩ := lift
  let γ₀ := (Subtype.val : Ω → G) ∘ γ
  have sm (w : Sc) : ContDiff ℝ ∞ (w ∘ γ₀) :=
    contMDiff_iff_contDiff.mp (w.contMDiff.comp hs)
  have mult : ContDiff ℝ ∞ (fun z => -c * (r ∘ γ₀) z) := contDiff_const.mul (sm r)
  have sign (z : ℂ) (hz : ‖z‖ < 1) :
      0 ≤ Complex.diskLevi (fun y => (u ∘ γ₀) y + (a ∘ γ₀) y + -c * (r ∘ γ₀) y) z := by
    rw [Complex.diskLevi_add ((sm u).add (sm a)) mult, Complex.diskLevi_add (sm u) (sm a),
      Complex.diskLevi_const_mul]
    let v := mfderiv IC I γ₀ z (1 : ℂ)
    have eq (w : Sc) : 2 * Complex.diskLevi (w ∘ γ₀) z =
        localDdc w (γ₀ z) v (J (γ₀ z) v) := spatial_disk_levi γ₀ w hs hol z hz
    have step := lower (γ z) (inside z hz.le) v
    obtain ⟨ea, er⟩ := forms z hz v
    erw [← er, ← ea, ← eq r, ← eq a, ← eq u] at step
    linarith only [step]
  have good := Complex.submean_of_diskLevi_nonneg (((sm u).add (sm a)).add mult) sign ν
  have smooth (w : ℂ → ℝ) (hw : ContDiff ℝ ∞ w) : Integrable (fun i : Circle => w i) ν := by
    have h : Continuous (fun i : Circle => w i) := hw.continuous.comp continuous_subtype_val
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (smooth _ ((sm u).add (sm a))) (smooth _ mult),
    integral_add (smooth _ (sm u)) (smooth _ (sm a)), integral_const_mul] at good
  have vi := d.integrable cv
  rw [test.2.1] at vi
  have edge : Continuous (fun i : Circle => (C.inclusion ∘ γ) i) :=
    (hi.continuous.comp cp).comp continuous_subtype_val
  rw [test.1, test.2.1, test.2.2, integral_map edge.measurable.aemeasurable
    vi.aestronglyMeasurable]
  simp only [Function.comp_apply, rep, γ₀] at good ⊢
  simp only [Function.comp_apply] at scale
  linarith only [good, mul_le_mul_of_nonneg_left scale hc]

end MMPCheck.Projective
end
