/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSeedTest

/-! # A common family of lifted tests at every affine clock -/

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

/-- All tests are indexed by the original seeds. The background is
affine while the support, center, probability and scale are fixed. -/
theorem spatial_affine_means [T2Space S] [BorelSpace S]
    {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2} (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (d : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle)
    (T : ℝ) : SpatialAffineMeans C H d ν T := by
  intro hi prob inv pos ht
  choose L hL using fun t i => spatial_seed_test C (d i) ν t T hi prob inv pos
  refine ⟨L, ?_, fun t x => ⟨univ, univ_mem, fun i _ => (hL t i).2.2.2.2.2⟩, ?_⟩
  · intro t i
    obtain ⟨a,b,c,e,f,_⟩ := hL t i
    exact ⟨a,b,c,e,f⟩
  intro t
  funext i
  obtain ⟨γ, _, sm, _, eq⟩ := spatial_smooth_disk (d i)
  obtain ⟨F, val⟩ := spatial_seed_values (d i)
  have integrableValue (s : ℝ) :
      Integrable (fun z : Circle => (d i).a ((d i).γ z).val + s * (d i).b ((d i).γ z).val) ν := by
    have cv : Continuous (fun z : Circle => F s (γ z).val) :=
      ((F s).contMDiff.continuous.comp sm.continuous).comp continuous_subtype_val
    apply (cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
    filter_upwards with z
    rw [eq z (Circle.norm_coe z).le]
    exact (val s z (Circle.norm_coe z).le).1
  have ia : Integrable (fun z : Circle => (d i).a ((d i).γ z).val) ν := by
    simpa using integrableValue 0
  have ib : Integrable (fun z : Circle => (d i).b ((d i).γ z).val) ν := by
    apply ((integrableValue 1).sub ia).congr
    filter_upwards with z
    simp
  have aff : spatialExcess (d i) ν t =
      (1 - t / T) * spatialExcess (d i) ν 0 + t / T * spatialExcess (d i) ν T := by
    unfold spatialExcess
    rw [integral_add ia (ib.const_mul t), integral_add ia (ib.const_mul 0),
      integral_add ia (ib.const_mul T), integral_const_mul,integral_const_mul,integral_const_mul]
    field_simp
    ring
  obtain ⟨a,b,c,e,f,_⟩ := hL t i
  obtain ⟨a',b',c',e',f',_⟩ := hL T i
  have e₀ : (L t i).center = (L T i).center := a.trans a'.symm
  have e₁ : (L t i).carrier = (L T i).carrier := b.trans b'.symm
  have e₂ : (L t i).μ = (L T i).μ := c.trans c'.symm
  have e₃ : (L t i).background =
      (1 - t / T) * spatialExcess (d i) ν 0 + t / T * (L T i).background := by
    rw [e,e',aff]
  have e₄ : (L t i).scale = (L T i).scale := f.trans f'.symm
  generalize L t i = m at e₀ e₁ e₂ e₃ e₄ ⊢
  generalize L T i = r at e₀ e₁ e₂ e₃ e₄ ⊢
  cases m
  cases r
  dsimp only at e₀ e₁ e₂ e₃ e₄
  subst_vars
  rfl


end MMPCheck.Projective
end
