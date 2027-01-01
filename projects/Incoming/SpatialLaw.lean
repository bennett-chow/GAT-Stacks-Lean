/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCoefficients

/-! # The regular chart equation from a compact smooth step -/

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
open MeasureTheory.RegularMassChart
variable {ι : Type*} [Fintype ι]

open Matrix
open private positive_frame hermitian_frame coefficient_exp from SpatialCoefficients
open private exp_density from SpatialBound

/-- The coefficient of the compact solution in the regular chart.
No regular variation of the chosen complex basis is required. -/
theorem spatial_law (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E G 2) (A' : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc)
    (τ : ℝ) (v : S → ℝ) (V : ℕ → S → ℝ) : SpatialLaw Ω C e A A' h D a q δ g u r τ v V := by
  unfold SpatialLaw
  intro W chart symm agree hh nn good hd lim old kg form mass same x
  obtain ⟨H, herm, pair⟩ := hermitian_frame h hh x.val (e x)
  let A₀ := fun j => C.background x + δ j • H
  let K := kltCoefficient (e x) h x.val / 2 ^ n
  let y := x.val
  have hp : 0 < K :=
    div_pos (klt_coefficient_pos _ _ _) (by positivity)
  have pos (s : ℝ) (hs : 0 ≤ s) : 0 < spatialDensity D a q s y :=
    mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ =>
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (good x i) hs) _)
  have conv : Tendsto (fun j => spatialDensity D a q (δ j) y) atTop
      (𝓝 (spatialDensity D a q 0 y)) := by
    apply Tendsto.const_mul
    refine tendsto_finsetProd _ fun i _ => ?_
    exact (lim.const_add (D i y)).rpow_const
      (Or.inl (add_pos_of_pos_of_nonneg (good x i) le_rfl).ne')
  refine ⟨A₀, fun j => r j y, fun j => Real.log (K * spatialDensity D a q (δ j) y),
    ?_, old x, (conv.const_mul K).log (mul_pos hp (pos _ le_rfl)).ne', ?_⟩
  · simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := C.background x)).add (lim.smul_const H)
  refine Eventually.of_forall fun j => ?_
  let M := C.jetMatrix x (V j) (A₀ j)
  have mh : M.IsHermitian := ((symm x).add
    (herm.smul (show IsSelfAdjoint (δ j) from star_trivial _))).add
    (Real.chartLevi_isHermitian _ _ _)
  have quad : FrameQuadratic (e x) (g j) y M :=
    compact_jet Ω C e A A' h (g j) (u j) (V j) (δ j) chart agree (same j) hh
      (kg j) (form j) x H pair
  have mp := positive_frame (g j) y (e x) M mh quad
  refine ⟨mp.posSemidef, ?_⟩
  let l := (2 * τ)⁻¹
  have sm := (smooth_exponent_ddc D a (δ j) l q (u j) (r j) (hd j) nn).1
  have coeff := coefficient_exp h (g j) _ sm (mass j) y (e x)
  rw [chart_top (g j) y (e x) M mp quad,
    exp_density D a q (δ j) (hd j) nn] at coeff
  change M.topCoefficient =
    Real.exp (Real.log (K * spatialDensity D a q (δ j) y) + (V j (C.inclusion x) - r j y) / (2 * τ))
  rw [Real.exp_add, Real.exp_log (mul_pos hp (pos _ (hd j).le)), ← same j x, div_eq_inv_mul]
  apply mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0)
  rw [← coeff]
  dsimp only [l, K, y]
  field_simp


end MMPCheck.Projective
end
