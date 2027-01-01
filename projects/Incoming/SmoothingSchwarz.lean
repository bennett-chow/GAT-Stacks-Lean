/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothingTraceInputs

/-! # Ricci error in the shifted Schwarz inequality -/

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
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [CompactSpace G] [T2Space B] in
private theorem source_floor (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G) (k : ℝ)
    (floor : ∀ v, -k * g.inner x v v ≤ ricciTensorBilin g x v v) :
    -k * (2 * energy g h f x) ≤ sourceRicci g h f x := by
  let r := traceRow g h f x
  let P := (ricciTensorBilin g x).toContinuousBilinearMap
  have total : ∑ b, g.inner x (r b) (r b) = 2 * energy g h f x := by
    change _ = markedTrace g h f x
    unfold r
    rw [trace_row_sum, ← marked_diagonal]
    simp [frame_orthonormal, ite_mul]
  rw [← total, Finset.mul_sum]
  have hric := trace_row_sum g h f x P
  refine le_trans ?_ hric.le
  exact Finset.sum_le_sum fun b _ => floor (r b)

private theorem shift_arithmetic {s k t q d κ : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k)
    (hn : 0 ≤ κ) (hq : 0 ≤ q) (target : t ≤ 4 * κ * s ^ 2) (jet : d ≤ s * q)
    {r : ℝ} (source : -k * (2 * s) ≤ r) :
    -(2 * k) - 4 * κ * s ≤ (q + r - t) / (1 + s) - d / (1 + s) ^ 2 := by
  have e : 0 < 1 + s := by positivity
  have h₁ : -(2 * k) - 4 * κ * s ≤ (r - t) / (1 + s) := by
    rw [le_div_iff₀ e]
    linarith only [source, target, hk, mul_nonneg hn hs]
  refine h₁.trans ?_
  field_simp
  linarith only [jet, hq]

omit [CompactSpace G] in
/-- Use the logarithm of one plus the energy on the whole compact
model, including critical points of the map. -/
theorem smoothing_schwarz (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (kg : CanonicalKahlerPotential.IsKahler g)
    (kh : CanonicalKahlerPotential.IsKahler h) (hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    {κ : ℝ} (hk : 0 ≤ κ) (curv : TargetCurvatureBound h κ)
    (x : G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (low : ∀ v, -a * g.inner x v v -
      b * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ ricciTensorBilin g x v v) :
    -(2 * a) - 4 * (b + κ) * energy g h f x ≤
      laplacian (LeviCivita g) g (fun y => Real.log (1 + energy g h f y)) x := by
  obtain ⟨J₁, J₂, _, _, hf, _⟩ := CanonicalKahler.holomorphic_map_family E F G B g h
    kg.1 kh.1 kg.2 kh.2 f hol
  have hs := energy_nonneg g h f x
  let k := a + b * (2 * energy g h f x)
  have h0 : 0 ≤ k := by unfold k; positivity
  have hr := source_floor g h f x k (fun v => by
    refine le_trans ?_ (low v)
    have hv := mul_le_mul_of_nonneg_left
      (SchwarzPotential.pullbackValue_le_energy g h f x v) hb
    unfold SchwarzPotential.pullbackValue at hv
    unfold k
    linarith only [hv])
  rw [CurvedMapEnergy.laplacian_log_energy g h f hf.1, laplacian_energy_holomorphic g h J₁ J₂ f hf]
  refine le_trans ?_ (shift_arithmetic hs h0 hk (jetEnergy_nonneg g h f x)
    (targetCurvature_le g h f κ curv x) (differentialNormSq_energy_le g h J₁ J₂ f hf x) hr)
  unfold k
  exact le_of_eq (by ring)

end MMPCheck.Projective
end
