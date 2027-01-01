/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothingSchwarz
import SmoothingGreen

/-! # The trace threshold and its transfer to the regular open -/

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

/-- Choose the correction coefficient once for the fixed elliptic
step. Its trace threshold is independent of the smoothing index. -/
theorem smoothing_trace (h : SmoothRiemannianMetric J B) (f : G → B) :
    SmoothingTrace (E := E) h f := by
  intro kh hol κ a b c D M hk curv ha hb hc _ _
  let K := (4 * (b + κ) + 1) / c
  let C := 2 * a + K * D
  let L := Real.log (1 + (C + 1)) + K * M
  have hK : 0 ≤ K := by unfold K; positivity
  have prod : K * c = 4 * (b + κ) + 1 := div_mul_cancel₀ _ hc.ne'
  refine ⟨Real.exp (L + 1 + K * M), Real.exp_pos _, ?_⟩
  intro g u e step U meas large
  obtain ⟨kg, su, hi, he, hu, pot, ric⟩ := step
  obtain ⟨_, _, _, _, hf, _⟩ :=
    CanonicalKahler.holomorphic_map_family E F G B g h kg.1 kh.1 kg.2 kh.2 f hol
  let l := fun x => Real.log (1 + energy g h f x)
  let Q := fun x => l x - (K • u) x
  have sl : ContMDiff I 𝓘(ℝ) ∞ l := log_energy_contMDiff g h f hf.1
  have sk : ContMDiff I 𝓘(ℝ) ∞ (K • u) := contMDiff_const.mul su
  have sq : ContMDiff I 𝓘(ℝ) ∞ Q := sl.sub sk
  refine smoothing_green g sq hi he L ?_ U meas ?_
  · intro x hx
    have gt : C + 1 < energy g h f x := by
      by_contra! hsmall
      have hp : 0 < 1 + energy g h f x := by linarith [energy_nonneg g h f x]
      have comp := Real.log_le_log hp (add_le_add_right hsmall 1)
      have lo := mul_le_mul_of_nonneg_left (abs_le.mp (hu x)).1 hK
      change Real.log (1 + (C + 1)) + K * M < Real.log (1 + energy g h f x) - K * u x at hx
      linarith only [hx, comp, lo]
    have hs := smoothing_schwarz g h f kg kh hol hk curv x (add_nonneg ha (he x)) hb (ric x)
    have bound := mul_le_mul_of_nonneg_left (pot x) hK
    rw [mul_sub, ← mul_assoc, prod] at bound
    unfold Q
    rw [laplacian_sub_at (LeviCivita g) g
      (Eventually.of_forall (sl.mdifferentiable (by simp)))
      (Eventually.of_forall (sk.mdifferentiable (by simp)))
      (gradientFun_mdiffAt g sl x) (gradientFun_mdiffAt g sk x),
      laplacian_smul_at (LeviCivita g) g K
        (Eventually.of_forall (su.mdifferentiable (by simp))) (gradientFun_mdiffAt g su x)]
    unfold l
    unfold C at gt
    linarith only [bound, hs, gt]
  · intro x hx
    have hl : L + 1 + K * M ≤ l x := by
      exact Real.le_log_iff_exp_le (by linarith [energy_nonneg g h f x]) |>.mpr
        ((large x hx).trans (le_add_of_nonneg_left zero_le_one))
    change L + 1 ≤ l x - K * u x
    linarith only [hl, mul_le_mul_of_nonneg_left (abs_le.mp (hu x)).2 hK]

/-- A strict excess persists above the same threshold on one nonempty
open for all sufficiently late smoothings. The mass estimate rules this
out even if convergence near the omitted set is uncontrolled. -/
theorem regular_trace_recovery (h : SmoothRiemannianMetric J B) (f : G → B) :
    RegularTraceRecovery (E := E) h f := by
  intro kh hol κ a b c D M hk curv ha hb hc hD hM g u e steps err X _ l s op cs lim mass
  obtain ⟨R, _, bound⟩ := smoothing_trace (E := E) h f kh hol κ a b c D M hk curv ha hb hc hD hM
  refine ⟨R, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_contra! gt
  let ε := (s x - R) / 2
  have pos : 0 < ε := by unfold ε; linarith
  obtain ⟨W, hw, near⟩ := lim _ (Metric.dist_mem_uniformity pos) x
  have high := cs.continuousAt (lt_mem_nhds (show R + ε < s x by unfold ε; linarith))
  obtain ⟨U, sub, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hw high)
  obtain ⟨δ, hp, hδ⟩ := mass U ho ⟨x, hx⟩
  have he := err.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity))
  obtain ⟨j, hj, lo, tiny⟩ := (near.and (hδ.and he)).exists
  have large (z : G) (hz : z ∈ l '' U) : R ≤ energy (g j) h f z := by
    obtain ⟨y, hy, rfl⟩ := hz
    have h1 : R + ε < s y := (sub hy).2
    have h2 : dist (s y) (energy (g j) h f (l y)) < ε := hj y (sub hy).1
    rw [Real.dist_eq, abs_lt] at h2
    linarith only [h1, h2.2]
  have big := bound (g j) (u j) (e j) (steps j) _ (op U ho).measurableSet large
  change (∫ x, e j x ∂(vol (g j))) < δ / 2 at tiny
  linarith only [lo, big, tiny]

end MMPCheck.Projective
end
