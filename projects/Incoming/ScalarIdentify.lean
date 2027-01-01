/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarCriteria
import ScalarManifold

/-! # Identifying the trace difference on the resolution

The chart tests refer only to positive-time derivatives and the given
weak initial current. The cutoff pole and corrected concavity concern
positive times as well. No choice of normalization at time zero is assumed.
-/

open Bundle Manifold Set MeasureTheory ComplexManifold Filter Metric
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- A compact neighborhood in the preferred chart at every point. The
Euclidean integration measure is the model Haar measure throughout. -/
def scalarInitialCharts (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (φ : ℝ → M → ℝ) (u : M → ℝ) (T : ℝ) : Prop :=
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  ∀ x : M, let c := extChartAt 𝓘(ℝ, E) x
    ∃ (K : Set E) (R : ℝ), IsCompact K ∧ K ⊆ c.target ∧ 0 < R ∧
      ball (c x) (2 * R) ⊆ K ∧
      scalarChartTests modelHaar (Module.finrank ℂ E) K T
        (fun t z => φ t (c.symm z)) (fun z => u (c.symm z)) (fun v => Complex.I • v)

variable [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Use σ from a smooth metric on the resolution. The bound C is for
the affine background at the single time r used to construct the pole. -/
theorem scalar_identify_on_resolution (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g)
    (hvol : IsFiniteMeasure (riemannianVolumeMeasure II M g))
    {φ : ℝ → M → ℝ} {u : M → ℝ} {b T D L : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    (hc : ∀ x, ConcaveOn ℝ (Ioo 0 T)
      (fun t => φ t x - (Module.finrank ℝ E : ℝ) * t * Real.log t))
    (hs : ∀ x, |φ b x| ≤ D ∧ |φ (2 * b) x| ≤ D)
    (hu : ∀ x, L ≤ u x) (hcharts : scalarInitialCharts E φ u T)
    (P : Sc) (hk : ∀ t : ℝ, IsCompact {x | t ≤ P x}) (A χ : DifferentialForm II M 2)
    {r C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x, ∀ w : TangentSpace II x, let v := ![w, J x w]
      0 ≤ A x v + r * χ x v + manifoldDdc J P P.contMDiff x v)
    (hA : ∀ x, ∀ w : TangentSpace II x, let v := ![w, J x w]
      A x v + r * χ x v ≤ C * g.inner x w w) :
    ∃ c : ℝ, ∀ᵐ x ∂riemannianVolumeMeasure II M g,
      Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (u x + c)) := by
  classical
  let σ := riemannianVolumeMeasure II M g
  let a := fun x : M => extChartAt II x
  let H := fun x => Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (scalarTrace φ x))
  unfold scalarInitialCharts at hcharts
  dsimp only at hcharts
  choose K R hk' ht hr hball htest using hcharts
  have hi (x : M) := (htest x).identify (hk' x) (hr x) (hball x) hb hT
    (fun z _ => hc ((a x).symm z)) (fun z _ => hs ((a x).symm z))
  have hsub (x : M) : ball (a x x) (R x) ⊆ K x :=
    (ball_subset_ball (by linarith only [hr x] : R x ≤ 2 * R x)).trans (hball x)
  have hlim : ∀ᵐ x ∂σ, H x := by
    let U := fun x => (a x).source ∩ (a x) ⁻¹' ball (a x x) (R x)
    have ho (x : M) : IsOpen (U x) := (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) isOpen_ball
    have hx (x : M) : x ∈ U x := ⟨mem_extChartAt_source x, mem_ball_self (hr x)⟩
    have ha (x : M) : ∀ᵐ y ∂σ.restrict (U x), H y :=
      scalar_chart_ae g x (hk' x) (ht x) isOpen_ball (hsub x) (P := H)
        (ae_restrict_of_ae_restrict_of_subset (hsub x) (hi x).1)
    obtain ⟨j, hj⟩ := isLindelof_univ.indexed_countable_subcover U ho
      (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
    have hall : ∀ᵐ y ∂σ, ∀ n, y ∈ U (j n) → H y :=
      ae_all_iff.mpr fun n => (ae_restrict_iff' (ho (j n)).measurableSet).mp (ha (j n))
    filter_upwards [hall] with y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hj (mem_univ y))
    exact hy n hn
  obtain ⟨B, hB⟩ := scalar_trace_upper (μ := σ) (φ := φ) (u := u) hb hT
    (Eventually.of_forall hc) (Eventually.of_forall hs) hlim (Eventually.of_forall hu)
  have hrep := scalar_global_representative g hB
  obtain ⟨q, heq, hbq, hq⟩ := hrep (by
    intro x
    obtain ⟨Q, hsm, he, hline⟩ := (hi x).2
    exact ⟨K x, R x, Q, hk' x, ht x, hr x, hsub x, hsm, he, hline⟩)
  obtain ⟨c, hc'⟩ := scalar_constant_of_kahler_pole g hg hvol q P hC hbq hq hk A χ hp hA
  refine ⟨c, ?_⟩
  filter_upwards [hlim, heq] with x hx hqx
  change q x = scalarTrace φ x - u x at hqx
  rw [show u x + c = scalarTrace φ x by linarith only [hc' x, hqx]]
  exact hx

end MMPCheck
end
