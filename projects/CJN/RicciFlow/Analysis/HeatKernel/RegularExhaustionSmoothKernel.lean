/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionJointSmoothing
import RicciFlow.Analysis.HeatKernel.RegularExhaustionSpaceTimeKernel

/-!
# The smooth space-time exhaustion kernel and its pointwise heat equation

The canonical kernel has smooth positive-time space-time rows and satisfies the
ordinary pointwise heat equation with the Levi-Civita Laplacian. These results use
the existing L2 kernel representation and row evolution. Strict positivity, mass
conservation, and pointwise initial convergence are separate obligations.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

def regularExhaustionHeatDensity (t : ℝ) (x y : M) : ℝ :=
  if ht : 0 < t then regularExhaustionHeatKernel I g t ht (x, y) else 0

theorem regularExhaustionHeatDensity_pos (t : ℝ) (ht : 0 < t) (x y : M) :
    regularExhaustionHeatDensity I g t x y = regularExhaustionHeatKernel I g t ht (x, y) := by
  simp only [regularExhaustionHeatDensity, dite_eq_left ht]

theorem regularExhaustionHeatDensity_smooth (t : ℝ) (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (regularExhaustionHeatDensity I g t x) := by
  change ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => regularExhaustionHeatDensity I g t x y)
  simpa only [regularExhaustionHeatDensity_pos I g t ht] using
    regularExhaustionHeatKernel_row_smooth I g t ht x

theorem regularExhaustionHeatDensity_time_shift (a t : ℝ) (ha : 0 < a) (hat : a < t) (x : M) :
    regularExhaustionHeatDensity I g t x =
      regularExhaustionHeatFunction I g (t - a) (regularExhaustionHeatRow I g a ha x) := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have ht := ha.trans hat
  have hevol := regularExhaustionHeatRow_evolution I g ⟨a, ha⟩ ⟨t, ht⟩ hat.le x
  have hrow := regularExhaustionHeatKernel_ae_row I g t ht x
  rw [hevol] at hrow
  have hheat := regularExhaustionSmoothHeat_ae I g (t - a) (sub_pos.mpr hat)
    (regularExhaustionHeatRow I g a ha x)
  have heq := Measure.eq_of_ae_eq (hrow.trans hheat.symm)
    (regularExhaustionHeatKernel_row_smooth I g t ht x).continuous
    (regularExhaustionSmoothHeat I g (t - a) (sub_pos.mpr hat)
      (regularExhaustionHeatRow I g a ha x)).contMDiff.continuous
  funext y
  rw [regularExhaustionHeatDensity_pos I g t ht,
    regularExhaustionHeatFunction_pos I g (t - a) (sub_pos.mpr hat)]
  exact congrFun heq y

theorem regularExhaustionHeatDensity_heat_equation (t : ℝ) (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => regularExhaustionHeatDensity I g s x y)
      (laplacian (DifferentialGeometry.Geometry.Connection.LeviCivita g) g
        (regularExhaustionHeatDensity I g t x) y) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  let F := regularExhaustionHeatRow I g a ha x
  have hsub : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  have hd :=
    (regularExhaustionHeatFunction_hasDerivAt I g (t - a) (sub_pos.mpr hat) F y).comp t hsub
  simp only [mul_one] at hd
  have hnear : (fun s => regularExhaustionHeatDensity I g s x y) =ᶠ[𝓝 t]
      (fun s => regularExhaustionHeatFunction I g (s - a) F y) := by
    filter_upwards [show ∀ᶠ s in 𝓝 t, a < s from lt_mem_nhds hat] with s hs
    exact congrFun (regularExhaustionHeatDensity_time_shift I g a s ha hs x) y
  have hvalue : ΔG g (regularExhaustionHeatFunction I g (t - a) F) y =
      laplacian (DifferentialGeometry.Geometry.Connection.LeviCivita g) g
        (regularExhaustionHeatDensity I g t x) y := by
    rw [regularExhaustionHeatDensity_time_shift I g a t ha hat]
    exact (laplacian_levi_eq g (regularExhaustionHeatFunction I g (t - a) F).contMDiff y).symm
  rw [hvalue] at hd
  exact hd.congr_of_eventuallyEq hnear
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)

theorem regularExhaustionHeatDensity_joint_smooth (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => regularExhaustionHeatDensity I g q.1 x q.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, y⟩ ht
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  let F := regularExhaustionHeatRow I g a ha x
  have hpoint : (t - a, y) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set M) :=
    ⟨sub_pos.mpr hat, mem_univ y⟩
  have hbase := (regularExhaustionHeatFunction_joint_smooth I g F).contMDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hpoint)
  have hshift : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1 - a, q.2)) (t, y) :=
    (contMDiffAt_fst.sub contMDiffAt_const).prodMk contMDiffAt_snd
  have hlocal := hbase.comp (t, y) hshift
  have heq : (fun q : ℝ × M => regularExhaustionHeatDensity I g q.1 x q.2) =ᶠ[𝓝 (t, y)]
      (fun q : ℝ × M => regularExhaustionHeatFunction I g (q.1 - a) F q.2) := by
    have hnear : ∀ᶠ q : ℝ × M in 𝓝 (t, y), a < q.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hat)
    filter_upwards [hnear] with q hq
    exact congrFun (regularExhaustionHeatDensity_time_shift I g a q.1 ha hq x) q.2
  exact (hlocal.congr_of_eventuallyEq heq).contMDiffWithinAt
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
