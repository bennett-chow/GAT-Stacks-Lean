/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDiskMean

/-! # Positive margins on fixed patches -/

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

/-- On each fixed patch take half the lower metric constant before
choosing a disk or an index. The shrinking perturbation uses that half. -/
theorem spatial_disk_patches (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (L : Λ → Real.LeviMean S)
    (K : Ω → Set (κ → ℂ)) (h : SmoothRiemannianMetric I G)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u : ℕ → Sc) (V : ℕ → S → ℝ) :
    SpatialDiskPatches Ω C A R L K h δ g u V := by
  intro hi kh closed lim herm form same tests gain x
  obtain ⟨b, hb, up⟩ :=
    (native_disc_class_bounds h isCompact_univ kh).2.2.2 R R closed closed
  have major : ∀ y, SemiposAt (b • canonicalFundamentalForm h - R) y := by
    simpa using (up 1 one_pos 0 (by simp)).1 0 (by simp) |>.1
  obtain ⟨l, hl, low⟩ := gain x
  let c := l / 2 / b
  have hc : 0 < c := div_pos (half_pos hl) hb
  refine ⟨c, hc, ?_⟩
  intro i sub ε hε
  have range_sub : (L i).carrier ⊆ range C.inclusion := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := sub hz
    exact ⟨C.chart x w, rfl⟩
  filter_upwards [low, lim.eventually (gt_mem_nhds (half_pos hl))] with j hj hδ
  have step (y : Ω) (hy : C.inclusion y ∈ (L i).carrier) (v : E) :
      c * R y.val ![v,J y.val v] ≤
        A y.val ![v,J y.val v] + localDdc (u j) y.val v (J y.val v) := by
    obtain ⟨w, hw, hw'⟩ := sub hy
    have mem : y ∈ C.chart x '' K x := ⟨w, hw, hi.injective hw'⟩
    have top := major y.val v
    erw [form_sub_apply, form_smul_apply, canonicalFundamentalForm_apply _ kh.1,
      kh.1] at top
    have bot := hj y mem v
    have sameForm := congrArg (fun B : Form E G 2 => B y.val ![v,J y.val v]) (form j)
    erw [canonicalFundamentalForm_apply _ (herm j), herm j, form_add_apply, form_add_apply,
      form_smul_apply, canonicalFundamentalForm_apply _ kh.1, kh.1, manifoldDdc_eq_localDdc]
      at sameForm
    have left := mul_le_mul_of_nonneg_left (sub_nonneg.mp top) hc.le
    rw [← mul_assoc, show c * b = l / 2 from div_mul_cancel₀ _ hb.ne'] at left
    have small := mul_le_mul_of_nonneg_right (le_of_lt hδ) (metric_inner_self_nonneg h y.val v)
    linarith only [left, small, bot, sameForm]
  obtain ⟨cv, ineq⟩ := spatial_disk_mean Ω C A R (L i) (V j) (u j) c hi
    (tests x i sub) range_sub (same j) hc.le step
  exact ⟨cv, ineq.trans (le_add_of_nonneg_right hε.le)⟩

end MMPCheck.Projective
end
