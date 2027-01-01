/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenRows
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockPole

/-! # Uniform Levi bounds for selected chart germs -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [CompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- Select one local smooth representative near each point.
A single upper Levi bound applies to all the selected germs,
including those chosen at the deleted locus. -/
def nativeDiscOpenLeviContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (c : M → OpenPartialHomeomorph M E) (U : M → Set E) (F : M → E → ℝ),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, ContDiffAt ℝ ∞ (F p) z) →
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∃ (p : M) (f : C^∞⟮II, M; ℝ⟯),
      x ∈ (c p).source ∧ c p x ∈ U p ∧ F p =ᶠ[𝓝 (c p x)] (⇑f ∘ (c p).symm) ∧
      IsSemipositive11 (C • canonicalFundamentalForm h - manifoldDdc J f f.contMDiff)

open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private ambient_mix from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockAmbient
open private ddc_closed from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private lemma chart_germ_extension (p : M) (c : OpenPartialHomeomorph M E)
    (U : Set E) (F : E → ℝ) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hu : p ∈ c.source ∧ IsOpen U ∧ U ⊆ c.target ∧ c p ∈ U)
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ F z) :
    ∃ (V : Set M) (f : Sc), IsOpen V ∧ p ∈ V ∧ ∀ x ∈ V,
      x ∈ c.source ∧ c x ∈ U ∧ F =ᶠ[𝓝 (c x)] (⇑f ∘ c.symm) := by
  let V := c.source ∩ c ⁻¹' U
  have hv : IsOpen V := c.isOpen_inter_preimage hu.2.1
  have hp : p ∈ V := ⟨hu.1, hu.2.2.2⟩
  have hd : Disjoint Vᶜ ({p} : Set M) := by
    refine disjoint_left.mpr ?_
    rintro x hx (rfl : x = p)
    exact hx hp
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    II hv.isClosed_compl isClosed_singleton hd (n := ⊤)
  have hw : ContMDiff II 𝓘(ℝ) ∞ (fun x => χ x * F (c x)) := by
    intro x
    by_cases hx : x ∈ V
    · have ha : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F (c x) := contMDiffAt_iff_contDiffAt.mpr (hf _ hx.2)
      exact (χ.contMDiff x).mul
        (ha.comp x (contMDiffAt_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hx.1))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show x ∈ Vᶜ from hx))] with y hy
      exact (congrArg (fun r => r * F (c y)) hy).trans (zero_mul _)
  let K := interior {x | χ x = 1}
  have hk : p ∈ K := mem_interior_iff_mem_nhds.mpr
    (hone.filter_mono (nhds_le_nhdsSet (mem_singleton p)))
  refine ⟨V ∩ K, ⟨_, hw⟩, hv.inter isOpen_interior, ⟨hp, hk⟩, ?_⟩
  intro x hx
  refine ⟨hx.1.1, hx.1.2, ?_⟩
  have ht := c.map_source hx.1.1
  have hy : c.symm (c x) ∈ K := by rw [c.left_inv hx.1.1]; exact hx.2
  filter_upwards [c.open_target.mem_nhds ht,
    (c.continuousAt_symm ht) (isOpen_interior.mem_nhds hy)] with z hz hs
  change F z = χ (c.symm z) * F (c (c.symm z))
  have ho : c.symm z ∈ {x | χ x = 1} := interior_subset (show c.symm z ∈ K from hs)
  rw [show χ (c.symm z) = 1 from ho, one_mul, c.right_inv hz]

/-- A finite family of compactly extended germs controls the
local denominators on the entire compact manifold. -/
theorem native_disc_open_levi (h : SmoothRiemannianMetric II M) :
    nativeDiscOpenLeviContract h := by
  intro hh c U F hc hu hf
  classical
  choose V f ho hp he using
    fun p => chart_germ_extension p (c p) (U p) (F p) (hc p) (hu p) (hf p)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  let A := fun p => manifoldDdc J (f p) (f p).contMDiff
  let B := canonicalFundamentalForm h
  choose b hb _ hdom using fun p => CompactMixedSquareBound.exists_compact_real11_domination
    h hh.1 (A p) (ddc_closed (f p)).2 isCompact_univ (fun x hx => (hx (mem_univ x)).elim)
  let C := (∑ p ∈ s, b p) + 1
  have hn : 0 ≤ ∑ p ∈ s, b p := Finset.sum_nonneg fun p _ => (hb p).le
  refine ⟨C, add_pos_of_nonneg_of_pos hn zero_lt_one, ?_⟩
  intro x
  obtain ⟨p, hps, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨hx₁, hx₂, heq⟩ := he p x hx
  refine ⟨p, f p, hx₁, hx₂, heq, ?_⟩
  have hbc : b p ≤ C := (Finset.single_le_sum (f := b) (fun t _ => (hb t).le) hps).trans
    (le_add_of_nonneg_right zero_le_one)
  change IsSemipositive11 (C • B - A p)
  rw [show C • B - A p = (C - b p) • B + (1 : ℝ) • (b p • B - A p) by module]
  exact ambient_mix _ _ (hermitian_reference h hh.1) (hdom p) _ _ (sub_nonneg.mpr hbc) zero_le_one

end DifferentialGeometry.PDE.RicciFlow
end
